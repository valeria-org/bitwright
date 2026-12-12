//! Transfer a host application as a tuple before refining the selected output.

use super::{Facts, KnownBits};
use crate::expr::{ExtCallKey, Node};
use crate::ext::{MAX_ARGS, MAX_OUTPUTS, Registry, run_eval_at, run_known_bits};
use crate::hash::IdMap;
use crate::{BitVec, Width};

#[derive(Clone, Debug)]
struct Tuple {
    inputs: Box<[KnownBits]>,
    outputs: Box<[KnownBits]>,
}

/// Raw host answers only. A scope can reuse a tuple only when the exact input
/// masks (including widths) agree. Each consumer still assembles its own
/// reliance, ranges and constraints, and pays for its fact transfer.
#[derive(Clone, Debug, Default)]
pub(super) struct Transfers {
    calls: IdMap<ExtCallKey, Tuple>,
}

impl Transfers {
    pub(super) fn clear(&mut self) {
        self.calls.clear();
    }
}

pub(super) fn transfer(
    registry: Option<&Registry>,
    node: Node,
    k: usize,
    width: Width,
    args: &[&Facts],
    cache: Option<&mut Transfers>,
) -> Facts {
    let pick = |out: &[KnownBits]| {
        let Some(bits) = out.get(k).filter(|kb| kb.width() == width) else {
            return Facts::top(width);
        };
        match bits.as_constant() {
            Some(v) => Facts::constant(&v),
            None => Facts::from_known(*bits),
        }
    };
    let key = node.ext_key();
    if let Some(tuple) = cache.as_ref().and_then(|c| c.calls.get(&key))
        && tuple
            .inputs
            .iter()
            .copied()
            .eq(args.iter().map(|f| f.known))
    {
        return pick(&tuple.outputs);
    }

    let Some(op) = registry.and_then(|r| r.op_at(node.aux)) else {
        return Facts::top(width);
    };
    let mut widths = [Width::W1; MAX_ARGS];
    for (w, f) in widths.iter_mut().zip(args) {
        *w = f.width();
    }
    let Ok(sig) = op.signature(&widths[..args.len()]) else {
        return Facts::top(width);
    };
    if sig.width(k) != Some(width) || sig.len() > MAX_OUTPUTS {
        return Facts::top(width);
    }
    let inputs: Vec<_> = args.iter().map(|f| f.known).collect();
    let vals: Option<Vec<BitVec>> = inputs.iter().map(KnownBits::as_constant).collect();
    let result = if let Some(vals) = vals {
        run_eval_at(op, &sig, &vals).map(|out| out.iter().map(KnownBits::constant).collect())
    } else {
        run_known_bits(op, &sig, &inputs)
    };
    let Ok(outputs) = result else {
        return Facts::top(width);
    };
    let f = pick(&outputs);
    if outputs.len() > 1
        && let Some(cache) = cache
    {
        // Bound tuple storage independently of the size of the expression arena.
        if cache.calls.len() >= 64 {
            cache.clear();
        }
        cache.calls.insert(
            key,
            Tuple {
                inputs: inputs.into_boxed_slice(),
                outputs: outputs.into_boxed_slice(),
            },
        );
    }
    f
}
