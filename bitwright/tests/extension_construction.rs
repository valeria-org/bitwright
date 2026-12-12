//! A multi-output call is checked and folded as a tuple, then projected.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use bitwright::ext::{ExtId, ExtInverse, ExtOp, ExtSig, ExtTraits, InverseArg, Registry};
use bitwright::{BinOp, BitVec, Context, ContextConfig, Error, View, Width};

#[derive(Default)]
struct Counts {
    signatures: AtomicUsize,
    evaluations: AtomicUsize,
}

impl Counts {
    fn take(&self) -> (usize, usize) {
        (
            self.signatures.swap(0, Ordering::Relaxed),
            self.evaluations.swap(0, Ordering::Relaxed),
        )
    }
}

struct Pair {
    counts: Arc<Counts>,
    bad_flag: bool,
}

impl ExtOp for Pair {
    fn name(&self) -> &str {
        "pair.xor"
    }

    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        self.counts.signatures.fetch_add(1, Ordering::Relaxed);
        match args {
            [a, b] if a == b => Ok(ExtSig::new(&[("word", *a), ("equal", Width::W1)])),
            _ => Err("expected two words of the same width".into()),
        }
    }

    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        self.counts.evaluations.fetch_add(1, Ordering::Relaxed);
        out[0] = BitVec::apply_bin(BinOp::Xor, &args[0], &args[1]).unwrap();
        out[1] = if self.bad_flag {
            BitVec::zero(Width::W8)
        } else {
            BitVec::from_bool(args[0] == args[1])
        };
    }

    fn traits(&self) -> ExtTraits {
        ExtTraits::default().with_commutative(true)
    }

    fn inverse(&self, output: u8, arg: u8) -> Option<ExtInverse> {
        (output == 0 && arg == 0)
            .then(|| ExtInverse::new("pair.xor", 0, &[InverseArg::Output, InverseArg::Arg(1)]))
    }
}

fn fixture(bad_flag: bool) -> (Context, ExtId, Arc<Counts>) {
    let counts = Arc::new(Counts::default());
    let op = Pair {
        counts: counts.clone(),
        bad_flag,
    };
    let registry = if bad_flag {
        Registry::builder().register_unchecked(op)
    } else {
        Registry::builder().register(op)
    }
    .unwrap()
    .build();
    counts.take();
    let id = registry.id("pair.xor").unwrap();
    (
        Context::with_registry(ContextConfig::default(), Arc::new(registry)),
        id,
        counts,
    )
}

#[test]
fn each_constant_tuple_is_checked_and_evaluated_once() -> Result<(), Error> {
    let (mut cx, id, counts) = fixture(false);
    for w in [Width::W8, Width::new(129)?, Width::W512] {
        let a = cx.ones(w)?;
        let b = cx.zero(w)?;
        let out = cx.ext(id, &[a, b])?;
        assert_eq!(counts.take(), (1, 1));
        assert_eq!(out.len(), 2);
        assert_eq!(out[0], a);
        assert_eq!(cx.as_const(out[1])?, Some(BitVec::from_bool(false)));
        let next = cx.ext(id, &[b, b])?;
        assert_eq!(counts.take(), (1, 1));
        assert_eq!(next[0], b);
        assert_eq!(cx.as_const(next[1])?, Some(BitVec::from_bool(true)));
        assert_eq!(cx.ext_output(id, 1, &[b, b])?, next[1]);
        assert_eq!(counts.take(), (1, 1));
        assert!(matches!(
            cx.ext_output(id, 2, &[a, b]),
            Err(Error::Unsupported(_))
        ));
        assert_eq!(counts.take(), (1, 0));
    }
    Ok(())
}

#[test]
fn symbolic_tuples_share_order_and_cancel_only_the_inverse_slot() -> Result<(), Error> {
    let (mut cx, id, counts) = fixture(false);
    let x = cx.symbol("x", Width::W32)?;
    let y = cx.symbol("y", Width::W32)?;
    let inner = cx.ext(id, &[x, y])?;
    assert_eq!(counts.take(), (1, 0));
    assert_eq!(cx.ext(id, &[y, x])?, inner);
    assert_eq!(counts.take(), (1, 0));
    let outer = cx.ext(id, &[y, inner[0]])?;
    assert_eq!(counts.take(), (1, 0));
    assert_eq!(outer[0], x);
    assert!(matches!(cx.view(outer[1])?, View::Ext { output: 1, .. }));
    assert_eq!(cx.ext_output(id, 1, &[inner[0], y])?, outer[1]);
    Ok(())
}

#[test]
fn single_projection_only_spends_room_for_the_requested_node() -> Result<(), Error> {
    let (mut cx, id, counts) = fixture(false);
    let x = cx.symbol("x", Width::W8)?;
    let y = cx.symbol("y", Width::W8)?;
    let limit = cx.len() as u32 + 1;
    cx.set_max_nodes(limit);
    let flag = cx.ext_output(id, 1, &[x, y])?;
    assert_eq!(cx.len(), limit as usize);
    assert_eq!(counts.take(), (1, 0));
    assert!(matches!(cx.ext(id, &[x, y]), Err(Error::ArenaFull { .. })));
    assert_eq!(cx.ext_output(id, 1, &[x, y])?, flag);
    Ok(())
}

#[test]
fn bad_sibling_width_prevents_even_the_valid_output_from_folding() -> Result<(), Error> {
    let (mut cx, id, counts) = fixture(true);
    let a = cx.ones(Width::W8)?;
    let b = cx.zero(Width::W8)?;
    let out = cx.ext(id, &[a, b])?;
    assert_eq!(counts.take(), (1, 1));
    assert_eq!(cx.as_const(out[0])?, None);
    assert_eq!(cx.as_const(out[1])?, None);
    assert_eq!(cx.width(out[1])?, Width::W1);
    assert_eq!(cx.ext_output(id, 0, &[a, b])?, out[0]);
    assert_eq!(counts.take(), (1, 1));
    Ok(())
}
