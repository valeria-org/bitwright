//! Which engine works for a script.
//!
//! A logic of one theory has an engine of its own, faster there than the one that combines
//! all theories. `ALL`, the name of a mixed logic, or no logic at all say little of what a
//! script needs, so its commands are looked through for sorts and operators, and the engine
//! is chosen by those. It changes when a later command needs more, and to the combined one
//! when another cannot read or decide something: the commands so far are run again there.

use super::super::import::combined;
use super::super::import::{Sx, Tok, arithmetic};
use super::{Error, Session, Status};
use crate::prove::Unknown;

/// Checks another engine answered before it stays.
const DETOURS: u32 = 4;
/// More of a script than this is not looked through before it runs.
const AHEAD: usize = 8 << 20;

/// Work for a first try, about a second's.
const TRIAL: u64 = 1 << 24;

/// Logics whose name decides, by the engine of each. Those of words, floats, arrays and
/// functions share one.
const NUMBERS: [&str; 15] = [
    "QF_IDL",
    "QF_RDL",
    "QF_LIA",
    "QF_NIA",
    "QF_NRA",
    "QF_UFNRA",
    "QF_UFNIA",
    "QF_LRA",
    "QF_LIRA",
    "QF_UFLIRA",
    "QF_UFIDL",
    "QF_UFLIA",
    "QF_UFLRA",
    "QF_ALIA",
    "QF_AUFLIA",
];
const OTHERS: [&str; 4] = ["QF_S", "QF_SLIA", "QF_DT", "QF_UFDT"];
const WORDS: [&str; 14] = [
    "QF_BV",
    "QF_UF",
    "QF_AX",
    "QF_ABV",
    "QF_UFBV",
    "QF_AUFBV",
    "QF_FP",
    "QF_BVFP",
    "QF_ABVFP",
    "QF_AUFBVFP",
    "QF_UFFP",
    "QF_FPLRA",
    "QF_BVFPLRA",
    "QF_ABVFPLRA",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
enum Engine {
    /// Words, floats, arrays of them, and functions over them and over free sorts.
    #[default]
    Words,
    /// The engine of this logic.
    Of(&'static str),
    Combined,
}

/// What a script makes use of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
struct Needs(u16);

impl Needs {
    const INTS: u16 = 1;
    const REALS: u16 = 1 << 1;
    /// Sums of more than a difference and a constant.
    const SUMS: u16 = 1 << 2;
    const PRODUCTS: u16 = 1 << 3;
    const WORDS: u16 = 1 << 4;
    const FLOATS: u16 = 1 << 5;
    const ARRAYS: u16 = 1 << 6;
    const FUNCTIONS: u16 = 1 << 7;
    const SORTS: u16 = 1 << 8;
    const DATATYPES: u16 = 1 << 9;
    const TEXT: u16 = 1 << 10;
    const RECURSION: u16 = 1 << 11;

    fn any(self, of: u16) -> bool {
        self.0 & of != 0
    }

    fn within(self, of: u16) -> bool {
        self.0 & !of == 0
    }

    fn engine(self) -> Engine {
        use Engine::{Combined, Of};
        let free = Self::FUNCTIONS | Self::SORTS;
        if self.any(Self::RECURSION) {
            return Combined;
        }
        if self.any(Self::TEXT) {
            let good = self.within(Self::TEXT | Self::INTS | Self::SUMS);
            return if good { Of("QF_SLIA") } else { Combined };
        }
        if self.any(Self::DATATYPES) {
            return if !self.within(Self::DATATYPES | free) {
                Combined
            } else if self.any(free) {
                Of("QF_UFDT")
            } else {
                Of("QF_DT")
            };
        }
        let (ints, reals) = (self.any(Self::INTS), self.any(Self::REALS));
        // (Reals next to floats may be no more than constants to round.)
        if !ints && (!reals || self.any(Self::FLOATS)) {
            return Engine::Words;
        }
        if self.any(Self::WORDS | Self::FLOATS) {
            return Combined;
        }
        let (free, products) = (self.any(free), self.any(Self::PRODUCTS));
        if self.any(Self::ARRAYS) {
            return if reals || products {
                Combined
            } else {
                Of("QF_AUFLIA")
            };
        }
        let linear = self.any(Self::SUMS);
        Of(match (ints, reals) {
            (true, true) if products => return Combined,
            (true, true) if free => "QF_UFLIRA",
            (true, true) => "QF_LIRA",
            (true, false) if products && free => "QF_UFNIA",
            (true, false) if products => "QF_NIA",
            (true, false) if linear && free => "QF_UFLIA",
            (true, false) if linear => "QF_LIA",
            (true, false) if free => "QF_UFIDL",
            (true, false) => "QF_IDL",
            (false, _) if products && free => "QF_UFNRA",
            (false, _) if products => "QF_NRA",
            (false, _) if free => "QF_UFLRA",
            (false, _) if linear => "QF_LRA",
            (false, _) => "QF_RDL",
        })
    }

    /// Adds what one command uses.
    fn read(&mut self, sx: &Sx<'_>, command: u32) {
        let Some((&head, args)) = sx.list(command).and_then(|k| k.split_first()) else {
            return;
        };
        match sx.sym(head) {
            Some("set-logic" | "set-info" | "set-option" | "echo" | "get-info" | "get-option") => {
                return;
            }
            Some("declare-sort" | "define-sort") => self.0 |= Self::SORTS,
            Some("declare-datatype" | "declare-datatypes") => self.0 |= Self::DATATYPES,
            Some("declare-fun") if args.get(1).is_some_and(|&a| sx.list(a) != Some(&[])) => {
                self.0 |= Self::FUNCTIONS;
            }
            Some(head) if is_recursive(head) => self.0 |= Self::RECURSION,
            _ => {}
        }
        let mut stack = args.to_vec();
        while let Some(id) = stack.pop() {
            match sx.tok(id) {
                Tok::Sym(name) => self.0 |= of_symbol(name),
                Tok::Lit(text) => match text.as_bytes() {
                    [b'"', ..] => self.0 |= Self::TEXT,
                    [b'#', ..] => self.0 |= Self::WORDS,
                    _ => {}
                },
                Tok::List(..) => {
                    let kids = sx.list(id).unwrap_or(&[]);
                    if let Some((&op, args)) = kids.split_first() {
                        self.0 |= of_application(sx, sx.sym(op), args);
                    }
                    stack.extend_from_slice(kids);
                }
            }
        }
    }
}

/// Whether a command defines functions that may use themselves.
fn is_recursive(command: &str) -> bool {
    matches!(command, "define-fun-rec" | "define-funs-rec")
}

/// Sorts and constants of a theory.
fn of_symbol(name: &str) -> u16 {
    match name {
        "Int" => Needs::INTS,
        "Real" => Needs::REALS,
        "RoundingMode" | "Float16" | "Float32" | "Float64" | "Float128" => Needs::FLOATS,
        "String" | "RegLan" | "re.none" | "re.all" | "re.allchar" => Needs::TEXT,
        _ => 0,
    }
}

/// What a name stands for in front of its arguments or indices. (A variable may have any
/// name that looks like one of these.)
fn of_operator(name: &str) -> u16 {
    match name {
        "to_real" | "to_int" | "is_int" => Needs::REALS,
        // (Integers that come from words have bounds, and no engine of their own.)
        "int2bv" | "ubv_to_int" | "sbv_to_int" | "int_to_bv" => Needs::WORDS,
        "BitVec" | "concat" | "extract" => Needs::WORDS,
        "FloatingPoint" | "to_fp" | "to_fp_unsigned" | "fp" => Needs::FLOATS,
        "Array" | "select" | "store" => Needs::ARRAYS,
        _ if name.starts_with("bv") => Needs::WORDS,
        _ if name.starts_with("fp.") => Needs::FLOATS,
        _ if name.starts_with("str.") || name.starts_with("re.") => Needs::TEXT,
        _ => 0,
    }
}

fn of_application(sx: &Sx<'_>, op: Option<&str>, args: &[u32]) -> u16 {
    let open = || args.iter().filter(|&&a| terms(sx, a, 4) > 0).count();
    let name = match op {
        Some("_") => args.first().and_then(|&a| sx.sym(a)),
        op => op,
    };
    let shape = match op {
        Some("*") if open() > 1 => Needs::SUMS | Needs::PRODUCTS,
        Some("div" | "mod" | "/")
            if args
                .get(1..)
                .is_some_and(|by| by.iter().any(|&a| terms(sx, a, 4) > 0)) =>
        {
            Needs::SUMS | Needs::PRODUCTS
        }
        Some("*" | "div" | "mod" | "/") => Needs::SUMS,
        Some("+") if open() > 1 => Needs::SUMS,
        Some("=" | "distinct" | "<" | "<=" | ">" | ">=")
            if args.iter().map(|&a| terms(sx, a, 4)).sum::<u32>() > 2 =>
        {
            Needs::SUMS
        }
        _ => 0,
    };
    shape | name.map_or(0, of_operator)
}

/// How many terms that are not constants a sum has.
fn terms(sx: &Sx<'_>, id: u32, depth: u32) -> u32 {
    match sx.tok(id) {
        Tok::Lit(_) => 0,
        Tok::Sym(_) => 1,
        Tok::List(..) if depth == 0 => 1,
        Tok::List(..) => {
            let kids = sx.list(id).unwrap_or(&[]);
            let Some((&op, args)) = kids.split_first() else {
                return 1;
            };
            let of = args.iter().map(|&a| terms(sx, a, depth - 1));
            match sx.sym(op) {
                Some("+" | "-") => of.sum(),
                Some("/" | "to_real") => of.max().unwrap_or(1),
                _ => 1,
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
enum Mode {
    /// Nothing has been declared or asserted, and no logic set.
    #[default]
    Unset,
    /// The script's needs decide.
    Open,
    /// The logic it names does.
    Named,
}

/// How a session came to its engine, and what it takes to change it.
#[derive(Default)]
pub(super) struct Choice {
    mode: Mode,
    engine: Engine,
    needs: Needs,
    /// `needs` has all of the script already.
    ahead: bool,
    /// The commands that make up the session's state, and how many there were at each
    /// open `push`.
    log: Vec<String>,
    marks: Vec<usize>,
    refused: Vec<Engine>,
    /// The engine stays.
    settled: bool,
    /// A command failed on two engines, so it is the script that has errors.
    faulty: bool,
    /// The script says that it may use any theory.
    any: bool,
    /// The number of open scopes when a command failed that a model would have to respect.
    skipped: Option<usize>,
    /// Why the last check is `unknown`, if not for the reason the engine has.
    why: Option<String>,
    /// The engine to go back to. This one only answered the last check.
    detour: Option<Engine>,
    detours: u32,
    /// The work this engine may spend on a check.
    pub(super) trial: Option<u64>,
    /// The combined engine has a turn for products of reals.
    curves: bool,
}

impl Session<'_> {
    /// Runs one command on the engine that suits it. `rest` is the script after it, if all
    /// of that is known.
    pub(super) fn step(
        &mut self,
        sx: &Sx<'_>,
        id: u32,
        rest: Option<&str>,
    ) -> Result<Option<String>, Error> {
        let args = sx.list(id).and_then(|k| k.split_first());
        let head = args.and_then(|(&h, _)| sx.sym(h)).unwrap_or("");
        match head {
            "reset" => {
                self.choice = Choice::default();
                return self.execute(sx, id);
            }
            "get-info" if sx.text(id).contains(":reason-unknown") => {
                if let Some(why) = &self.choice.why {
                    return Ok(Some(format!("(:reason-unknown \"{why}\")")));
                }
                return self.execute(sx, id);
            }
            "set-info" | "set-option" | "get-info" | "get-option" | "echo" | "exit" => {
                return self.execute(sx, id);
            }
            _ => {}
        }
        if self.choice.mode == Mode::Unset
            || head == "set-logic" && self.choice.mode == Mode::Open && self.choice.log.is_empty()
        {
            let engine = self.choice.engine;
            self.choice = Choice {
                engine,
                ..Choice::default()
            };
            if head == "set-logic"
                && let Some((_, &[name])) = args
                && let Some(name) = sx.sym(name)
            {
                let named = NUMBERS.iter().chain(&OTHERS).find(|&&l| l == name);
                // (No engine of a logic without quantifiers knows recursion.)
                let recursive =
                    rest.is_some_and(|rest| rest.contains("fun-rec") || rest.contains("funs-rec"));
                if !recursive && (named.is_some() || WORDS.contains(&name)) {
                    self.change(Engine::Words)?;
                    self.choice.mode = Mode::Named;
                    self.choice.engine = named.map_or(Engine::Words, |l| Engine::Of(l));
                    return self.execute(sx, id);
                }
            }
            self.choice.mode = Mode::Open;
            self.choice.any = head == "set-logic";
            self.choice.needs.read(sx, id);
            self.look_ahead(rest);
        } else if head == "set-logic" {
            if self.choice.mode == Mode::Open
                && !matches!(args, Some((_, &[l])) if sx.sym(l).is_some_and(|l| NUMBERS.contains(&l) || OTHERS.contains(&l)))
            {
                return Ok(None);
            }
            return self.execute(sx, id);
        }
        let check = matches!(head, "check-sat" | "check-sat-assuming");
        let state = matches!(
            head,
            "assert" | "push" | "pop" | "minimize" | "maximize" | "reset-assertions"
        ) || head.starts_with("declare-")
            || head.starts_with("define-");
        if state || check {
            self.choice.why = None;
            if let Some(engine) = self.choice.detour.take() {
                self.change(engine)?;
            }
        }
        if is_recursive(head)
            && self.choice.mode == Mode::Named
            && matches!(self.choice.engine, Engine::Of(_))
        {
            self.change(Engine::Combined)?;
            self.choice.settled = true;
        }
        // (A question about a model has to stay with the engine that found it.)
        if self.choice.mode == Mode::Open
            && !self.choice.settled
            && (state || check || head == "set-logic")
        {
            if !self.choice.ahead {
                self.choice.needs.read(sx, id);
            }
            let engine = self.choice.needs.engine();
            if engine != self.choice.engine && !self.choice.refused.contains(&engine) {
                self.change(engine)?;
            }
        }
        if head == "set-logic" {
            return Ok(None);
        }
        let (before, from) = (self.summary, self.choice.engine);
        let started = (self.limit)
            .filter(|_| matches!(from, Engine::Of(_)))
            .map(|(clock, _)| clock.now_ticks());
        if check {
            self.choice.trial = self.trial();
        }
        let mut said = self.execute(sx, id);
        if let Err(e) = &said
            && (state || check)
            && self.may_leave(e)
        {
            let again = match self.change(Engine::Combined) {
                Ok(()) => self.execute(sx, id),
                Err(e) => Err(e),
            };
            match again {
                Ok(answer) => {
                    said = Ok(answer);
                    self.choice.settled = true;
                }
                // The command is at fault: back to where it failed.
                Err(_) => {
                    self.change(from)?;
                    self.choice.faulty = true;
                }
            }
        }
        let unknown = |said: &Result<Option<String>, Error>| matches!(said, Ok(Some(text)) if text == "unknown");
        if check && unknown(&said) && self.choice.engine == from && self.leaves_open() {
            let why = self.reason();
            // Both tries share one time limit.
            let full = self.limit;
            if let (Some((clock, ticks)), Some(started)) = (&mut self.limit, started) {
                *ticks = ticks.saturating_sub(clock.now_ticks().saturating_sub(started));
            }
            let failed = std::mem::replace(&mut self.summary, before);
            self.choice.curves = self.returns();
            let again = match self.change(Engine::Combined) {
                Ok(()) => self.execute(sx, id),
                Err(e) => Err(e),
            };
            self.limit = full;
            self.choice.curves = false;
            if again.is_ok() && !unknown(&again) {
                said = again;
                self.choice.detours += 1;
                if self.choice.detours < DETOURS {
                    self.choice.detour = Some(from);
                } else {
                    self.choice.settled = true;
                }
            } else {
                self.summary = failed;
                self.change(from)?;
                self.choice.why = why.map(|why| why.to_string().replace('"', "\"\""));
                if self.choice.trial.is_some() && self.returns() {
                    self.choice.trial = None;
                    self.choice.why = None;
                    let full = self.limit;
                    if let (Some((clock, ticks)), Some(started)) = (&mut self.limit, started) {
                        *ticks = ticks.saturating_sub(clock.now_ticks().saturating_sub(started));
                    }
                    self.summary = before;
                    said = self.execute(sx, id);
                    self.limit = full;
                }
            }
        }
        // What is not known to the engine could rule the model out.
        if check
            && self.choice.skipped.is_some()
            && matches!(&said, Ok(Some(text)) if text == "sat")
        {
            self.summary.sat -= 1;
            self.summary.unknown += 1;
            self.choice.why = Some("an assertion could not be read".into());
            said = Ok(Some("unknown".into()));
        }
        if state {
            self.record(head, sx, id, said.is_ok());
        }
        said
    }

    fn look_ahead(&mut self, rest: Option<&str>) {
        let Some(rest) = rest else { return };
        let (mut sx, mut pos) = (Sx::default(), 0);
        while pos < AHEAD {
            let Ok(Some(top)) = sx.read(rest, &mut pos) else {
                self.choice.ahead = true;
                return;
            };
            let head = (sx.list(top).and_then(|k| k.first())).and_then(|&h| sx.sym(h));
            if matches!(head, Some("reset" | "exit")) {
                self.choice.ahead = true;
                return;
            }
            self.choice.needs.read(&sx, top);
        }
    }

    /// The work the engine may spend on a check before another has its turn.
    fn trial(&self) -> Option<u64> {
        match (self.choice.mode, self.choice.engine) {
            // Decided soon by this engine or not at all.
            (Mode::Open, Engine::Of("QF_AUFLIA")) => Some(TRIAL),
            // Good at much of one kind, lost in a small knot.
            (Mode::Open, Engine::Of("QF_LIRA")) => {
                let size: usize = self.choice.log.iter().map(String::len).sum();
                Some((TRIAL / 16 + 256 * size as u64).min(4 * TRIAL))
            }
            // Good at guesses and at identities. The other engine knows roots.
            (_, Engine::Of("QF_NRA" | "QF_UFNRA")) => Some(TRIAL / 2),
            (_, Engine::Combined) if self.choice.curves => Some(8 * TRIAL),
            // A script that names its logic had its answer, if not the one it wanted.
            (Mode::Named, Engine::Combined) => Some(TRIAL),
            _ => None,
        }
    }

    /// Why the engine left the last check open.
    fn reason(&self) -> Option<Unknown> {
        let status = match &self.strings {
            Some(t) => t.last(),
            None => self.solver.status(),
        };
        match status {
            Some(Status::Unknown(why)) => Some(why.clone()),
            _ => None,
        }
    }

    /// Whether the combined engine gets a turn after an `unknown`. A limit of the caller is
    /// one for all engines together.
    fn leaves_open(&self) -> bool {
        let Engine::Of(_) = self.choice.engine else {
            return false;
        };
        match (self.choice.mode, self.reason()) {
            (Mode::Open, Some(Unknown::Unsupported(_))) => true,
            (_, Some(Unknown::Budget { .. } | Unknown::Unsupported(_))) if self.returns() => true,
            // Of integers without bounds this one knows little.
            (_, Some(Unknown::Unsupported(_)))
                if matches!(self.choice.engine, Engine::Of("QF_NIA" | "QF_UFNIA")) =>
            {
                true
            }
            (Mode::Open, Some(Unknown::Budget { .. })) => {
                let most = self.solver.config().prove.max_propagations;
                self.choice.trial.is_some_and(|trial| trial < most)
            }
            (Mode::Named, Some(Unknown::Unsupported(why))) => arithmetic::says_too_large(&why),
            _ => false,
        }
    }

    /// Whether the engine goes on after the combined one had its turn.
    fn returns(&self) -> bool {
        matches!(self.choice.engine, Engine::Of("QF_NRA" | "QF_UFNRA"))
    }

    /// Whether another engine may do better with a command that failed.
    fn may_leave(&self, e: &Error) -> bool {
        let choice = &self.choice;
        !choice.settled
            && !choice.faulty
            && choice.engine != Engine::Combined
            && match choice.mode {
                // Of what words are for, only what is said to be missing may be elsewhere.
                Mode::Open if choice.engine == Engine::Words => {
                    matches!(e, Error::Unsupported(_))
                }
                Mode::Open => true,
                Mode::Named => choice.engine != Engine::Words && arithmetic::is_too_large(e),
                Mode::Unset => false,
            }
    }

    /// Keeps the text of a command that changed the state.
    fn record(&mut self, head: &str, sx: &Sx<'_>, id: u32, done: bool) {
        let depth = self.choice.marks.len();
        let choice = &mut self.choice;
        if !done {
            if choice.any && !matches!(head, "push" | "pop") {
                choice.skipped = choice.skipped.or(Some(depth));
            }
            return;
        }
        let count = || {
            sx.list(id)
                .and_then(|k| k.get(1))
                .map_or(1, |&n| sx.numeral(n).map_or(0, |n| n as usize))
        };
        match head {
            "push" => {
                let at = choice.log.len();
                choice.marks.extend(std::iter::repeat_n(at, count()));
            }
            "pop" => {
                let keep = depth.saturating_sub(count());
                if let Some(&at) = choice.marks.get(keep) {
                    choice.log.truncate(at);
                    choice.marks.truncate(keep);
                }
                if choice.skipped.is_some_and(|at| at > keep) {
                    choice.skipped = None;
                }
            }
            "reset-assertions" => {
                if let Some(&at) = choice.marks.first() {
                    choice.log.truncate(at);
                }
                choice.marks.clear();
                choice.log.push(sx.text(id).to_string());
            }
            _ if choice.mode == Mode::Named && choice.engine == Engine::Words => {}
            _ => choice.log.push(sx.text(id).to_string()),
        }
    }

    /// Goes on with another engine, or with the combined one if that cannot take the session
    /// over.
    fn change(&mut self, to: Engine) -> Result<(), Error> {
        if self.choice.engine == to {
            return Ok(());
        }
        match self.move_to(to) {
            Err(_) if to != Engine::Combined => {
                self.choice.refused.push(to);
                self.move_to(Engine::Combined)
            }
            other => other,
        }
    }

    /// Starts an engine and brings it to the state of the session.
    fn move_to(&mut self, to: Engine) -> Result<(), Error> {
        let print = self.print_success;
        self.run_text("(reset)")?;
        self.print_success = print;
        self.choice.engine = to;
        match to {
            Engine::Words => {}
            Engine::Of(logic) => {
                self.run_text(&format!("(set-logic {logic})"))?;
            }
            Engine::Combined => {
                let theory = combined::Theory::new(self.cx)?;
                self.env.combined = Some(Box::new(theory));
            }
        }
        let log = std::mem::take(&mut self.choice.log);
        let marks = std::mem::take(&mut self.choice.marks);
        let done = self.replay(&log, &marks);
        (self.choice.log, self.choice.marks) = (log, marks);
        self.choice.trial = self.trial();
        done
    }

    fn replay(&mut self, log: &[String], marks: &[usize]) -> Result<(), Error> {
        let mut open = marks.iter().peekable();
        for (i, text) in log.iter().enumerate() {
            while open.next_if(|&&at| at == i).is_some() {
                self.run_text("(push 1)")?;
            }
            self.run_text(text)?;
        }
        open.try_for_each(|_| self.run_text("(push 1)"))
    }

    fn run_text(&mut self, text: &str) -> Result<(), Error> {
        let mut sx = Sx::default();
        if let Some(id) = sx.read(text, &mut 0)? {
            self.execute(&sx, id)?;
        }
        Ok(())
    }
}
