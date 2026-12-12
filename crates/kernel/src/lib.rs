//! A prototype kernel for the dependent type theory of issue #406:
//! observational equality after Pujet and Tabareau's TT^obs ("Observational
//! Equality: Now for Good", POPL 2022, and "Impredicative Observational
//! Equality", POPL 2023).
//!
//! It stands apart from the frontend's checker: it reads Ares modules through
//! the frontend's parser, where types are expressions, and checks them itself,
//! so the theory can be tried before the checker grows into it.
//!
//! * [`level`] is universe levels, with `@Type 0` the universe of
//!   propositions, and the decision procedure for `<=`.
//! * [`term`] is the core terms (de Bruijn indices) and [`signature`] the
//!   checked globals.
//! * [`nbe`] evaluates terms to values and reads them back; [`inductive`]
//!   gives the declared inductive types their recursors.
//! * [`observational`] is the computation of equality and cast.
//! * [`conversion`] decides definitional equality.
//! * [`syntax`] lowers a parsed module to the kernel's input and [`check`]
//!   elaborates it by bidirectional type checking, after [`prelude`]'s
//!   booleans and naturals.
//! * [`mod@recheck`] checks an elaborated signature again from its terms alone.
//! * [`elaborate`] checks the frontend's modules: it elaborates what the
//!   frontend checker accepted to the kernel's input (#634).
//!
//! Entry point: [`check_script`].

pub mod check;
pub mod conversion;
pub mod elaborate;
pub mod inductive;
pub mod level;
pub mod nbe;
pub mod observational;
pub mod prelude;
pub mod recheck;
pub mod signature;
pub mod syntax;
pub mod term;

pub use check::check_script;
pub use recheck::{recheck, RecheckError};
pub use signature::Signature;

thread_local! {
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The steps the kernel has taken on this thread: each term it checked or
/// inferred and each conversion it decided. A measure of its work that does
/// not depend on the machine, which a guard on the re-check's cost pins
/// (#634).
pub fn steps() -> u64 {
    STEPS.with(|s| s.get())
}

fn step() {
    STEPS.with(|s| s.set(s.get() + 1));
}

/// The names of the axioms global `name` depends on, transitively (Lean's
/// `#print axioms`).
pub fn axioms(sig: &Signature, name: &str) -> Option<Vec<String>> {
    let id = sig.lookup(name)?;
    Some(sig.axioms(id).into_iter().map(|a| sig.global(a).name.to_string()).collect())
}

/// Global `name`'s type, printed.
pub fn type_of(sig: &Signature, name: &str) -> Option<String> {
    let global = sig.global(sig.lookup(name)?);
    let shown = term::TermDisplay {
        sig,
        names: &[],
        level_names: &global.level_params,
        term: &global.ty,
    };
    if global.level_params.is_empty() {
        return Some(shown.to_string());
    }
    let levels: Vec<String> = global.level_params.iter().map(|l| format!("{l}: @l")).collect();
    Some(format!("&{{{}}} -> {shown}", levels.join(", ")))
}

/// The normal form of global `name`'s body, printed (for tests and tools).
pub fn normal_form(sig: &Signature, name: &str) -> Option<String> {
    let id = sig.lookup(name)?;
    let global = sig.global(id);
    let signature::GlobalKind::Definition(body) = &global.kind else {
        return None;
    };
    let value = nbe::eval(sig, &nbe::Env::new(), body);
    let term = nbe::quote_unfolded(sig, 0, &value);
    let shown = term::TermDisplay {
        sig,
        names: &[],
        level_names: &global.level_params,
        term: &term,
    };
    Some(shown.to_string())
}
