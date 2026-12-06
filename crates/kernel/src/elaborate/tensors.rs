//! Sized tensors as kernel terms: a literal is built element by element
//! from two postulates, so the kernel computes its size.
//! See Note [Tensor literals as cons cells].
//!
//! Entry point: [`Elab::tensor_literal`].

use frontend::{Expr, TypeNode};
use utilities::{Aol, Span};

use super::{app, effects, raw, sort, var, Elab, Out, Scope};
use crate::syntax::{Raw, RawKind};

// Note [Tensor literals as cons cells]
//
// `@Tensor n a` is a postulated machine type, and the desugarer builds a
// literal `[x, y, z]` expected as one by the compiler builtin
// `@tensor_stack`, which the kernel cannot state. The elaboration builds it
// from two postulates instead,
//
//     @Tensor.nil  : (a: @Type) -> @Tensor 0 a
//     @Tensor.cons : (a: @Type) -> (n: @Nat) -> a -> @Tensor n a -> @Tensor (n + 1) a
//
// as `cons a 2 x (cons a 1 y (cons a 0 z (nil a)))`, so the kernel computes
// the size `0 + 1 + 1 + 1` to the `3` the frontend counted, by the
// prelude's `+`. A nested literal `[[1, 2], [3, 4]]` is a tensor of
// tensors, each axis its own spine. A range expected as a tensor has
// literal bounds, which the checker requires, so it is the literal of its
// elements, `[1 ... 3]` the literal `[1, 2, 3]`. The postulates hold of
// tensors as the runtime builds them, so they add no claim the frontend
// does not make.

impl Elab<'_, '_, '_> {
    /// Tensor literal or range `e`, its elements `items` (a range's
    /// numerals when `items` is `None`), inside a computation with what the
    /// elements perform appended to `bound`.
    pub(super) fn tensor_literal(&mut self, e: Aol<Expr>, scope: &Scope, span: Span, mut bound: Option<&mut Vec<effects::Bound>>) -> Out<Raw> {
        let checker = self.comp.units[scope.unit].checker;
        let t = checker.expr_ty(e).ok_or("a tensor literal whose type the checker did not record")?;
        let types = checker.types();
        let TypeNode::App(_, elem) = types.node(t) else { return Err("a tensor literal of an unexpected type".into()) };
        let elem = self.frontend_type(elem, scope)?;
        let (nil, cons) = self.tensor_postulates(span)?;
        let values: Vec<Raw> = match self.ast().expr(e) {
            Expr::List(items) => {
                let items = self.ast().slice(*items).to_vec();
                items.iter().map(|x| self.operand(*x, scope, bound.as_deref_mut())).collect::<Out<_>>()?
            }
            Expr::Range { lo, hi: Some(hi) } => {
                let bound_of = |x: Aol<Expr>| match self.ast().expr(x) {
                    Expr::Int(n) => Ok(*n),
                    _ => Err("a tensor range whose bounds are not numerals"),
                };
                let (lo, hi) = (bound_of(*lo)?, bound_of(*hi)?);
                (lo..=hi).map(|n| int(n, span)).collect()
            }
            _ => return Err("a tensor literal or range".into()),
        };
        let size = values.len() as u64;
        let built = values.into_iter().enumerate().rev().fold(app(nil, elem.clone()), |acc, (i, x)| {
            let rest = raw(RawKind::Nat(size - 1 - i as u64), span);
            app(app(app(app(cons.clone(), elem.clone()), rest), x), acc)
        });
        Ok(self.annotate(e, built, scope))
    }

    /// `@Tensor.nil` and `@Tensor.cons`, declared the first time.
    fn tensor_postulates(&mut self, span: Span) -> Out<(Raw, Raw)> {
        let tensor = self.machine_type("@Tensor", span)?;
        let tensor_of = |n: Raw, a: &str| app(app(tensor.clone(), n), var(a, span));
        let pi = |x: &str, dom: Raw, cod: Raw| raw(RawKind::Pi(x.into(), Box::new(dom), Box::new(cod)), span);
        let nil_ty = pi("a", sort(1, span), tensor_of(raw(RawKind::Nat(0), span), "a"));
        let nil = self.postulate("@Tensor.nil", nil_ty, span)?;
        let succ = raw(RawKind::Operator("+".into(), vec![var("n", span), raw(RawKind::Nat(1), span)]), span);
        let cons_ty = pi(
            "a",
            sort(1, span),
            pi("n", var("@Nat", span), pi("_", var("a", span), pi("_", tensor_of(var("n", span), "a"), tensor_of(succ, "a")))),
        );
        let cons = self.postulate("@Tensor.cons", cons_ty, span)?;
        Ok((nil, cons))
    }
}

/// Numeral `n` as an `@Int`.
fn int(n: i64, span: Span) -> Raw {
    let magnitude = raw(RawKind::Nat(n.unsigned_abs()), span);
    match n < 0 {
        true => raw(RawKind::Operator("neg".into(), vec![magnitude]), span),
        false => raw(RawKind::Ann(Box::new(magnitude), Box::new(var("@Int", span))), span),
    }
}
