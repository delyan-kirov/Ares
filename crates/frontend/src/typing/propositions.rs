//! Propositions: `a ~ b`, booleans used as types, and the proofs `@refl`,
//! `@transp` and `@cast` (#539).
//!
//! A proposition compares two values the checker evaluates while it checks
//! a type: sizes, types, and booleans built from comparisons of sizes. Such a
//! value is a [`Sorted`], what [`Checker::elaborate_sorted`] gives: the
//! elaborator read where no sort is expected, so the expression says which
//! one it has. Its types are [`Checker::elaborate`]'s and its sizes
//! [`Checker::size_ty_of_ast`]'s; it adds only the booleans and `~`.
//! See Note [Propositions]. A `Bool` where a type is expected
//! is the proposition `b ~ true`, so `(n: @Nat) -> n < 4 -> T` takes a proof
//! that `n < 4` computes to `true`. A `let` stays transparent: after
//! `let n = 3`, `n` is the size `3` in a proposition, and after
//! `let t = @Int`, an annotation `(x: t)` is `(x: @Int)`.
//!
//! Proofs are erased: `@refl a` and `@transp ...` lower to `{}`, and
//! `@cast A B e x` to `x`.
//!
//! Entry points: [`Checker::proposition_of`] (a proposition written in a
//! type), [`Checker::proof_form`] (a proof in a term), [`Checker::let_static`].

use super::*;

/// An elaborated value with its sort: a size, a boolean, a type, or a `_`
/// not known yet.
#[derive(Clone, Copy, Debug)]
pub(super) enum Sorted {
    Size(Type),
    Bool(Type),
    Type(Type),
    Unknown(Type),
}

impl Sorted {
    pub(super) fn ty(self) -> Type {
        match self {
            Sorted::Size(t) | Sorted::Bool(t) | Sorted::Type(t) | Sorted::Unknown(t) => t,
        }
    }

    fn sort(self) -> &'static str {
        match self {
            Sorted::Size(_) => "a size",
            Sorted::Bool(_) => "a boolean",
            Sorted::Type(_) => "a type",
            Sorted::Unknown(_) => "unknown",
        }
    }
}

/// The proof forms the checker knows, by the name at the head of a call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum ProofForm {
    /// `@refl a : a ~ a`.
    Refl,
    /// `@transp t B u t2 e : B t2`, from `u : B t` and `e : t ~ t2`.
    Transp,
    /// `@cast A B e x : B`, from `e : A ~ B` and `x : A`.
    Cast,
}

impl ProofForm {
    fn arity(self) -> usize {
        match self {
            ProofForm::Refl => 1,
            ProofForm::Transp => 5,
            ProofForm::Cast => 4,
        }
    }

    fn name(self) -> &'static str {
        match self {
            ProofForm::Refl => "@refl",
            ProofForm::Transp => "@transp",
            ProofForm::Cast => "@cast",
        }
    }
}

/// The comparison operators, each spelled through `<` and `==` as CORE
/// defines them: the operands in order, swapped or not, and whether the
/// result is negated.
fn comparison(op: &str) -> Option<(BoolOp, bool, bool)> {
    Some(match op {
        "<" => (BoolOp::Lt, false, false),
        ">" => (BoolOp::Lt, true, false),
        "<=" => (BoolOp::Lt, true, true),
        ">=" => (BoolOp::Lt, false, true),
        "==" => (BoolOp::Eq, false, false),
        "!=" => (BoolOp::Eq, false, true),
        _ => return None,
    })
}

impl<'a> Checker<'a> {
    /// Whether `e`, standing where a type is expected, is a proposition or a
    /// boolean: `a ~ b`, a comparison, `not`, `&&`, `||` or a constant.
    pub(super) fn is_proposition_shaped(&self, e: Aol<Expr>) -> bool {
        match self.node(e) {
            Expr::BinOp { op, .. } => op.as_str() == "~" || comparison(op.as_str()).is_some(),
            Expr::App(f, _) => matches!(self.node(*f), Expr::Var { module: None, name } if name.as_str() == "not"),
            Expr::If { then, alt, .. } => {
                matches!(self.node(*alt), Expr::Bool(false)) || matches!(self.node(*then), Expr::Bool(true))
            }
            Expr::Bool(_) => true,
            Expr::Var { module: None, name } => matches!(name.as_str(), "true" | "false"),
            Expr::Let { body, .. } => self.is_proposition_shaped(*body),
            _ => false,
        }
    }

    /// The type a proposition written in a type stands for: `a ~ b` itself,
    /// and a boolean `b` as `b ~ true`.
    pub(super) fn proposition_of(&mut self, e: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Result<Type> {
        let s = self.elaborate_sorted(e, tvars)?;
        self.as_proposition(s, self.ast.expr_span(e))
    }

    /// A proposition written in a body, where a name nothing binds is
    /// reported as in an annotation there.
    pub(super) fn proposition_in_body(&mut self, e: Aol<Expr>) -> Result<Type> {
        let s = self.sorted_in_body(e)?;
        self.as_proposition(s, self.ast.expr_span(e))
    }

    /// [`Checker::elaborate_sorted`] in a body, under the variables of the
    /// enclosing signature.
    pub(super) fn sorted_in_body(&mut self, e: Aol<Expr>) -> Result<Sorted> {
        let tvars = self.scoped_tvars.clone();
        let saved = std::mem::replace(&mut self.free_names, FreeNames::Report);
        let s = self.elaborate_sorted(e, &tvars);
        self.free_names = saved;
        self.report_unbound(None);
        s
    }

    /// A value standing where a type is expected: a type as itself, and a
    /// boolean `b` as `b ~ true`.
    pub(super) fn as_proposition(&mut self, s: Sorted, span: Option<Span>) -> Result<Type> {
        match s {
            // Rule [Frontend-Bool-Reflection]
            Sorted::Bool(b) => {
                let t = self.unifier.types.bool_lit(true);
                Ok(self.unifier.types.prop_eq(b, t))
            }
            Sorted::Type(t) | Sorted::Unknown(t) => Ok(t),
            Sorted::Size(_) => Err(diag!(
                Code::TypeMismatch, span.unwrap_or(Span::at(0)), 0,
                "a size stands where a type is expected"
            )),
        }
    }

    /// A value standing where a size is expected.
    pub(super) fn sized(&mut self, s: Sorted, span: Option<Span>) -> Result<Type> {
        match s {
            Sorted::Size(t) => Ok(t),
            Sorted::Unknown(t) => {
                self.unifier.mark_size(t);
                Ok(t)
            }
            s => Err(diag!(
                Code::TypeMismatch, span.unwrap_or(Span::at(0)), 0,
                "expected a size in a type, found {}", s.sort()
            )),
        }
    }

    /// Elaborate `e` where no sort is expected: its form gives the sort.
    /// `tvars` are the type and size variables in scope.
    pub(super) fn elaborate_sorted(&mut self, e: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Result<Sorted> {
        let span = self.ast.expr_span(e);
        let at = span.unwrap_or(Span::at(0));
        match *self.node(e) {
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "~" => {
                let (a, b) = (self.elaborate_sorted(lhs, tvars)?, self.elaborate_sorted(rhs, tvars)?);
                self.same_sort(a, b, at)?;
                // Rule [Frontend-Eq-Form]
                Ok(Sorted::Type(self.unifier.types.prop_eq(a.ty(), b.ty())))
            }
            Expr::BinOp { op, lhs, rhs } if comparison(op.as_str()).is_some() => {
                let (bop, swap, negate) = comparison(op.as_str()).expect("guarded");
                let (a, b) = (self.elaborate_sorted(lhs, tvars)?, self.elaborate_sorted(rhs, tvars)?);
                let (a, b) = if swap { (b, a) } else { (a, b) };
                let cmp = match (a, b) {
                    (Sorted::Size(_) | Sorted::Unknown(_), Sorted::Size(_) | Sorted::Unknown(_)) => {
                        for s in [a, b] {
                            self.unifier.mark_size(s.ty());
                        }
                        self.unifier.types.bool_op(bop, &[a.ty(), b.ty()])
                    }
                    (Sorted::Bool(x), Sorted::Bool(y)) if bop == BoolOp::Eq => self.bool_eq(x, y),
                    _ => {
                        return Err(dependent_only(
                            span,
                            &format!("a comparison of {} and {} in a type", a.sort(), b.sort()),
                        )
                        .with_note("a type compares sizes, and booleans with `==` and `!=`"))
                    }
                };
                Ok(Sorted::Bool(if negate { self.unifier.types.bool_op(BoolOp::Not, &[cmp]) } else { cmp }))
            }
            Expr::BinOp { op, lhs, rhs } if matches!(op.as_str(), "+" | "*") => {
                let (a, b) = (self.sorted_size(lhs, tvars)?, self.sorted_size(rhs, tvars)?);
                let node = if op.as_str() == "+" { TypeNode::NatAdd(a, b) } else { TypeNode::NatMul(a, b) };
                Ok(Sorted::Size(self.unifier.types.add(node)))
            }
            Expr::Int(n) if n >= 0 => Ok(Sorted::Size(self.unifier.types.nat(n as u64))),
            Expr::Bool(b) => Ok(Sorted::Bool(self.unifier.types.bool_lit(b))),
            Expr::App(f, x) if matches!(self.node(f), Expr::Var { module: None, name } if name.as_str() == "not") => {
                let x = self.sorted_bool(x, tvars)?;
                Ok(Sorted::Bool(self.unifier.types.bool_op(BoolOp::Not, &[x])))
            }
            Expr::If { cond, then, alt } if matches!(self.node(alt), Expr::Bool(false)) => {
                let (a, b) = (self.sorted_bool(cond, tvars)?, self.sorted_bool(then, tvars)?);
                Ok(Sorted::Bool(self.unifier.types.bool_op(BoolOp::And, &[a, b])))
            }
            Expr::If { cond, then, alt } if matches!(self.node(then), Expr::Bool(true)) => {
                let (a, b) = (self.sorted_bool(cond, tvars)?, self.sorted_bool(alt, tvars)?);
                Ok(Sorted::Bool(self.unifier.types.bool_op(BoolOp::Or, &[a, b])))
            }
            Expr::Var { module: None, name } => self.sorted_name(name, e, tvars),
            // Rule [Frontend-Let-Transparent]
            Expr::Let { binding, body } => {
                let Pattern::Var(x) = *self.pnode(binding.pat) else { return Err(not_evaluated(span)) };
                let value = signatures::Bound::Written(binding.value, self.type_scope);
                let mut tvars = tvars.clone();
                tvars.remove(&x);
                self.type_env_with(&[(x, value)], |c| c.elaborate_sorted(body, &tvars))
            }
            Expr::Arrow { .. } | Expr::RecordType { .. } | Expr::App(..) => self.sorted_type(e, tvars),
            _ => Err(not_evaluated(span)),
        }
    }

    /// A name where no sort is expected: one a type-level `let` or a motive
    /// binds, a variable of the signature, a local whose value the checker
    /// knows, a `@Nat` constant, a boolean constant or a type.
    fn sorted_name(&mut self, name: StrId, e: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Result<Sorted> {
        let span = self.ast.expr_span(e);
        match self.type_binding(name) {
            Some(signatures::Bound::Written(value, scope)) => {
                return self.type_env_at(scope, |c| c.elaborate_sorted(value, tvars));
            }
            Some(signatures::Bound::Value(v)) => return Ok(v),
            Some(signatures::Bound::Shadowed) | None => {}
        }
        if name.as_str() == "_" {
            return Ok(Sorted::Unknown(self.unifier.fresh()));
        }
        if let Some(s) = self.let_bound(name, tvars) {
            return Ok(s);
        }
        if let Some(&t) = tvars.get(&name) {
            if self.level_names.contains(&t) {
                return Err(diag!(
                    Code::TypeMismatch, span.unwrap_or(Span::at(0)), 0,
                    "`{name}` is a level, which stands only in a universe"
                ));
            }
            return Ok(match self.unifier.is_size(t) {
                true => Sorted::Size(t),
                false => Sorted::Type(t),
            });
        }
        if let Some(t) = self.lookup_local(name) {
            if let Some(size) = self.size_of_req(t) {
                return Ok(Sorted::Size(size));
            }
            if let Some(&s) = self.let_statics.get(&t) {
                return Ok(s);
            }
            return Err(dependent_only(span, "a run-time value in a type")
                .with_note(format!("the checker evaluates what a type compares, and `{name}` is known only at run time")));
        }
        if self.nat_consts.contains_key(&name) {
            return Ok(Sorted::Size(self.nat_const(name, span)?));
        }
        match name.as_str() {
            ty::TRUE => return Ok(Sorted::Bool(self.unifier.types.bool_lit(true))),
            ty::FALSE => return Ok(Sorted::Bool(self.unifier.types.bool_lit(false))),
            _ => {}
        }
        if name.as_str() == ty::UNIVERSE || self.is_known_type(name) {
            return self.sorted_type(e, tvars);
        }
        Err(not_evaluated(span))
    }

    /// A type: what [`Checker::elaborate`] gives, its first error the result.
    fn sorted_type(&mut self, e: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Result<Sorted> {
        let outer = self.unknown_type.take();
        let t = self.elaborate(e, &mut tvars.clone());
        match std::mem::replace(&mut self.unknown_type, outer) {
            Some(d) => Err(d),
            None => Ok(Sorted::Type(t)),
        }
    }

    fn sorted_size(&mut self, e: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Result<Type> {
        let s = self.elaborate_sorted(e, tvars)?;
        self.sized(s, self.ast.expr_span(e))
    }

    fn sorted_bool(&mut self, e: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Result<Type> {
        match self.elaborate_sorted(e, tvars)? {
            Sorted::Bool(t) | Sorted::Unknown(t) => Ok(t),
            s => Err(diag!(
                Code::TypeMismatch, self.ast.expr_span(e).unwrap_or(Span::at(0)), 0,
                "expected a boolean in a type, found {}", s.sort()
            )),
        }
    }

    /// `x == y` of two booleans, as `(x && y) || (not x && not y)`.
    fn bool_eq(&self, x: Type, y: Type) -> Type {
        let types = &self.unifier.types;
        let both = types.bool_op(BoolOp::And, &[x, y]);
        let (nx, ny) = (types.bool_op(BoolOp::Not, &[x]), types.bool_op(BoolOp::Not, &[y]));
        let neither = types.bool_op(BoolOp::And, &[nx, ny]);
        types.bool_op(BoolOp::Or, &[both, neither])
    }

    /// The two sides of `a ~ b` compare values of one kind; two types also
    /// share a universe.
    fn same_sort(&mut self, a: Sorted, b: Sorted, at: Span) -> Result<()> {
        match (a, b) {
            (Sorted::Unknown(_), _) | (_, Sorted::Unknown(_)) => Ok(()),
            (Sorted::Size(_), Sorted::Size(_)) | (Sorted::Bool(_), Sorted::Bool(_)) => Ok(()),
            (Sorted::Type(x), Sorted::Type(y)) => {
                let (lx, ly) = (self.unifier.level_of(x), self.unifier.level_of(y));
                self.unifier.unify(lx, ly, "between the sides of `~`").map_err(|d| d.fill_span(at))
            }
            _ => Err(diag!(
                Code::TypeMismatch, at, 0,
                "the sides of `~` are {} and {}", a.sort(), b.sort();
                note: "`a ~ b` compares two values of one type"
            )),
        }
    }

    /// The local `name`, if a binder in the body binds it.
    pub(super) fn lookup_local(&self, name: StrId) -> Option<Type> {
        self.scopes[1..].iter().rev().find_map(|s| s.get(&name).copied())
    }

    /// The value of the `let`-bound local `name` that a type mentions, when
    /// the checker knows it and the type itself binds no `name` of its own
    /// (`tvars` beyond the enclosing signature's).
    // Rule [Frontend-Let-Transparent]
    pub(super) fn let_bound(&self, name: StrId, tvars: &HashMap<StrId, Type>) -> Option<Sorted> {
        if tvars.get(&name).is_some_and(|t| self.scoped_tvars.get(&name) != Some(t)) {
            return None;
        }
        self.lookup_local(name).and_then(|t| self.let_statics.get(&t).copied())
    }

    /// Remember the value of `let name = value` for the types in its body,
    /// keyed by the local's type `local`, when it is a value the checker
    /// evaluates: a size, a boolean or a type. See Note [Propositions].
    // Rule [Frontend-Let-Transparent]
    pub(super) fn let_static(&mut self, value: Aol<Expr>, local: Type) {
        if !self.is_static_value(value) {
            return;
        }
        let tvars = self.scoped_tvars.clone();
        let save = self.unifier.save();
        match self.elaborate_sorted(value, &tvars) {
            Ok(s @ (Sorted::Size(_) | Sorted::Bool(_) | Sorted::Type(_))) => {
                self.let_statics.insert(local, s);
            }
            _ => self.unifier.restore(save),
        }
    }

    /// Whether `e` is built only from what a proposition evaluates: numbers,
    /// `+`, `*`, comparisons, `not`, `&&`, `||`, boolean constants, types
    /// and names whose values the checker knows.
    pub(super) fn is_static_value(&self, e: Aol<Expr>) -> bool {
        match self.node(e) {
            Expr::Int(n) => *n >= 0,
            Expr::Bool(_) | Expr::Arrow { .. } | Expr::RecordType { .. } => true,
            Expr::BinOp { op, lhs, rhs } => {
                (matches!(op.as_str(), "+" | "*") || comparison(op.as_str()).is_some())
                    && self.is_static_value(*lhs)
                    && self.is_static_value(*rhs)
            }
            Expr::App(f, x) if matches!(self.node(*f), Expr::Var { module: None, name } if name.as_str() == "not") => {
                self.is_static_value(*x)
            }
            Expr::App(f, x) => self.is_type_head(*f) && self.is_static_value(*x),
            Expr::If { cond, then, alt } => {
                (matches!(self.node(*alt), Expr::Bool(false)) || matches!(self.node(*then), Expr::Bool(true)))
                    && [*cond, *then, *alt].iter().all(|x| self.is_static_value(*x))
            }
            Expr::Var { module: None, name } => match self.lookup_local(*name) {
                Some(t) => self.size_of_req(t).is_some() || self.let_statics.contains_key(&t),
                None => matches!(name.as_str(), "true" | "false") || self.is_type_head(e),
            },
            _ => false,
        }
    }

    /// Whether `e` is a type, or a type-level function applied to some of
    /// its arguments: the head of the spine names a type, `@Tensor` or
    /// `@Type`.
    fn is_type_head(&self, e: Aol<Expr>) -> bool {
        match self.node(e) {
            Expr::App(f, x) => self.is_type_head(*f) && self.is_static_value(*x),
            Expr::Var { module: None, name } => {
                self.lookup_local(*name).is_none()
                    && (name.as_str() == ty::UNIVERSE || name.as_str() == "@Tensor" || self.is_known_type(*name))
            }
            _ => false,
        }
    }

    /// The proof form a call `head args` makes, if any. `@cast` with one
    /// argument is the integer cast.
    pub(super) fn proof_head(&self, head: Aol<Expr>, args: usize) -> Option<ProofForm> {
        let Expr::Var { module: None, name } = self.node(head) else { return None };
        if self.lookup_local(*name).is_some() {
            return None;
        }
        match name.as_str() {
            "@refl" => Some(ProofForm::Refl),
            "@transp" => Some(ProofForm::Transp),
            "@cast" if args == ProofForm::Cast.arity() => Some(ProofForm::Cast),
            _ => None,
        }
    }

    /// The proof form a whole call `e` makes, with its arguments.
    pub(super) fn proof_call(&self, e: Aol<Expr>) -> Option<(ProofForm, Vec<Aol<Expr>>)> {
        let mut args = Vec::new();
        let mut head = e;
        while let Expr::App(f, x) = self.node(head) {
            args.push(*x);
            head = *f;
        }
        args.reverse();
        self.proof_head(head, args.len()).map(|form| (form, args))
    }

    /// Check a proof form `e` applied to `args`, against `expected` when it is
    /// known. Each is erased: the call lowers to `{}`, or `@cast`'s to its
    /// value.
    pub(super) fn proof_form(&mut self, e: Aol<Expr>, form: ProofForm, args: &[Aol<Expr>], expected: Option<Type>) -> Result<Type> {
        let at = self.ast.expr_span(e).unwrap_or(Span::at(0));
        if args.len() != form.arity() {
            let usage = match form {
                ProofForm::Refl => "`@refl a` proves `a ~ a`",
                ProofForm::Transp => "`@transp t B u t2 e` moves a proof `u` of `B t` along `e : t ~ t2`",
                ProofForm::Cast => "`@cast A B e x` moves `x : A` to `B` along `e : A ~ B`",
            };
            return Err(diag!(
                Code::TypeMismatch, at, 0,
                "`{}` takes {} argument(s), found {}", form.name(), form.arity(), args.len();
                note: "{usage}"
            ));
        }
        let tvars = self.scoped_tvars.clone();
        let result = match form {
            // Rule [Frontend-Refl]
            ProofForm::Refl => {
                let a = self.sorted_in_body(args[0])?.ty();
                self.type_terms.insert(e);
                let proved = self.unifier.types.prop_eq(a, a);
                if let Some(expected) = expected {
                    self.refl_against(proved, expected, at)?;
                }
                proved
            }
            // Rule [Frontend-Transport]
            ProofForm::Transp => {
                let (t, motive, u, t2, eq) = (args[0], args[1], args[2], args[3], args[4]);
                let (from, to) = (self.sorted_in_body(t)?, self.sorted_in_body(t2)?);
                self.same_sort(from, to, at)?;
                let along = self.unifier.types.prop_eq(from.ty(), to.ty());
                self.check(eq, along)?;
                let before = self.motive_at(motive, from, &tvars)?;
                let after = self.motive_at(motive, to, &tvars)?;
                self.check(u, before)?;
                self.type_terms.insert(e);
                after
            }
            // Rule [Frontend-Cast]
            ProofForm::Cast => {
                let (a, b, eq, x) = (args[0], args[1], args[2], args[3]);
                let (from, to) = (self.sorted_in_body(a)?, self.sorted_in_body(b)?);
                for (s, side) in [(from, a), (to, b)] {
                    if !matches!(s, Sorted::Type(_) | Sorted::Unknown(_)) {
                        return Err(diag!(
                            Code::TypeMismatch, self.ast.expr_span(side).unwrap_or(at), 0,
                            "`@cast` moves a value between types, but this is {}", s.sort()
                        ));
                    }
                }
                self.same_sort(from, to, at)?;
                let along = self.unifier.types.prop_eq(from.ty(), to.ty());
                self.check(eq, along)?;
                self.check(x, from.ty())?;
                self.proof_casts.insert(e, x);
                to.ty()
            }
        };
        Ok(result)
    }

    /// `B v` for a motive `B`: a lambda `\z => P` of one variable whose body
    /// is a proposition, the body with `z` standing for `v`; or a type-level
    /// function returning a proposition, applied to all its arguments but the
    /// last, and then to `v`.
    fn motive_at(&mut self, motive: Aol<Expr>, v: Sorted, tvars: &HashMap<StrId, Type>) -> Result<Type> {
        let at = self.ast.expr_span(motive).unwrap_or(Span::at(0));
        let shown = match *self.node(motive) {
            Expr::Lambda { params, body } => {
                let params = self.ast.slice(params);
                let [param] = params else {
                    return Err(diag!(Code::TypeMismatch, at, 0, "a `@transp` motive binds one variable, `\\z => ...`"));
                };
                let Pattern::Var(z) = *self.pnode(param.pat) else {
                    return Err(diag!(Code::TypeMismatch, at, 0, "a `@transp` motive binds one variable, `\\z => ...`"));
                };
                let mut tvars = tvars.clone();
                tvars.remove(&z);
                self.type_env_with(&[(z, signatures::Bound::Value(v))], |c| c.elaborate_sorted(body, &tvars))?
            }
            _ => self.named_motive_at(motive, v, tvars)?,
        };
        let prop = match shown {
            Sorted::Bool(b) => {
                let t = self.unifier.types.bool_lit(true);
                self.unifier.types.prop_eq(b, t)
            }
            Sorted::Type(t) | Sorted::Unknown(t) => t,
            Sorted::Size(_) => return Err(diag!(Code::TypeMismatch, at, 0, "a `@transp` motive returns a proposition, not a size")),
        };
        let level = self.unifier.level_of(prop);
        if self.unifier.normalize_level(level).ground() != Some(0) {
            return Err(diag!(
                Code::TypeMismatch, at, 0,
                "a `@transp` motive returns a proposition, but this one returns `{}`", self.show_in_def(&[prop])[0];
                help: "move a value of a type along an equality with `@cast A B e x`"
            ));
        }
        Ok(prop)
    }

    /// `F a.. v` for a motive `F a..` naming a type-level function (`Pos`,
    /// `Lt 0`, `M.Pos`) that takes one argument more than it is given.
    fn named_motive_at(&mut self, motive: Aol<Expr>, v: Sorted, tvars: &HashMap<StrId, Type>) -> Result<Sorted> {
        let span = self.ast.expr_span(motive);
        let at = span.unwrap_or(Span::at(0));
        let mut args = Vec::new();
        let mut head = motive;
        while let Expr::App(f, x) = *self.node(head) {
            args.push(x);
            head = f;
        }
        args.reverse();
        let named = match *self.node(head) {
            Expr::Var { module: None, name } if self.lookup_local(name).is_none() => Some((name, name.to_string())),
            Expr::Var { module: Some(m), name } if self.qualifies_type(m, name) => Some((name, format!("{m}.{name}"))),
            // `M.F` parses as a variant of `M` with no payload.
            Expr::Variant { module: None, ty: Some(m), tag, fields } if self.ast.slice(fields).is_empty() && self.qualifies_type(m, tag) => {
                Some((tag, format!("{m}.{tag}")))
            }
            _ => None,
        };
        let Some(((name, written), (params, body))) = named.and_then(|n| self.aliases.get(&n.0).cloned().map(|a| (n, a))) else {
            return Err(dependent_only(span, "a `@transp` motive other than a lambda `\\z => ...` or a type-level function")
                .with_note("a motive names a global returning a proposition, as `$ Pos : (n: @Nat) -> @Type 0 = 0 < n`"));
        };
        if params.len() != args.len() + 1 {
            return Err(diag!(
                Code::TypeMismatch, at, 0,
                "a `@transp` motive takes one argument, but `{written}` applied to {} argument(s) does not",
                args.len();
                note: "`{written}` takes {} argument(s)", params.len();
                note: "a motive is a type-level function applied to all its arguments but the last"
            ));
        }
        let mut values = Vec::with_capacity(params.len());
        for a in &args {
            values.push(self.elaborate_sorted(*a, tvars)?.ty());
        }
        values.push(v.ty());
        let mut sub: HashMap<StrId, Type> = params.iter().copied().zip(values.iter().copied()).collect();
        let expanded = self.elaborate(body, &mut sub);
        Ok(Sorted::Type(self.unifier.types.alias(name, values, expanded)))
    }

    /// Whether `m.name` names the type or type-level function `name`: `m` is
    /// this module, an imported one or an import alias, and `name` is its own.
    fn qualifies_type(&self, m: StrId, name: StrId) -> bool {
        let module = self.alias_modules.get(&m).copied().unwrap_or(m);
        (m == self.module_name || self.module_scopes.contains(&m))
            && self.type_home.get(&name).copied().unwrap_or(self.module_name) == module
    }

    /// Check that `@refl`'s `a ~ a` is the proposition `expected`, saying
    /// which sides differ when it is not.
    fn refl_against(&mut self, proved: Type, expected: Type, at: Span) -> Result<()> {
        let resolved = self.unifier.resolve(expected);
        let Some((l, r)) = self.unifier.types.prop_eq_sides(resolved) else {
            return self.unifier.unify_expected(proved, expected, "against the expected type").map_err(|d| d.fill_span(at));
        };
        let (a, _) = self.unifier.types.prop_eq_sides(proved).expect("built as `a ~ a`");
        let save = self.unifier.save();
        if self.unifier.unify(l, a, "in `@refl`").and_then(|_| self.unifier.unify(r, a, "in `@refl`")).is_ok() {
            return Ok(());
        }
        self.unifier.restore(save);
        let folded: Vec<Option<Type>> = [l, r].iter().map(|&side| self.unifier.fold_bool(side)).collect();
        let shown = self.show_in_def(&[l, r, folded[0].unwrap_or(l), folded[1].unwrap_or(r)]);
        let mut d = diag!(
            Code::TypeMismatch, at, 0,
            "`@refl` proves a value equal to itself, but `{}` and `{}` do not compute to one value", shown[0], shown[1];
            note: "the checker compares the two sides by evaluation, so sides equal only by a lemma need a proof that uses it"
        );
        for i in 0..2 {
            if folded[i].is_some() {
                d = d.with_note(format!("`{}` computes to `{}`", shown[i], shown[i + 2]));
            }
        }
        Err(d)
    }

    /// Show types with the variables of the signature being checked by
    /// their names.
    pub(super) fn show_in_def(&self, tys: &[Type]) -> Vec<String> {
        let names = self.checking_def.map(|d| self.sig_names(d)).unwrap_or_default();
        self.unifier.show_all_named(tys, names)
    }
}

/// Why an expression in a proposition is rejected: it is not a value the
/// checker evaluates.
fn not_evaluated(span: Option<Span>) -> Diagnostic {
    dependent_only(span, "a value other than sizes, booleans and types in a proposition")
        .with_note("a proposition compares sizes (`n + 1`), booleans (`n < 4`) and types (`@Int`)")
}
