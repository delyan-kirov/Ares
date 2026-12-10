//! Written types: turning expressions read as types into [`Type`]s.
//!
//! [`Checker::elaborate`] elaborates a written type: a signature, a field or
//! an alias body, or an expression standing where a type or a size is
//! expected (an explicit `&` argument, a `(t: @Type)` or `(n: @Nat)`
//! argument). Types are expressions (#406), read through
//! [`Checker::shape`]. It validates names (an unknown or hidden type is an
//! error with a fix), checks arities and parameter levels, expands aliases,
//! turns `<...>` effect rows into row types, and turns tensor shapes and the
//! arguments of `@Nat` parameters into sizes.
//!
//! Entry points: [`Checker::elaborate`], [`Checker::written_reporting`].

use super::*;
use super::unify::levels::ParamLevel;
use super::propositions::Sorted;

// ## Binding type variables

/// How elaborating a type treats a lowercase name no binder in scope binds.
/// Either way it stands as a fresh variable, so every look at one signature
/// agrees; only the look that owns the signature reports it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum FreeNames {
    Bind,
    Report,
}

/// A name found unbound while elaborating a type in [`FreeNames::Report`].
pub(super) struct Unbound {
    name: StrId,
    span: Option<Span>,
    ty: Type,
    row: bool,
}

// ## Written types

/// A name a type-level `let`, an applied lambda or a `@transp` motive binds,
/// while its body is elaborated. `outer` is the binding in scope where this
/// one is made.
#[derive(Clone, Copy)]
pub(super) struct TypeBinding {
    name: StrId,
    value: Bound,
    outer: TypeScope,
}

/// What a name in [`Checker::type_env`] stands for.
#[derive(Clone, Copy)]
pub(super) enum Bound {
    /// An expression, written where the scope is in scope.
    Written(Aol<Expr>, TypeScope),
    /// A value already elaborated: a motive's variable at one side of `~`.
    Value(Sorted),
    /// Nothing: an arrow's parameter shadowing an outer binding.
    Shadowed,
}

/// The bindings in scope at a place in a type: the innermost one, by its
/// index in [`Checker::type_env`], or `None` for none.
pub(super) type TypeScope = Option<usize>;

/// An argument of a type application, with the scope it is written in.
type Arg = (Aol<Expr>, TypeScope);

/// What a written type is, with its parts still written.
pub(super) enum Shape {
    Con { module: Option<StrId>, name: StrId },
    Var(StrId),
    Nat(u64),
    SizeAdd(Aol<Expr>, Aol<Expr>),
    SizeMul(Aol<Expr>, Aol<Expr>),
    Sized { size: Aol<Expr>, elem: Aol<Expr> },
    App(Aol<Expr>, Aol<Expr>),
    MetaE(Aol<Expr>),
    Arrow { binder: Option<StrId>, from: Aol<Expr>, effect: Option<EffectRow>, to: Aol<Expr> },
    Unit,
    Tuple(Vec<Aol<Expr>>),
    /// An expression no other shape spells: a proposition, `_`, or a value.
    Term(Aol<Expr>),
    /// `let name = value in body`, which reads as `body` with `name`
    /// standing for `value`.
    Let { name: StrId, value: Aol<Expr>, body: Aol<Expr> },
    /// A lambda applied to arguments, `(\t => {t, t}) @Int`: its body with
    /// each parameter standing for its argument, applied to any left over.
    Beta { body: Aol<Expr>, args: Vec<Aol<Expr>> },
    Record { fields: Vec<(StrId, Aol<Expr>)>, tail: Option<StrId> },
}

impl<'a> Checker<'a> {
    pub(super) fn written_span(&self, at: Aol<Expr>) -> Option<Span> {
        self.ast.expr_span(at)
    }

    /// The shape of a written type: a lowercase name is a variable, any
    /// other a constructor, `M.T` a qualified one, `@Tensor n T` a sized
    /// tensor, a literal or `+`/`*` a size, and what reads as none of these
    /// a term.
    pub(super) fn shape(&self, e: Aol<Expr>) -> Shape {
        if self.is_proposition_shaped(e) {
            return Shape::Term(e);
        }
        let is_tensor = |c: &Self, h: Aol<Expr>| matches!(c.node(h), Expr::Var { module: None, name } if name.as_str() == "@Tensor");
        match *self.node(e) {
            Expr::Arrow { binder, from, ref effect, to } => {
                Shape::Arrow { binder, from, effect: effect.clone(), to }
            }
            Expr::RecordType { fields, tail } => Shape::Record {
                fields: self.ast.slice(fields).iter().map(|f| (f.name, f.ty)).collect(),
                tail,
            },
            Expr::Var { module: None, name } if name.as_str() == "_" || name.as_str() == "@Tensor" => Shape::Term(e),
            Expr::Var { module: None, name } if name.as_str().starts_with(|c: char| c.is_ascii_lowercase()) => Shape::Var(name),
            Expr::Var { module, name } => Shape::Con { module, name },
            Expr::Variant { module: None, ty: Some(m), tag, fields } if self.ast.slice(fields).is_empty() => {
                Shape::Con { module: Some(m), name: tag }
            }
            Expr::App(f, x) => {
                let mut head = f;
                let mut args = 1;
                while let Expr::App(h, _) = *self.node(head) {
                    head = h;
                    args += 1;
                }
                match *self.node(f) {
                    Expr::App(_, size) if args == 2 && is_tensor(self, head) => {
                        Shape::Sized { size: size, elem: x }
                    }
                    _ if args < 2 && is_tensor(self, head) => Shape::Term(e),
                    _ if matches!(self.node(head), Expr::Lambda { .. }) => self.beta(head, e),
                    _ => Shape::App(f, x),
                }
            }
            Expr::Int(n) if n >= 0 => Shape::Nat(n as u64),
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "+" => Shape::SizeAdd(lhs, rhs),
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "*" => Shape::SizeMul(lhs, rhs),
            Expr::Unit => Shape::Unit,
            Expr::Tuple(items) => Shape::Tuple(self.ast.slice(items).iter().map(|&t| t).collect()),
            Expr::Splice(x) => Shape::MetaE(x),
            Expr::Let { binding, body } => match self.type_binder(binding.pat) {
                Some(name) => Shape::Let { name, value: binding.value, body },
                None => Shape::Term(e),
            },
            _ => Shape::Term(e),
        }
    }

    /// The name a `let` or lambda binds in a type: one lowercase variable.
    fn type_binder(&self, pat: Aol<Pattern>) -> Option<StrId> {
        match self.pnode(pat) {
            Pattern::Var(v) if v.as_str().starts_with(|c: char| c.is_ascii_lowercase()) => Some(*v),
            _ => None,
        }
    }

    /// The lambda `head` applied in `e`, as a redex when the lambda binds
    /// plain names.
    fn beta(&self, head: Aol<Expr>, e: Aol<Expr>) -> Shape {
        match self.beta_params(head) {
            Some((_, body)) => Shape::Beta { body, args: self.ast.spine(e).1 },
            None => Shape::Term(e),
        }
    }

    /// What `name` stands for, when a binding being elaborated binds it.
    pub(super) fn type_binding(&self, name: StrId) -> Option<Bound> {
        let mut at = self.type_scope;
        while let Some(i) = at {
            let b = self.type_env[i];
            if b.name == name {
                return Some(b.value);
            }
            at = b.outer;
        }
        None
    }

    /// What `name` stands for, when a type-level `let` or an applied lambda
    /// being elaborated binds it: the value and the scope it was written in.
    fn type_bound(&self, name: StrId) -> Option<(Aol<Expr>, TypeScope)> {
        match self.type_binding(name)? {
            Bound::Written(value, scope) => Some((value, scope)),
            Bound::Value(_) | Bound::Shadowed => None,
        }
    }

    /// The value `name` stands for, when a `@transp` motive binds it.
    fn type_value(&self, name: StrId) -> Option<Sorted> {
        match self.type_binding(name)? {
            Bound::Value(v) => Some(v),
            Bound::Written(..) | Bound::Shadowed => None,
        }
    }

    /// Run `f` in `scope`, as where a bound value, or another definition's
    /// body (`None`), was written.
    pub(super) fn type_env_at<T>(&mut self, scope: TypeScope, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.type_scope, scope);
        let t = f(self);
        self.type_scope = saved;
        t
    }

    /// Run `f` with `bound` in scope, each value written in the scope it
    /// carries.
    pub(super) fn type_env_with<T>(&mut self, bound: &[(StrId, Bound)], f: impl FnOnce(&mut Self) -> T) -> T {
        let (len, saved) = (self.type_env.len(), self.type_scope);
        for &(name, value) in bound {
            self.type_env.push(TypeBinding { name, value, outer: self.type_scope });
            self.type_scope = Some(self.type_env.len() - 1);
        }
        let t = f(self);
        self.type_scope = saved;
        self.type_env.truncate(len);
        t
    }

    /// Whether `head` reduces when applied in a type: a lambda binding plain
    /// names, a `let`, or a name a `let` or a lambda binds.
    fn reduces_applied(&self, head: Aol<Expr>) -> bool {
        match self.node(head) {
            Expr::Lambda { .. } => self.beta_params(head).is_some(),
            Expr::Let { binding, .. } => self.type_binder(binding.pat).is_some(),
            Expr::Var { module: None, name } => self.type_bound(*name).is_some(),
            _ => false,
        }
    }

    /// The names the lambda `head` binds, when each is a plain name.
    fn beta_params(&self, head: Aol<Expr>) -> Option<(Vec<StrId>, Aol<Expr>)> {
        let Expr::Lambda { params, body } = *self.node(head) else { return None };
        let params: Option<Vec<StrId>> = self.ast.slice(params).iter().map(|p| self.type_binder(p.pat)).collect();
        Some((params?, body))
    }

    /// `head` applied to `args` in a type, `at` the whole application. A
    /// lambda binds its parameters to the first arguments and its body takes
    /// the rest (#630); a lambda short of arguments is a function, not a
    /// type. A `let` and a bound name reduce the same way, and any other head
    /// is applied to the arguments as written.
    fn elaborate_applied(&mut self, at: Aol<Expr>, head: Aol<Expr>, mut args: Vec<Arg>, tvars: &mut HashMap<StrId, Type>) -> Type {
        if args.is_empty() {
            return self.elaborate(head, tvars);
        }
        match *self.node(head) {
            Expr::App(..) => {
                let (inner, own) = self.ast.spine(head);
                let here = self.type_scope;
                let mut all: Vec<Arg> = own.into_iter().map(|a| (a, here)).collect();
                all.append(&mut args);
                self.elaborate_applied(at, inner, all, tvars)
            }
            Expr::Var { module: None, name } if self.type_bound(name).is_some() => {
                let (value, scope) = self.type_bound(name).expect("a bound name");
                self.type_env_at(scope, |c| c.elaborate_applied(at, value, args, tvars))
            }
            Expr::Let { binding, body } if self.type_binder(binding.pat).is_some() => {
                let name = self.type_binder(binding.pat).expect("a plain binder");
                let value = Bound::Written(binding.value, self.type_scope);
                self.type_env_with(&[(name, value)], |c| c.elaborate_applied(at, body, args, tvars))
            }
            Expr::Lambda { .. } if self.beta_params(head).is_some() => {
                let (params, body) = self.beta_params(head).expect("a lambda of plain names");
                if args.len() < params.len() {
                    let d = self.not_a_type(at, head);
                    self.defer_type_error(d);
                    return self.unifier.fresh();
                }
                let rest = args.split_off(params.len());
                let bound: Vec<(StrId, Bound)> = params.into_iter().zip(args).map(|(p, (a, scope))| (p, Bound::Written(a, scope))).collect();
                self.type_env_with(&bound, |c| c.elaborate_applied(at, body, rest, tvars))
            }
            _ => self.apply_written(at, head, args, tvars),
        }
    }

    /// `head`, which does not reduce, applied to `args`: an alias expands
    /// with them, and any other head takes them one at a time.
    fn apply_written(&mut self, at: Aol<Expr>, head: Aol<Expr>, args: Vec<Arg>, tvars: &mut HashMap<StrId, Type>) -> Type {
        if let Some(name) = self.alias_head(head, tvars) {
            self.check_hidden_type(head, name);
            let arity = self.aliases[&name].0.len();
            if args.len() > arity {
                let d = diag!(
                    Code::TypeMismatch, self.written_span(at).unwrap_or(Span::at(0)), 0,
                    "type `{name}` takes {arity} parameter(s) but {} were given", args.len()
                );
                self.defer_type_error(d);
            }
            return self.expand_alias(name, &args, tvars);
        }
        let (mut t, kinds) = match self.shape(head) {
            Shape::Con { name, .. } => (self.con_of_ast(head), self.param_kinds(name).unwrap_or_default()),
            _ => (self.elaborate(head, tvars), Vec::new()),
        };
        for (i, (a, scope)) in args.into_iter().enumerate() {
            let a = self.type_env_at(scope, |c| c.arg_of_ast(a, kinds.get(i), tvars));
            t = self.unifier.types.app(t, a);
        }
        t
    }

    /// The head of an application spine and its arguments, in order.
    pub(super) fn written_spine(&self, at: Aol<Expr>) -> (Aol<Expr>, Vec<Aol<Expr>>) {
        let mut args = Vec::new();
        let mut head = at;
        while let Shape::App(h, a) = self.shape(head) {
            args.push(a);
            head = h;
        }
        args.reverse();
        (head, args)
    }

    /// Elaborate an expression standing where a type (`size` false) or a
    /// size is expected inside a body, as an annotation there is: a name
    /// nothing binds is reported unbound, and the first other error met is
    /// the result.
    pub(super) fn written_reporting(&mut self, e: Aol<Expr>, size: bool) -> Result<Type> {
        self.reporting(|c, tvars| {
            let t = match size {
                true => c.size_ty_of_ast(e, tvars),
                false => c.elaborate(e, tvars),
            };
            c.mark_sizes(t);
            Some(t)
        })
    }

    /// Elaborate an expression standing where an effect label is expected,
    /// as [`Checker::written_reporting`] does a type: what an explicit
    /// `&{.l = e}` argument gives a field `l: @Effect`.
    pub(super) fn label_reporting(&mut self, e: Aol<Expr>, span: Span) -> Result<(Type, Type)> {
        self.reporting(|c, tvars| c.label_of(e, span, tvars))
    }

    /// Run `elaborate` under the scope's variables, reporting the names
    /// nothing binds; the first other error met is the result.
    fn reporting<T>(&mut self, elaborate: impl FnOnce(&mut Self, &mut HashMap<StrId, Type>) -> Option<T>) -> Result<T> {
        let mut tvars = self.scoped_tvars.clone();
        let outer = self.unknown_type.take();
        let saved = std::mem::replace(&mut self.free_names, FreeNames::Report);
        let t = elaborate(self, &mut tvars);
        self.free_names = saved;
        self.report_unbound(None);
        match (std::mem::replace(&mut self.unknown_type, outer), t) {
            (Some(d), _) => Err(d),
            (None, Some(t)) => Ok(t),
            (None, None) => unreachable!("an elaboration that gives nothing defers its error"),
        }
    }
}

impl<'a> Checker<'a> {
    /// The variables a signature's `&` fields bind, by name, each fresh and of
    /// its field's kind.
    pub(super) fn sig_tvars(&mut self, sig: Aol<Expr>) -> HashMap<StrId, Type> {
        let mut tvars = self.level_tvars(sig);
        let Some(fields) = self.ast.ctx_params.get(sig).copied() else { return tvars };
        for f in self.ast.slice(fields).to_vec() {
            let t = match self.kind_of_ast(f.ty) {
                Some(ParamKind::Nat) => self.unifier.fresh_nat(),
                Some(ParamKind::Type) => self.leveled_var(f.ty, &tvars),
                Some(ParamKind::Row) => self.unifier.fresh(),
                Some(ParamKind::Effect) => unreachable!("`kind_of_ast` gives no `@Effect`"),
                None if self.is_effect_kind(f.ty) => self.unifier.fresh_label(),
                None => continue,
            };
            tvars.insert(f.name, t);
        }
        tvars
    }

    /// The levels a signature's leading `&{u: @l}` binds, each a fresh
    /// level variable, by name. See Note [Level parameters].
    // Rule [Frontend-Level-Polymorphism]
    pub(super) fn level_tvars(&mut self, sig: Aol<Expr>) -> HashMap<StrId, Type> {
        let mut tvars = HashMap::new();
        let Some(levels) = self.ast.level_params.get(sig).copied() else { return tvars };
        for f in self.ast.slice(levels).to_vec() {
            let l = self.unifier.fresh();
            self.level_names.insert(l);
            tvars.insert(f.name, l);
        }
        tvars
    }

    /// A fresh type variable ranging over the universe `universe` (`@Type`,
    /// `@Type n` or `@Type u` for a level `tvars` binds).
    /// See Note [Level constraints].
    pub(super) fn leveled_var(&mut self, universe: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Type {
        let t = self.unifier.fresh();
        let u = self.elaborate(universe, &mut tvars.clone());
        if let Some(l) = self.unifier.types.universe_level(self.unifier.resolve(u)) {
            self.unifier.set_var_level(t, l);
        }
        t
    }

    /// The type of the type `ty` used as a value: the one universe it lives
    /// in. See Note [Level constraints].
    // Rule [Frontend-Univ]
    pub(super) fn universe_holding(&mut self, ty: Type) -> Type {
        let own = self.unifier.level_of(ty);
        self.unifier.types.universe(own)
    }

    /// The variable `name` stands for: the one `tvars` binds, else a fresh one
    /// of `kind`, recorded as unbound when reporting. A name that is a
    /// value global is that global, as in a term, so reporting says it is a
    /// value: a type, a size or a boolean global is read before this.
    fn free_name(&mut self, name: StrId, span: Option<Span>, tvars: &mut HashMap<StrId, Type>, kind: ParamKind) -> Type {
        if let Some(&t) = tvars.get(&name) {
            if let Some(u) = self.unbound.iter_mut().find(|u| u.name == name) {
                if span.is_some_and(|s| u.span.is_none_or(|w| s.start < w.start)) {
                    u.span = span;
                }
            }
            return t;
        }
        let t = match kind {
            ParamKind::Nat => self.unifier.fresh_nat(),
            ParamKind::Effect => self.unifier.fresh_label(),
            _ => self.unifier.fresh(),
        };
        tvars.insert(name, t);
        let global = self.local_defs.contains(&name) || self.scopes[0].contains_key(&name);
        if self.free_names == FreeNames::Report && global {
            let what = match kind {
                ParamKind::Type => "a type",
                ParamKind::Nat => "a size",
                ParamKind::Row => "a row",
                ParamKind::Effect => "an effect",
            };
            let mut d = diag!(Code::TypeMismatch, span.unwrap_or(Span::at(0)), 0, "`{name}` is a value, not {what}");
            if kind == ParamKind::Type {
                d = d.with_note("a type is a type name, a type-level function applied to its arguments, or a size");
            }
            // A signature read before any body is checked reports it beside
            // the names found unbound; inside a body it is the annotation's error.
            match self.checking_def {
                Some(_) => self.defer_type_error(d),
                None => self.errors.push(d),
            }
        } else if self.free_names == FreeNames::Report {
            self.unbound.push(Unbound { name, span, ty: t, row: kind == ParamKind::Row });
        }
        t
    }

    /// Elaborate `ty` reporting the names nothing binds: `sig` is the
    /// signature it is, whose `&` the fix extends, or `None` for an
    /// annotation inside a body.
    pub(super) fn ty_reporting(&mut self, ty: Aol<Expr>, tvars: &mut HashMap<StrId, Type>, sig: Option<Aol<Expr>>) -> Type {
        let saved = std::mem::replace(&mut self.free_names, FreeNames::Report);
        let (ctx, t) = match sig {
            Some(s) if s == ty => self.sig_and_ctx(s, tvars),
            _ => (None, self.elaborate(ty, tvars)),
        };
        self.free_names = saved;
        if let Some(ctx) = ctx {
            self.mark_sizes(ctx);
        }
        self.mark_sizes(t);
        self.report_unbound(sig);
        if let Some(sig) = sig {
            self.check_ctx_kinds(sig, tvars);
        }
        t
    }

    /// Mark the variables `ty` uses as sizes `@Nat`: tensor sizes, a declared
    /// type's `@Nat` arguments, and the operands of `+` and `*`.
    fn mark_sizes(&mut self, ty: Type) {
        self.unifier.note_tensor_sizes(ty);
        self.mark_param_sizes(ty);
    }

    fn mark_param_sizes(&mut self, ty: Type) {
        let ty = self.unifier.resolve(ty);
        match self.unifier.types.node(ty) {
            TypeNode::App(..) => {
                let mut args = Vec::new();
                let mut head = ty;
                while let TypeNode::App(h, a) = self.unifier.types.node(self.unifier.resolve(head)) {
                    args.push(a);
                    head = h;
                }
                args.reverse();
                if let TypeNode::Con(name) = self.unifier.types.node(self.unifier.resolve(head)) {
                    for (kind, &a) in self.param_kinds(name).unwrap_or_default().iter().zip(&args) {
                        if *kind == ParamKind::Nat {
                            self.unifier.mark_size(a);
                        }
                    }
                }
                for a in args {
                    self.mark_param_sizes(a);
                }
            }
            TypeNode::NatAdd(a, b) | TypeNode::NatMul(a, b) => {
                self.unifier.mark_size(a);
                self.unifier.mark_size(b);
            }
            TypeNode::Arrow(from, to, _) => {
                self.mark_param_sizes(from);
                self.mark_param_sizes(to);
            }
            TypeNode::Tuple(items) => {
                for t in self.unifier.types.items(items).to_vec() {
                    self.mark_param_sizes(t);
                }
            }
            TypeNode::Record(row) => self.mark_param_sizes(row),
            TypeNode::RowField(_, t, rest) => {
                self.mark_param_sizes(t);
                self.mark_param_sizes(rest);
            }
            _ => {}
        }
    }

    /// A `&{n: @Type}` field the signature uses as a size is a `@Nat`.
    fn check_ctx_kinds(&mut self, sig: Aol<Expr>, tvars: &HashMap<StrId, Type>) {
        let Some(fields) = self.ast.ctx_params.get(sig).copied() else { return };
        for f in self.ast.slice(fields).to_vec() {
            let used_as_size = tvars.get(&f.name).is_some_and(|t| self.unifier.is_size_var(*t));
            if self.kind_of_ast(f.ty) != Some(ParamKind::Type) || !used_as_size {
                continue;
            }
            let written = self.ast.expr_span(f.ty).unwrap_or(f.span);
            let shown = self.ast.ty_source(f.ty).unwrap_or_else(|| ty::UNIVERSE.to_string());
            let mut d = diag!(
                Code::TypeMismatch, f.span, 0,
                "`{}` is a `{shown}`, but the signature uses it as a size", f.name
            );
            if shown != ty::UNIVERSE {
                d = d.with_note(format!("`{shown}` stands for `{}`", ty::UNIVERSE));
            }
            self.errors.push(
                d.with_note("a size is a `@Nat`")
                    .with_fix(format!("make `{}` a `@Nat`", f.name), vec![Edit::new(written, "@Nat")], Applicability::MachineApplicable),
            );
        }
    }

    /// The error for the names found unbound, with the fix that binds them in
    /// the signature's leading `&`.
    pub(super) fn report_unbound(&mut self, sig: Option<Aol<Expr>>) {
        let mut unbound = std::mem::take(&mut self.unbound);
        unbound.sort_by_key(|u| u.span.map_or(usize::MAX, |s| s.start));
        if unbound.is_empty() {
            return;
        }
        let names: Vec<(StrId, Option<Span>, ParamKind)> = unbound
            .iter()
            .map(|u| {
                let kind = match (u.row, self.unifier.is_size_var(u.ty)) {
                    _ if self.unifier.is_label(u.ty) => ParamKind::Effect,
                    (true, _) => ParamKind::Row,
                    (false, true) => ParamKind::Nat,
                    (false, false) => ParamKind::Type,
                };
                (u.name, u.span, kind)
            })
            .collect();
        let fields = ctx_fields(&names);
        let binder = match (sig, self.checking_def.zip(self.checking_sig)) {
            (Some(s), _) => Binder::Signature(self.ctx_insertion(s, &fields)),
            (None, Some((def, s))) => Binder::Body(Some((def, self.ctx_insertion(s, &fields)))),
            (None, None) => Binder::Body(None),
        };
        let d = unbound_names(&names, binder);
        self.errors.push(d);
    }

    /// The edit adding `fields` to the `&` that opens `sig`, or a new one
    /// in front of it.
    fn ctx_insertion(&self, sig: Aol<Expr>, fields: &[String]) -> CtxEdit {
        let mut bound: Vec<UseField> = Vec::new();
        for map in [&self.ast.level_params, &self.ast.ctx_params] {
            if let Some(fs) = map.get(sig) {
                bound.extend(self.ast.slice(*fs).iter().copied());
            }
        }
        let leading = bound.iter().filter(|f| f.before == 0).map(|f| f.span.end).max();
        match leading {
            Some(end) => CtxEdit { extends: true, edit: Some(Edit::new(Span::at(end), format!(", {}", fields.join(", ")))) },
            None => CtxEdit {
                extends: false,
                edit: self.ast.expr_span(sig).map(|s| Edit::new(Span::at(s.start), format!("&{{{}}} -> ", fields.join(", ")))),
            },
        }
    }

    /// Check that each `&` field of signature `sig` that unification solves
    /// binds a type, a size or a row, or with `labels` (a global's signature)
    /// an effect.
    pub(super) fn check_ctx_fields(&mut self, sig: Aol<Expr>, labels: bool) {
        for f in self.sort_fields(sig) {
            // A sort written through a type-level global, `n: Size`, is
            // elaborated for its own errors: a `@Type` field's is already.
            let bare = matches!(self.ast.expr(f.ty), Expr::Var { module: None, name } if name.as_str().starts_with('@'));
            if !bare && self.kind_of_ast(f.ty) != Some(ParamKind::Type) {
                let mut tvars = self.level_tvars(sig);
                self.elaborate(f.ty, &mut tvars);
            }
            if self.kind_of_ast(f.ty).is_some() {
                continue;
            }
            if self.is_effect_kind(f.ty) {
                if labels {
                    continue;
                }
                self.errors.push(label_variable(Some(f.span)));
                continue;
            }
            self.errors.push(dependent_only(Some(f.span), "a `&` field of this sort"));
        }
    }
}

// ## Type names

impl<'a> Checker<'a> {
    /// Is `name` a usable type: a built-in base type, or a struct/union/alias
    /// declared here or imported? A bare name that is none of these is a typo (a
    /// type variable is a lowercase name).
    pub(super) fn unknown_type(&self, name: StrId) -> Diagnostic {
        let d = diag!(Code::TypeUnbound, Span::at(0), 0, "unknown type `{name}`");
        let known = self
            .structs
            .keys()
            .chain(self.unions.keys())
            .chain(self.aliases.keys())
            .map(|k| k.as_str())
            .chain(BASE_TYPES.iter().copied());
        match utilities::error::closest(name.as_str(), known) {
            Some(n) => d.with_fix(
                format!("did you mean `{n}`?"),
                vec![Edit::new(Span::at(0), n)],
                Applicability::MaybeIncorrect,
            ),
            None => d.with_note(
                "a type variable is written as a lowercase name; a capitalized type must be declared",
            ),
        }
    }

    /// Record `name` as one of this module's own types, displacing a hidden
    /// one of the same name an import brought in.
    pub(super) fn claim_type_name(&mut self, name: StrId) {
        self.type_home.insert(name, self.module_name);
        let aliased = self.alias_types.remove(&name).is_some();
        if self.hidden_types.remove(&name).is_some() || aliased {
            self.structs.remove(&name);
            self.unions.remove(&name);
            self.aliases.remove(&name);
        }
    }

    /// A type this module wrote naming a hidden type: one only an import's
    /// declarations reach. Deferred like the other type-name errors.
    pub(super) fn check_hidden_type(&mut self, at: Aol<Expr>, name: StrId) {
        if let (Some(owners), true) = (self.ambiguous_imports.get(&name), self.imported_types.contains_key(&name)) {
            let qualified = matches!(self.shape(at), Shape::Con { module: Some(_), .. });
            if qualified || self.is_foreign(at) || self.unknown_type.is_some() {
                return;
            }
            let list = owners.iter().map(|m| format!("`{m}.{name}`")).collect::<Vec<_>>().join(" or ");
            let mut d = diag!(
                Code::AmbiguousName, Span::at(0), 0,
                "`{name}` is imported from more than one module";
                note: "types and values share one namespace: a type is a global of type `@Type`";
                help: "qualify it as {list}"
            );
            if let Some(span) = self.written_span(at) {
                d = d.fill_span(span);
            }
            self.unknown_type = Some(d);
            return;
        }
        if let Some(&alias) = self.alias_types.get(&name) {
            let qualified = matches!(self.shape(at), Shape::Con { module: Some(_), .. });
            if qualified || self.is_foreign(at) || self.unknown_type.is_some() {
                return;
            }
            let mut d = diag!(
                Code::TypeUnbound, Span::at(0), 0,
                "type `{name}` is imported qualified-only";
                note: "`$ @import {alias} = {}` brings in no bare names", self.alias_modules[&alias]
            );
            if let Some(span) = self.written_span(at) {
                d = d.fill_span(span).with_fix(
                    format!("write `{alias}.{name}`"),
                    vec![Edit::new(span, format!("{alias}.{name}"))],
                    Applicability::MachineApplicable,
                );
            }
            self.unknown_type = Some(d);
            return;
        }
        let Some(&home) = self.hidden_types.get(&name) else {
            return;
        };
        if self.is_foreign(at) || self.unknown_type.is_some() {
            return;
        }
        let mut d = diag!(Code::TypeUnbound, Span::at(0), 0, "type `{name}` is not imported");
        d = self.with_import_fix(d, home.as_str());
        if let Some(span) = self.written_span(at) {
            d = d.fill_span(span);
        }
        self.unknown_type = Some(d);
    }

    /// `Type.Tag` naming a type an aliased-only import brought in, without the
    /// alias. A bare `.Tag` is fine: the expected type picks the union.
    pub(super) fn unqualified_alias_ctor(&self, module: Option<StrId>, ty: Option<StrId>, tag: StrId) -> Option<Diagnostic> {
        let ty = ty?;
        let alias = *self.alias_types.get(&ty)?;
        if module.is_some() {
            return None;
        }
        Some(diag!(
            Code::TypeUnbound, Span::at(0), 0,
            "type `{ty}` is imported qualified-only";
            note: "`$ @import {alias} = {}` brings in no bare names", self.alias_modules[&alias];
            help: "write `{alias}.{ty}.{tag}`"
        ))
    }

    /// `A.B` in a literal or pattern, read as struct `B` when `A` qualifies
    /// imported names (a module or an import alias) rather than naming a union
    /// (#449). A name means one thing in a scope, so this never competes with
    /// the union reading.
    pub(super) fn module_struct(&self, module: Option<StrId>, ty: Option<StrId>, tag: StrId) -> Option<StrId> {
        let qualifier = ty?;
        let is_module = self.module_scopes.contains(&qualifier) || qualifier == self.module_name;
        (module.is_none() && is_module && !self.unions.contains_key(&qualifier) && self.structs.contains_key(&tag))
            .then_some(tag)
    }

    /// Whether a lowercase name in a type means a global rather than a type
    /// variable: a type-level function.
    pub(super) fn is_type_global(&self, name: StrId) -> bool {
        self.aliases.contains_key(&name) || self.nat_consts.contains_key(&name)
    }

    /// The size a `@Nat` constant unfolds to, glued to its name so errors
    /// show it as written. Only what conversion can decide unfolds: a literal,
    /// another constant, and `+`/`*` of them. See Note [Glued aliases].
    pub(super) fn nat_const(&mut self, name: StrId, span: Option<Span>) -> Result<Type> {
        if self.unfolding.contains(&name) {
            return Err(diag!(Code::TypeCycle, Span::at(0), 0, "the size `{name}` unfolds to itself"));
        }
        let body = self.nat_consts[&name];
        let outer = self.unknown_type.take();
        self.unfolding.push(name);
        let value = self.type_env_at(None, |c| c.size_ty_of_ast(body, &mut HashMap::new()));
        self.unfolding.pop();
        match std::mem::replace(&mut self.unknown_type, outer) {
            Some(d) if self.unfolding.is_empty() => Err(d.fill_span(span.unwrap_or(Span::at(0)))),
            Some(d) => Err(d),
            None => Ok(self.unifier.types.alias(name, Vec::new(), value)),
        }
    }

    /// A `@Nat` constant's body, which conversion evaluates: a literal,
    /// another constant, or `+`/`*` of them.
    fn const_size_of_ast(&mut self, ty: Aol<Expr>, span: Option<Span>, tvars: &mut HashMap<StrId, Type>) -> Type {
        match self.shape(ty) {
            Shape::Nat(n) => self.unifier.types.add(TypeNode::Nat(n)),
            Shape::Var(name) if self.nat_consts.contains_key(&name) => self.nat_const(name, span).unwrap_or_else(|d| {
                self.defer_type_error(d);
                self.unifier.fresh_nat()
            }),
            Shape::SizeAdd(a, b) => {
                let (x, y) = (self.size_ty_of_ast(a, tvars), self.size_ty_of_ast(b, tvars));
                self.unifier.types.add(TypeNode::NatAdd(x, y))
            }
            Shape::SizeMul(a, b) => {
                let (x, y) = (self.size_ty_of_ast(a, tvars), self.size_ty_of_ast(b, tvars));
                self.unifier.types.add(TypeNode::NatMul(x, y))
            }
            _ => {
                let mut d = dependent_only(span, UNEVALUATED_SIZE);
                if let Some(outer) = self.unfolding.first() {
                    d = d.with_note(format!("`{outer}` stands in a type, so the checker evaluates its definition"));
                }
                self.defer_type_error(d);
                self.unifier.fresh_nat()
            }
        }
    }

    pub(super) fn is_known_type(&self, name: StrId) -> bool {
        is_base_type(name.as_str())
            || self.structs.contains_key(&name)
            || self.unions.contains_key(&name)
            || self.aliases.contains_key(&name)
    }

    /// The type of a type written in term position: its kind. A declared type
    /// takes `@Nat` for each parameter it uses as a size and `@Type` for the
    /// rest; a base type takes its element type. `None` when `name` is not a
    /// type.
    pub(super) fn type_kind(&mut self, name: StrId) -> Option<Type> {
        let kinds = self.param_kinds(name)?;
        // A data type lives in the universe of its largest parameter, and at
        // level 1 without one.
        let froms: Vec<Type> = kinds
            .iter()
            .map(|k| match k {
                ParamKind::Type => self.unifier.fresh_universe(),
                ParamKind::Nat => self.unifier.types.con(ty::NAT),
                ParamKind::Row => self.unifier.types.con(StrId::intern("@Row")),
                ParamKind::Effect => self.unifier.types.con(StrId::intern("@Effect")),
            })
            .collect();
        let one = self.unifier.types.add(TypeNode::Level(1));
        let result = froms
            .iter()
            .filter_map(|f| self.unifier.types.universe_level(*f))
            .fold(one, |acc, l| self.unifier.types.add(TypeNode::LevelMax(acc, l)));
        let mut kind = self.unifier.types.universe(result);
        for (k, from) in kinds.iter().zip(froms).rev() {
            let from = match k {
                ParamKind::Type => from,
                ParamKind::Nat => self.unifier.types.con(ty::NAT),
                ParamKind::Row => self.unifier.types.con(StrId::intern("@Row")),
                ParamKind::Effect => self.unifier.types.con(StrId::intern("@Effect")),
            };
            kind = self.unifier.types.arrow(from, kind);
        }
        Some(kind)
    }

    /// Why an expression in type position that did not reduce to a type is
    /// rejected. Choosing a type by a value (`if`, a match) is a large
    /// elimination, which needs the kernel; any other expression is a value.
    fn not_a_type(&self, at: Aol<Expr>, e: Aol<Expr>) -> Diagnostic {
        let span = self.written_span(at);
        let d = match self.ast.expr(e) {
            Expr::If { .. } | Expr::Match { .. } => return dependent_only(span, "a type chosen by a value"),
            Expr::Lambda { .. } => diag!(
                Code::TypeMismatch, Span::at(0), 0,
                "a function stands where a type is expected";
                help: "apply it to its arguments, or name it as a type-level function `$ f : @Type -> @Type = \\t => ...`"
            ),
            Expr::App(..) if self.ast.lambda_headed(e) => diag!(
                Code::TypeMismatch, Span::at(0), 0,
                "a lambda in a type reduces only when each parameter is a name";
                note: "it then reduces to its body; a parameter that takes its argument apart leaves a value"
            ),
            Expr::List(items) if self.ast.slice(*items).len() == 1 => {
                let size = match self.ast.expr(self.ast.slice(*items)[0]) {
                    Expr::Int(n) => n.to_string(),
                    _ => "n".to_string(),
                };
                diag!(
                    Code::TypeMismatch, Span::at(0), 0,
                    "a list stands where a type is expected";
                    help: "a sized tensor is written `@Tensor {size} T`"
                )
            }
            _ => diag!(
                Code::TypeMismatch, Span::at(0), 0,
                "a value stands where a type is expected";
                note: "a type is a type name, a type-level function applied to its arguments, or a size"
            ),
        };
        match span {
            Some(s) => d.fill_span(s),
            None => d,
        }
    }

    /// The type parameters a user-declared type constructor takes, if `name` is
    /// a struct, union, or alias (the ones whose arity we track).
    pub(super) fn type_params(&self, name: StrId) -> Option<&[StrId]> {
        self.structs
            .get(&name)
            .map(|i| i.params.as_slice())
            .or_else(|| self.unions.get(&name).map(|i| i.params.as_slice()))
            .or_else(|| self.aliases.get(&name).map(|(p, _)| p.as_slice()))
    }

    /// Flag a type constructor applied to the wrong number of arguments
    /// (`Weirdtype Int Int Int` for a two-parameter `Weirdtype`). Under-application
    /// is flagged only when `exact`: there are no higher-kinded parameters, so a
    /// struct or union is only ever a type once fully applied, but an alias may be
    /// left under-applied (its missing parameters become fresh variables).
    /// Deferred like other type-name errors.
    pub(super) fn check_type_arity(&mut self, at: Aol<Expr>, exact: bool) {
        let (head, args) = self.written_spine(at);
        let count = args.len();
        if let Shape::Con { name, .. } | Shape::Var(name) = self.shape(head) {
            if let Some(params) = self.type_params(name) {
                let arity = params.len();
                if count < arity && exact && self.unknown_type.is_none() {
                    let mut d = diag!(
                        Code::TypeMismatch, Span::at(0), 0,
                        "type `{name}` takes {arity} parameter(s) but {count} {} given",
                        if count == 1 { "was" } else { "were" };
                        note: "a type constructor is a type only once it is applied to every parameter";
                        help: "write `{name} {}`, with a type for each parameter",
                            params.iter().map(|p| p.as_str()).collect::<Vec<_>>().join(" ")
                    );
                    if let Some(span) = self.written_span(at) {
                        d = d.fill_span(span);
                    }
                    self.unknown_type = Some(d);
                }
                if count > arity && self.unknown_type.is_none() {
                    let mut d = diag!(
                        Code::TypeMismatch, Span::at(0), 0,
                        "type `{name}` takes {arity} parameter(s) but {count} were given"
                    );
                    if let Some(span) = self.written_span(at) {
                        d = d.fill_span(span);
                    }
                    self.unknown_type = Some(d);
                }
            }
        }
    }

    /// If `ty` is an alias applied to zero or more arguments, expand it: bind the
    /// alias's parameters to the arguments (a fresh variable for any not supplied,
    /// so an under-applied alias stays polymorphic, as for structs) and elaborate
    /// the body under that binding. Returns None when the spine head is not an alias.
    pub(super) fn try_expand_alias(&mut self, ty: Aol<Expr>, tvars: &mut HashMap<StrId, Type>) -> Option<Type> {
        let (cur, args) = self.written_spine(ty);
        let name = self.alias_head(cur, tvars)?;
        self.check_hidden_type(cur, name);
        self.check_type_arity(ty, false);
        let here = self.type_scope;
        let args: Vec<Arg> = args.into_iter().map(|a| (a, here)).collect();
        Some(self.expand_alias(name, &args, tvars))
    }

    /// The alias `cur` names. A lowercase name is a global in scope before
    /// it is a type variable, unless the type already binds it (a
    /// parameter, or a variable met earlier in the same signature).
    fn alias_head(&self, cur: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Option<StrId> {
        let name = match self.shape(cur) {
            Shape::Con { name, .. } => name,
            Shape::Var(name) if !tvars.contains_key(&name) => name,
            _ => return None,
        };
        self.aliases.contains_key(&name).then_some(name)
    }

    /// The alias `name` with its parameters bound to `args`, each read in
    /// the scope it carries.
    fn expand_alias(&mut self, name: StrId, args: &[Arg], tvars: &mut HashMap<StrId, Type>) -> Type {
        let (params, body) = self.aliases[&name].clone();
        let mut sub: HashMap<StrId, Type> = HashMap::new();
        let mut written = Vec::new();
        let levels = self.alias_param_levels.get(&name).cloned().unwrap_or_default();
        let kinds = self.param_kinds(name).unwrap_or_default();
        for (i, p) in params.iter().enumerate() {
            let t = match args.get(i) {
                Some(&(a, scope)) => self.type_env_at(scope, |c| c.arg_of_ast(a, kinds.get(i), tvars)),
                None => self.unifier.fresh(),
            };
            if let Some(Some(n)) = levels.get(i) {
                let own = self.unifier.level_of(t);
                let at = self.unifier.types.add(TypeNode::Level(*n));
                if let Err(d) = self.unifier.unify(at, own, "in a type argument") {
                    let span = args.get(i).and_then(|a| self.written_span(a.0)).unwrap_or(Span::at(0));
                    self.universe_errors.push(d.fill_span(span));
                }
            }
            if i < args.len() {
                written.push(t);
            }
            sub.insert(*p, t);
        }
        // An argument is elaborated before the body shows where it lands, so a
        // variable passed to a size parameter (`Matrix m n a`) is marked `Nat` here.
        let outer = std::mem::replace(&mut self.in_type_global, true);
        let expanded = self.type_env_at(None, |c| c.elaborate(body, &mut sub));
        self.in_type_global = outer;
        self.unifier.note_tensor_sizes(expanded);
        if args.len() != params.len() {
            return expanded;
        }
        self.unifier.types.alias(name, written, expanded)
    }

    /// An argument of a declared type or an alias: a size where its
    /// parameter `kind` is a `@Nat`, else a type.
    fn arg_of_ast(&mut self, arg: Aol<Expr>, kind: Option<&ParamKind>, tvars: &mut HashMap<StrId, Type>) -> Type {
        match kind {
            Some(ParamKind::Nat) => self.size_ty_of_ast(arg, tvars),
            _ => self.elaborate(arg, tvars),
        }
    }

    /// Whether `at` is a type an import's declarations wrote.
    fn is_foreign(&self, at: Aol<Expr>) -> bool {
        self.foreign_tys.contains(&at)
    }

    /// Keep the first type error met while elaborating a type, reported once the
    /// definition is checked (see `unknown_type`).
    pub(super) fn defer_type_error(&mut self, d: Diagnostic) {
        if self.unknown_type.is_none() {
            self.unknown_type = Some(d);
        }
    }
}

// ## Effect rows

impl<'a> Checker<'a> {
    /// Elaborate an effect row: each entry's label extended onto the tail. The
    /// tail is the written one together with one per `!X` entry still waiting to
    /// be spliced (all one row variable), or the closed row when there is none.
    /// Each label is an effect, of kind `@Effect`; a `foreign` row, one an
    /// import's declarations wrote, may name effects this module does not see.
    pub(super) fn row_of_ast(
        &mut self,
        entries: Slice<RowEntry>,
        tail: Option<StrId>,
        span: Option<Span>,
        foreign: bool,
        tvars: &mut HashMap<StrId, Type>,
    ) -> Type {
        let ast = self.ast;
        let mut labels: Vec<(Type, Type)> = Vec::new();
        let mut tails: Vec<Type> = Vec::new();
        if let Some(t) = tail {
            match tvars.get(&t).copied() {
                // `<l>`: a row of the one effect `l` stands for.
                Some(l) if self.unifier.is_label(l) && ast.slice(entries).is_empty() => {
                    let args = self.unifier.label_args(l);
                    labels.push((l, args));
                }
                Some(l) if self.unifier.is_label(l) => self.defer_type_error(diag!(
                    Code::TypeMismatch, span.unwrap_or(Span::at(0)), 0,
                    "`{t}` is an effect, not a row";
                    note: "the tail of a row after `|` is a variable of kind `@Row`, standing for any other effects";
                    help: "write `{t}` among the row's effects, before the `|`"
                )),
                _ => {
                    let v = self.free_name(t, span, tvars, ParamKind::Row);
                    tails.push(v);
                }
            }
        }
        for entry in ast.slice(entries) {
            // `<!X>`: the labels are unknown until the driver splices them, so
            // the entry stands as an open tail.
            if let Some(expr) = entry.meta {
                self.meta_splice_operand(expr);
                tails.push(self.unifier.fresh());
                continue;
            }
            let args: Vec<Aol<Expr>> = ast.slice(entry.args).to_vec();
            if let Some(label) = self.label_of_name(entry.name, &args, entry.span, foreign, tvars) {
                labels.push(label);
            }
        }
        let mut row = match tails.split_first() {
            None => self.unifier.types.row_empty(),
            Some((&first, rest)) => {
                for &other in rest {
                    if let Err(d) = self.unifier.unify(first, other, "in an effect row") {
                        self.defer_type_error(d);
                    }
                }
                first
            }
        };
        for &(label, args) in labels.iter().rev() {
            row = self.unifier.types.add(TypeNode::RowExtend(label, args, row));
        }
        row
    }

    /// The label variable a lowercase label `name` names: one of kind
    /// `@Effect` the signature binds, or a new one reported unbound. `None`,
    /// with the error deferred, for a variable of another kind.
    /// See Note [Effect label variables].
    fn label_var_of(&mut self, name: StrId, span: Span, tvars: &mut HashMap<StrId, Type>) -> Option<Type> {
        match tvars.get(&name).copied() {
            Some(l) if self.unifier.is_label(l) => Some(l),
            Some(t) => {
                let what = if self.unifier.is_size_var(t) { "a size" } else { "a row or a type" };
                self.defer_type_error(diag!(
                    Code::TypeMismatch, span, 0,
                    "`{name}` is {what}, not an effect";
                    note: "a row's entries are effects; a variable standing for one is bound `{name}: @Effect`"
                ));
                None
            }
            None => Some(self.free_name(name, Some(span), tvars, ParamKind::Effect)),
        }
    }

    /// An effect label `name` applied to `args`, and the arguments its row
    /// entry carries: a declared effect, or a label variable in scope. `None`,
    /// with the error deferred, for anything else. A `foreign` label, one an
    /// import's declarations wrote, may name effects this module does not see.
    fn label_of_name(
        &mut self,
        name: StrId,
        args: &[Aol<Expr>],
        span: Span,
        foreign: bool,
        tvars: &mut HashMap<StrId, Type>,
    ) -> Option<(Type, Type)> {
        if name.as_str().starts_with(|c: char| c.is_ascii_lowercase()) {
            if !args.is_empty() {
                self.defer_type_error(diag!(
                    Code::TypeMismatch, span, 0,
                    "an effect variable takes no arguments";
                    note: "a variable of kind `@Effect` stands for a whole effect, its arguments included"
                ));
                return None;
            }
            let l = self.label_var_of(name, span, tvars)?;
            return Some((l, self.unifier.label_args(l)));
        }
        if self.aliases.contains_key(&name) {
            self.defer_type_error(diag!(
                Code::TypeMismatch, span, 0,
                "type alias `{name}` is not an effect";
                help: "an effect row names effects; a set of them is a `@Code` global \
                       spliced as `<!name>`"
            ));
            return None;
        }
        if !foreign {
            if let Some(d) = self.not_an_effect(name, span) {
                self.defer_type_error(d);
                return None;
            }
        }
        let tys: Vec<Type> = args.iter().map(|&a| self.elaborate(a, tvars)).collect();
        let args = self.effect_label_tys(name, tys, span);
        Some((self.unifier.types.con_id(name), args))
    }

    /// An effect label written as an expression, and its arguments: what an
    /// explicit `&{.l = State @Int}` gives a field `l: @Effect`.
    fn label_of(&mut self, at: Aol<Expr>, span: Span, tvars: &mut HashMap<StrId, Type>) -> Option<(Type, Type)> {
        let (head, args) = self.written_spine(at);
        match self.shape(head) {
            Shape::Con { name, .. } | Shape::Var(name) => self.label_of_name(name, &args, span, false, tvars),
            _ => {
                self.defer_type_error(diag!(Code::TypeMismatch, span, 0, "an effect is named, as in `State` or `State @Int`"));
                None
            }
        }
    }

    /// Why the row label `name` is not an effect: it is a type, or nothing
    /// declared here or imported. `None` for an effect.
    fn not_an_effect(&self, name: StrId, span: Span) -> Option<Diagnostic> {
        let own = self.effect_self.is_some_and(|(e, _)| e == name);
        if own || self.effect_arity.contains_key(&name) || BUILTIN_EFFECTS.contains(&name.as_str()) {
            return None;
        }
        if self.is_known_type(name) {
            return Some(diag!(
                Code::TypeMismatch, span, 0,
                "`{name}` is a type, not an effect";
                note: "an effect row holds effects, whose kind is `@Effect`, not `@Type`"
            ));
        }
        let d = diag!(Code::TypeUnbound, span, 0, "unknown effect `{name}`");
        let known = self.effect_arity.keys().map(|k| k.as_str()).chain(BUILTIN_EFFECTS.iter().copied());
        Some(match utilities::error::closest(name.as_str(), known) {
            Some(n) => d.with_fix(format!("did you mean `{n}`?"), vec![Edit::new(span, n)], Applicability::MaybeIncorrect),
            None => d.with_note("an effect is declared `$ Name : @Effect = op : Type, ...` here or in an imported module"),
        })
    }

    /// The row arguments of the effect `name` given the elaborated `tys`,
    /// fresh ones for each parameter when none is written.
    pub(super) fn effect_label_tys(&mut self, name: StrId, tys: Vec<Type>, span: Span) -> Type {
        if tys.is_empty() {
            if let Some((own, own_args)) = self.effect_self {
                if own == name {
                    return own_args;
                }
            }
        }
        let arity = self.effect_arity.get(&name).copied();
        match arity {
            Some(0) if !tys.is_empty() => self.defer_type_error(diag!(
                Code::TypeMismatch, span, 0,
                "effect `{name}` takes no parameters";
                note: "only an effect declared with parameters is applied in a row"
            )),
            Some(n) if !tys.is_empty() && tys.len() != n => self.defer_type_error(diag!(
                Code::TypeMismatch, span, 0,
                "effect `{name}` takes {n} parameter(s) but {} were given", tys.len();
                help: "write all of them, or none to leave them to inference"
            )),
            _ => {}
        }
        let tys = match tys.is_empty() {
            true => (0..arity.unwrap_or(0)).map(|_| self.unifier.fresh()).collect(),
            false => tys,
        };
        if tys.is_empty() {
            self.unifier.types.row_empty()
        } else {
            self.unifier.types.tuple(tys)
        }
    }

    /// Check the operand of a type or row splice `!X` under the `<@Meta>`
    /// ambient against `@Code`, so a string literal there is a quotation. See
    /// `Shape::MetaE` in `elaborate`. The operand is its own boundary, as a `$ !`
    /// directive is: what it plans (a quotation's hole instances) resolves here,
    /// apart from the requirements of any definition it sits in.
    pub(super) fn meta_splice_operand(&mut self, expr: Aol<Expr>) {
        let ambient = self.meta_ambient();
        let saved = std::mem::replace(&mut self.ambient, ambient);
        let sites = self.deferred_sites.clone();
        let outer = (std::mem::take(&mut self.pending), std::mem::take(&mut self.ctx_pending), std::mem::take(&mut self.pending_fields));
        let code = self.unifier.types.con("@Code");
        let _ = self
            .check(expr, code)
            .and_then(|_| self.solve_pending())
            .and_then(|_| self.resolve_pending_ctx())
            .and_then(|_| self.settle_fields());
        (self.pending, self.ctx_pending, self.pending_fields) = outer;
        self.deferred_sites = sites;
        self.ambient = saved;
    }
}

// ## Elaboration

impl<'a> Checker<'a> {
    /// Elaborate a tensor size: a `Nat` literal, or a (Nat-kinded) size variable
    /// bound by name in `tvars` so `@Tensor n T -> @Tensor n U` shares the one size.
    pub(super) fn size_ty_of_ast(&mut self, ty: Aol<Expr>, tvars: &mut HashMap<StrId, Type>) -> Type {
        let span = self.written_span(ty);
        if let Shape::Var(name) = self.shape(ty) {
            if let Some((value, scope)) = self.type_bound(name) {
                return self.type_env_at(scope, |c| c.size_ty_of_ast(value, tvars));
            }
            if let Some(v) = self.type_value(name) {
                return match self.sized(v, span) {
                    Ok(t) => t,
                    Err(d) => {
                        self.defer_type_error(d);
                        self.unifier.fresh_nat()
                    }
                };
            }
        }
        if !self.unfolding.is_empty() {
            return self.const_size_of_ast(ty, span, tvars);
        }
        match self.shape(ty) {
            Shape::Nat(n) => self.unifier.types.add(TypeNode::Nat(n)),
            // Rule [Frontend-Let-Transparent]
            Shape::Var(name) if matches!(self.let_bound(name, tvars), Some(Sorted::Size(_))) => {
                self.let_bound(name, tvars).expect("guarded").ty()
            }
            Shape::Var(name) if !tvars.contains_key(&name) && self.nat_consts.contains_key(&name) => {
                self.const_size_of_ast(ty, span, tvars)
            }
            // A `@Nat` field or `(n: @Nat)` parameter in scope holds its size.
            Shape::Var(name) if !tvars.contains_key(&name) && self.lookup_local(name).and_then(|t| self.size_of_req(t)).is_some() => {
                let t = self.lookup_local(name).expect("looked up");
                self.size_of_req(t).expect("a size field")
            }
            // A local the checker cannot evaluate, such as a parameter.
            Shape::Var(name) if !tvars.contains_key(&name) && self.free_names == FreeNames::Report && self.lookup_local(name).is_some() => {
                self.defer_type_error(dependent_only(span, "a size that is a run-time value").with_note(format!(
                    "the checker evaluates a `let` of a size, and `{name}` is known only at run time"
                )));
                self.unifier.fresh_nat()
            }
            Shape::Var(name) => self.free_name(name, span, tvars, ParamKind::Nat),
            Shape::SizeAdd(a, b) => {
                let (x, y) = (
                    self.size_ty_of_ast(a, tvars),
                    self.size_ty_of_ast(b, tvars),
                );
                self.unifier.types.add(TypeNode::NatAdd(x, y))
            }
            Shape::SizeMul(a, b) => {
                let (x, y) = (
                    self.size_ty_of_ast(a, tvars),
                    self.size_ty_of_ast(b, tvars),
                );
                self.unifier.types.add(TypeNode::NatMul(x, y))
            }
            Shape::Term(e) if is_wildcard(self.ast, e) => {
                let t = self.unifier.fresh_nat();
                self.wildcards.push((span.unwrap_or(Span::at(0)), t));
                t
            }
            // Anything else conversion cannot evaluate: a call (`f n`), `-`.
            Shape::Term(_) | Shape::App(..) => {
                self.defer_type_error(dependent_only(span, UNEVALUATED_SIZE));
                self.unifier.fresh_nat()
            }
            _ => self.elaborate(ty, tvars),
        }
    }

    /// The value of an `Int` literal expression, else `None` (used to read the
    /// compile-time bounds of a range that builds a sized tensor).
    pub(super) fn int_literal(&self, e: Aol<Expr>) -> Option<i64> {
        match self.node(e) {
            Expr::Int(n) => Some(*n),
            _ => None,
        }
    }

    /// Peel one axis of a sized-tensor type `@tensor size elem` into
    /// `(size, elem)`.
    pub(super) fn tensor_parts(&self, ty: Type) -> Option<(Type, Type)> {
        self.unifier.tensor_spine(ty)
    }

    /// An application spine whose arity the caller has already checked: the
    /// partial applications inside it (`Pair @Int` in `Pair @Int @Str`) are not
    /// types of their own, so they are not checked again.
    /// Each argument is a size where the head's parameter is a `@Nat`.
    pub(super) fn spine_of_ast(&mut self, ty: Aol<Expr>, tvars: &mut HashMap<StrId, Type>) -> Type {
        let (head, args) = self.written_spine(ty);
        let (mut t, kinds) = match self.shape(head) {
            Shape::Con { name, .. } => (self.con_of_ast(head), self.param_kinds(name).unwrap_or_default()),
            _ => (self.elaborate(head, tvars), Vec::new()),
        };
        for (i, a) in args.into_iter().enumerate() {
            let a = self.arg_of_ast(a, kinds.get(i), tvars);
            t = self.unifier.types.app(t, a);
        }
        t
    }

    /// A written application of a declared type puts each argument at the
    /// level its parameter takes. See Note [Declaration levels].
    fn check_decl_args(&mut self, ty: Aol<Expr>, applied: Type) {
        let (cur, written) = self.written_spine(ty);
        let Shape::Con { name, .. } = self.shape(cur) else { return };
        let Some(decl) = self.unifier.decl_levels.get(&name).cloned() else { return };
        let mut args = Vec::new();
        let mut t = applied;
        while let TypeNode::App(h, a) = self.unifier.types.node(t) {
            args.push(a);
            t = h;
        }
        args.reverse();
        for ((param, &arg), &at) in decl.params.iter().zip(&args).zip(&written) {
            let span = self.written_span(at).unwrap_or(Span::at(0));
            match *param {
                ParamLevel::Stated(n) => {
                    let own = self.unifier.level_of(arg);
                    let level = self.unifier.types.add(TypeNode::Level(n));
                    if let Err(d) = self.unifier.unify(level, own, "in a type argument") {
                        self.universe_errors.push(d.fill_span(span));
                    }
                }
                ParamLevel::Free { at_most: Some(m) } => {
                    let own = self.unifier.level_of(arg);
                    let level = self.unifier.types.add(TypeNode::Level(m));
                    self.unifier.constrain_level(own, level, Some(span));
                }
                ParamLevel::Like(i) => {
                    if let Some(&first) = args.get(i) {
                        let (own, other) = (self.unifier.level_of(arg), self.unifier.level_of(first));
                        if let Err(d) = self.unifier.unify(other, own, "in a type argument") {
                            self.universe_errors.push(d.fill_span(span));
                        }
                    }
                }
                ParamLevel::Free { at_most: None } | ParamLevel::Other => {}
            }
        }
    }

    /// `(x: A) -> B` whose result names `x`: a dependent function type, which
    /// needs the elaborator of #406. Until then `x` in `B` is a type variable.
    fn dependent_arrow(&mut self, arrow: Aol<Expr>, binder: StrId, to: Aol<Expr>) {
        let Some(at) = self.written_mention(to, binder) else { return };
        if self.unknown_type.is_some() {
            return;
        }
        let name_span = self.ast.binder_spans.get(arrow).copied().unwrap_or(Span::at(0));
        let span = self.written_span(at).unwrap_or(name_span);
        self.unknown_type = Some(
            diag!(
                Code::UnexpectedToken, span, 0,
                "the result type names the parameter `{binder}`, which needs dependent types";
                note: "a function type whose result depends on its argument comes with \
                       dependent types (#406); until then `{binder}` here is a type variable";
                help: "rename the parameter, or the type variable if that is what you meant"
            )
            .with_label(name_span, "the parameter"),
        );
    }

    /// The first place `at` names the type variable `name`. A term is not
    /// looked into.
    fn written_mention(&self, at: Aol<Expr>, name: StrId) -> Option<Aol<Expr>> {
        let row_mentions = |row: &Option<EffectRow>| row.as_ref().is_some_and(|row| row.tail == Some(name));
        match self.shape(at) {
            Shape::Var(v) if v == name => Some(at),
            Shape::Var(_) | Shape::Con { .. } | Shape::Nat(_) | Shape::Unit | Shape::MetaE(_) | Shape::Term(_) => None,
            Shape::Let { value, body, .. } => self.written_mention(value, name).or_else(|| self.written_mention(body, name)),
            Shape::Beta { body, args, .. } => {
                args.into_iter().find_map(|a| self.written_mention(a, name)).or_else(|| self.written_mention(body, name))
            }
            Shape::SizeAdd(a, b) | Shape::SizeMul(a, b) | Shape::App(a, b) | Shape::Sized { size: a, elem: b } => {
                self.written_mention(a, name).or_else(|| self.written_mention(b, name))
            }
            Shape::Arrow { from, effect, to, .. } => {
                if row_mentions(&effect) {
                    return Some(at);
                }
                let args: Vec<Aol<Expr>> = effect.as_ref().map_or_else(Vec::new, |row| {
                    self.ast.slice(row.entries).iter().flat_map(|e| self.ast.slice(e.args).to_vec()).collect()
                });
                self.written_mention(from, name)
                    .or_else(|| self.written_mention(to, name))
                    .or_else(|| args.into_iter().find_map(|a| self.written_mention(a, name)))
            }
            Shape::Tuple(items) => items.into_iter().find_map(|t| self.written_mention(t, name)),
            Shape::Record { fields, tail } => {
                if tail == Some(name) {
                    return Some(at);
                }
                fields.into_iter().find_map(|(_, t)| self.written_mention(t, name))
            }
        }
    }

    pub(super) fn con_of_ast(&mut self, ty: Aol<Expr>) -> Type {
        let Shape::Con { name, .. } = self.shape(ty) else {
            unreachable!("con_of_ast on a non-constructor");
        };
        let sort = self.in_type_global && matches!(name.as_str(), "@Row" | "@Effect");
        if !sort && !self.is_known_type(name) && self.unknown_type.is_none() {
            let mut d = match self.effect_arity.contains_key(&name) || BUILTIN_EFFECTS.contains(&name.as_str()) {
                true => diag!(
                    Code::TypeMismatch, Span::at(0), 0,
                    "`{name}` is an effect, not a type";
                    note: "an effect has kind `@Effect` and labels an effect row, as in `A -> <{name}> B`"
                ),
                false => self.unknown_type(name),
            };
            if let Some(span) = self.written_span(ty) {
                d = d.fill_span(span);
            }
            self.unknown_type = Some(d);
        }
        self.check_hidden_type(ty, name);
        self.unifier.types.con(name)
    }

    /// Elaborate a level: a number, a level `tvars` binds, a level plus a
    /// number, or `@max a b`. The level of `@Type l`, of an explicit
    /// `&{.u = l}` argument and of the sides of a level constraint.
    /// See Note [Level parameters].
    pub(super) fn level_of_ast(&mut self, ty: Aol<Expr>, tvars: &HashMap<StrId, Type>) -> Result<Type> {
        let is_max = |c: &Self, t: Aol<Expr>| matches!(c.shape(t), Shape::Con { module: None, name } if name.as_str() == "@max");
        let span = self.written_span(ty).unwrap_or(Span::at(0));
        let bad = || diag!(Code::TypeMismatch, span, 0, "a level is a number, a level name, `l + n` or `@max a b`");
        match self.shape(ty) {
            Shape::Nat(n) => match u32::try_from(n) {
                Ok(n) => Ok(self.unifier.types.add(TypeNode::Level(n))),
                Err(_) => Err(diag!(
                    Code::TypeMismatch, span, 0,
                    "the level {n} is too large";
                    note: "a level is below 2^32"
                )),
            },
            Shape::Var(name) => match tvars.get(&name) {
                Some(&l) if self.level_names.contains(&l) => Ok(l),
                _ => Err(self.unbound_level(name, span, tvars)),
            },
            Shape::SizeAdd(l, k) => {
                let l = self.level_of_ast(l, tvars)?;
                match self.shape(k) {
                    Shape::Nat(k) if u32::try_from(k).is_ok() => Ok(self.unifier.types.add(TypeNode::LevelAdd(l, k as u32))),
                    _ => Err(bad()),
                }
            }
            Shape::App(f, b) if matches!(self.shape(f), Shape::App(m, _) if is_max(self, m)) => {
                let Shape::App(_, a) = self.shape(f) else { unreachable!("matched above") };
                let (a, b) = (self.level_of_ast(a, tvars)?, self.level_of_ast(b, tvars)?);
                Ok(self.unifier.types.add(TypeNode::LevelMax(a, b)))
            }
            _ => Err(bad()),
        }
    }

    /// `name` stands where a level does, and no `&{name: @l}` binds it.
    pub(super) fn unbound_level(&self, name: StrId, span: Span, tvars: &HashMap<StrId, Type>) -> Diagnostic {
        let known: Vec<&str> = tvars.iter().filter(|(_, t)| self.level_names.contains(t)).map(|(n, _)| n.as_str()).collect();
        let mut d = diag!(
            Code::TypeUnbound, span, 0,
            "the level `{name}` is not bound";
            note: "a level is bound in the signature's first `&`, as in `&{{{name}: @l}} -> ...`"
        );
        if let Some(c) = utilities::error::closest(name.as_str(), known.iter().copied()) {
            d = d.with_help(format!("did you mean `{c}`?"));
        }
        d
    }

    /// Elaborate a written type, an expression read in type position.
    pub(super) fn elaborate(&mut self, ty: Aol<Expr>, tvars: &mut HashMap<StrId, Type>) -> Type {
        let span = self.written_span(ty);
        if let Shape::Var(name) = self.shape(ty) {
            if let Some((value, scope)) = self.type_bound(name) {
                return self.type_env_at(scope, |c| c.elaborate(value, tvars));
            }
        }
        // A local `let` of a type, or of a boolean, is what it binds, and a
        // motive's variable is the side of `~` it stands for.
        // Rule [Frontend-Let-Transparent]
        if let Shape::Var(name) = self.shape(ty) {
            if let Some(s) = self.type_value(name).or_else(|| self.let_bound(name, tvars)) {
                return match self.as_proposition(s, span) {
                    Ok(t) => t,
                    Err(d) => {
                        self.defer_type_error(d);
                        self.unifier.fresh()
                    }
                };
            }
        }
        let (head, args) = self.ast.spine(ty);
        if !args.is_empty() && self.reduces_applied(head) {
            let here = self.type_scope;
            return self.elaborate_applied(ty, head, args.into_iter().map(|a| (a, here)).collect(), tvars);
        }
        // An alias at the head of an application spine expands first, so `MapInt Bool`
        // substitutes into `Map Int Bool` rather than forming `App(alias, Bool)`.
        if let Some(t) = self.try_expand_alias(ty, tvars) {
            return t;
        }
        match self.shape(ty) {
            // A bare `@Type` is a universe at a fresh level, which the
            // definition's scheme generalises. See Note [Universe levels].
            Shape::Con { module: None, name } if name.as_str() == ty::UNIVERSE => self.unifier.fresh_universe(),
            Shape::App(head, level) if matches!(self.shape(head), Shape::Con { module: None, name } if name.as_str() == ty::UNIVERSE) => {
                let level = self.level_of_ast(level, tvars).unwrap_or_else(|d| {
                    self.defer_type_error(d);
                    self.unifier.fresh()
                });
                self.unifier.types.universe(level)
            }
            Shape::Con { .. } => {
                self.check_type_arity(ty, true);
                self.con_of_ast(ty)
            }
            Shape::Var(name) if !tvars.contains_key(&name) && self.nat_consts.contains_key(&name) => {
                self.const_size_of_ast(ty, span, tvars)
            }
            Shape::Var(name) if tvars.get(&name).is_some_and(|t| self.level_names.contains(t)) => {
                self.defer_type_error(diag!(
                    Code::TypeMismatch, span.unwrap_or(Span::at(0)), 0,
                    "`{name}` is a level, which stands only in a universe";
                    help: "write `@Type {name}` for the universe at level `{name}`"
                ));
                self.unifier.fresh()
            }
            Shape::Var(name) if tvars.get(&name).is_some_and(|t| self.unifier.is_label(*t)) => {
                self.defer_type_error(diag!(
                    Code::TypeMismatch, span.unwrap_or(Span::at(0)), 0,
                    "`{name}` is an effect, not a type";
                    note: "a variable of kind `@Effect` stands for one effect of a row, as in `A -> <{name} | e> B`"
                ));
                self.unifier.fresh()
            }
            // Rule [Frontend-Bool-Reflection]
            Shape::Var(name) if !tvars.contains_key(&name) && matches!(name.as_str(), ty::TRUE | ty::FALSE) => {
                let b = self.unifier.types.bool_lit(name.as_str() == ty::TRUE);
                let t = self.unifier.types.bool_lit(true);
                self.unifier.types.prop_eq(b, t)
            }
            // A local the checker cannot evaluate, such as a parameter.
            Shape::Var(name) if !tvars.contains_key(&name) && self.free_names == FreeNames::Report && self.lookup_local(name).is_some() => {
                self.defer_type_error(dependent_only(span, "a run-time value in a type").with_note(format!(
                    "the checker evaluates a `let` of a type, a size or a boolean, and `{name}` is known only at run time"
                )));
                self.unifier.fresh()
            }
            Shape::Var(name) => self.free_name(name, span, tvars, ParamKind::Type),
            Shape::App(head, size) if matches!(self.shape(head), Shape::Con { module: None, name } if name == SIZE_OF) => {
                let size = self.size_ty_of_ast(size, tvars);
                let head = self.unifier.types.con(StrId::intern(SIZE_OF));
                self.unifier.types.app(head, size)
            }
            Shape::App(..) => {
                self.check_type_arity(ty, true);
                let applied = self.spine_of_ast(ty, tvars);
                self.check_decl_args(ty, applied);
                applied
            }
            // `!X` in type position: infer `X` (so its calls/overloads resolve
            // for lowering) and require it to build `@Code`; the spliced-in type is
            // unknown until the driver's expand loop runs `X`, so it stands as a
            // fresh variable here. Only reachable in a lenient (pre-expansion)
            // round; the final strict compile sees the substituted concrete type.
            //
            // Signatures are elaborated before any global is in scope, so every
            // name the operand mentions takes the lenient branch here even though
            // lowering resolves it. Those are not deferred sites: holding the
            // operand back for them would hold it forever.
            Shape::MetaE(expr) => {
                self.meta_splice_operand(expr);
                self.unifier.fresh()
            }
            Shape::Nat(n) => self.unifier.types.add(TypeNode::Nat(n)),
            // A size expression written in type position (only well-formed inside a
            // `[..]`); elaborate it as a size so kind-checking flags any misuse.
            Shape::SizeAdd(..) | Shape::SizeMul(..) => self.size_ty_of_ast(ty, tvars),
            Shape::Sized { size, elem } => {
                let size_ty = self.size_ty_of_ast(size, tvars);
                let elem_ty = self.elaborate(elem, tvars);
                tensor_type(&self.unifier.types, size_ty, elem_ty)
            }
            // `_`: a type left to elaboration, a fresh variable whatever uses it
            // solves.
            Shape::Term(e) if is_wildcard(self.ast, e) => {
                let t = self.unifier.fresh();
                self.wildcards.push((span.unwrap_or(Span::at(0)), t));
                t
            }
            // A proposition, or a boolean standing for `b ~ true`.
            Shape::Term(e) if self.is_proposition_shaped(e) => {
                match self.proposition_of(e, tvars) {
                    Ok(t) => t,
                    Err(d) => {
                        let d = match span {
                            Some(span) => d.fill_span(span),
                            None => d,
                        };
                        self.defer_type_error(d);
                        // A proposition still, so the error is not followed
                        // by one about its universe.
                        let (a, b) = (self.unifier.fresh(), self.unifier.fresh());
                        self.unifier.types.prop_eq(a, b)
                    }
                }
            }
            Shape::Term(e) => {
                if self.unknown_type.is_none() {
                    self.unknown_type = Some(self.not_a_type(ty, e));
                }
                self.unifier.fresh()
            }
            Shape::Arrow { from, effect, to, binder } => {
                // `(t: @Type) -> B` and `(n: @Nat) -> B`: `B` may name the
                // parameter, whose argument fixes it at each call.
                let singleton = match (binder, self.kind_of_ast(from)) {
                    (Some(name), Some(kind @ (ParamKind::Type | ParamKind::Nat))) => {
                        let v = match kind {
                            ParamKind::Nat => self.unifier.fresh_nat(),
                            _ => self.leveled_var(from, tvars),
                        };
                        tvars.insert(name, v);
                        let head = if kind == ParamKind::Nat { SIZE_OF } else { ty::TYPE_OF };
                        let head = self.unifier.types.con(StrId::intern(head));
                        Some(self.unifier.types.app(head, v))
                    }
                    (Some(name), _) => {
                        self.dependent_arrow(ty, name, to);
                        tvars.entry(name).or_insert_with(|| self.unifier.fresh());
                        None
                    }
                    (None, _) => None,
                };
                // An unannotated arrow is pure.
                let eff = match effect {
                    Some(row) => {
                        let foreign = self.is_foreign(ty);
                        self.row_of_ast(row.entries, row.tail, row.tail_span, foreign, tvars)
                    }
                    None => self.unifier.types.row_empty(),
                };
                let f = match singleton {
                    Some(s) => s,
                    None => self.elaborate(from, tvars),
                };
                let t = match binder {
                    Some(b) if self.type_binding(b).is_some() => self.type_env_with(&[(b, Bound::Shadowed)], |c| c.elaborate(to, tvars)),
                    _ => self.elaborate(to, tvars),
                };
                self.unifier.types.arrow_eff(f, t, eff)
            }
            Shape::Let { name, value, body } => {
                let value = Bound::Written(value, self.type_scope);
                self.type_env_with(&[(name, value)], |c| c.elaborate(body, tvars))
            }
            Shape::Beta { .. } => {
                let (head, args) = self.ast.spine(ty);
                let here = self.type_scope;
                self.elaborate_applied(ty, head, args.into_iter().map(|a| (a, here)).collect(), tvars)
            }
            Shape::Unit => self.unifier.types.con(ty::UNIT),
            Shape::Tuple(items) => {
                let mapped: Vec<Type> =
                    items.into_iter().map(|t| self.elaborate(t, tvars)).collect();
                self.unifier.types.tuple(mapped)
            }
            Shape::Record { fields, tail } => {
                // A record type: `{ x: A | r }` is open (row variable tail), `{ x: A,
                // y: B }` is closed (empty tail). Records are real, name-keyed types;
                // positional/scalar values promote to them at call sites.
                let rest = match tail {
                    Some(tvar) => self.free_name(tvar, span, tvars, ParamKind::Row),
                    None => self.unifier.types.row_empty(),
                };
                let mut row = rest;
                for &(name, written) in fields.iter().rev() {
                    let fty = self.elaborate(written, tvars);
                    row = self.unifier.types.row_field(name, fty, row);
                }
                self.unifier.types.record(row)
            }
        }
    }
}

/// What conversion evaluates in a size is literals, size variables, `@Nat`
/// constants, `+` and `*`; anything else waits for the elaborator of #406.
const UNEVALUATED_SIZE: &str = "a size other than literals, size variables, `@Nat` constants, `+` and `*`";

/// The `name: @Kind` fields that bind `names` in a `&`.
pub(super) fn ctx_fields(names: &[(StrId, Option<Span>, ParamKind)]) -> Vec<String> {
    names.iter().map(|(n, _, k)| format!("{n}: {}", k.written())).collect()
}

/// What binds the names an [`unbound_names`] error reports, with the edit
/// that binds them there if one can be made.
pub(super) enum Binder {
    /// A global's or effect operation's signature, whose leading `&` takes them.
    Signature(CtxEdit),
    /// A constructor's `&`.
    Constructor(CtxEdit),
    /// An annotation inside a body: the signature of the enclosing definition,
    /// by name, when there is one.
    Body(Option<(StrId, CtxEdit)>),
}

/// The edit binding names in a `&`: one that `extends` the `&` already
/// opening the signature, or one that adds a `&` in front of it.
pub(super) struct CtxEdit {
    pub(super) extends: bool,
    pub(super) edit: Option<Edit>,
}

/// The error for type variables nothing binds, `names` in order of first use,
/// each with the kind its uses give.
pub(super) fn unbound_names(names: &[(StrId, Option<Span>, ParamKind)], binder: Binder) -> Diagnostic {
    let fields = ctx_fields(names);
    let quoted: Vec<String> = names.iter().map(|(n, _, _)| format!("`{n}`")).collect();
    let (shown, verb) = match quoted.as_slice() {
        [one] => (one.clone(), "is"),
        [init @ .., last] => (format!("{} and {last}", init.join(", ")), "are"),
        [] => unreachable!("at least one unbound name"),
    };
    let first = names[0].1.unwrap_or(Span::at(0));
    let note = match binder {
        Binder::Constructor(_) => {
            "a constructor binds its own variables in `&`, as in `Cons: &{n: @Nat} -> {a, Vec a n} -> Vec a (n + 1)`"
        }
        _ => "a signature binds its type variables in `&`, as in `&{t: @Type} -> t -> t`",
    };
    let mut d = Diagnostic::error(Code::TypeUnbound, first, 0, format!("{shown} {verb} not bound")).with_note(note);
    for (_, span, _) in &names[1..] {
        if let Some(span) = span {
            d = d.with_label(*span, "");
        }
    }
    let (whose, ctx, applicability) = match binder {
        Binder::Signature(ctx) => ("the signature".to_string(), ctx, Applicability::MachineApplicable),
        Binder::Constructor(ctx) => ("the constructor".to_string(), ctx, Applicability::MachineApplicable),
        Binder::Body(Some((def, ctx))) => (format!("the signature of `{def}`"), ctx, Applicability::MaybeIncorrect),
        Binder::Body(None) => return d.with_help("write `_` for a type left to inference"),
    };
    let fix = match ctx.extends {
        true => format!("bind {shown} in the `&` opening {whose}"),
        false => format!("bind {shown} in a new `&` opening {whose}"),
    };
    d = match ctx.edit {
        Some(edit) => d.with_fix(fix, vec![edit], applicability),
        None => d.with_help(format!("{fix}: `&{{{}}} -> ...`", fields.join(", "))),
    };
    let inferable = names.iter().any(|(_, _, k)| matches!(k, ParamKind::Type | ParamKind::Nat));
    match applicability {
        Applicability::MaybeIncorrect if inferable => d.with_help("or write `_` for a type left to inference"),
        _ => d,
    }
}
