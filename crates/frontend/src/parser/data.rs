//! The abstract syntax tree, in handle form.
//!
//! Nodes carry no lifetime. A child is an [`Aol`] handle into one of the [`Ast`]
//! stores (`Aol<Expr>`, `Aol<Pattern>`) rather than a `&'a` reference,
//! and every name/string is a [`StrId`] into the [`Ast`]'s interner rather than a
//! slice of the source. So the whole tree is self-owned: it outlives the source
//! it was parsed from, it can be annotated by node identity (see
//! [`utilities::SecondaryMap`]), and it can be rewritten in place ([`utilities::Store::commit`]).
//!
//! The tree stays close to the surface syntax: sequencing/pipes/cons and other
//! sugar are kept as explicit nodes ([`Expr::BinOp`], [`Expr::List`], ...), which
//! [`crate::desugar`] removes.

use utilities::{Aol, SecondaryMap, Slice, Span, Store, StrId};

/// The `@extern` ABI that names a runtime builtin rather than a foreign symbol.
pub const BUILTIN_ABI: &str = "ares";

/// The `@extern` ABI of a load from C memory: `{ p: @Ptr, i: @Int } -> T` reads
/// element `i` of a C array of `T` at `p`. It names no symbol or library.
pub const LOAD_ABI: &str = "load";

/// The stores that back a parsed tree. Every handle in the tree indexes into one
/// of these; reads go through [`Store::lookup`]. Names are [`StrId`]s into the
/// process-wide interner.
///
/// Variable-length child lists are NOT boxed onto the node; they are runs in a
/// per-element-type [`Store`], addressed by a [`Slice`] handle. Read one with
/// [`Ast::slice`] and build one with [`Ast::make_slice`] (both generic over the
/// element type via the [`Sliced`] trait), so the whole tree stays arena-owned and
/// frees all at once.
#[derive(Clone, Default)]
pub struct Ast {
    pub exprs: Store<Expr>,
    pub pats: Store<Pattern>,
    // Backing stores for the tree's variable-length runs, one per element type.
    expr_seqs: Store<Aol<Expr>>,
    pat_seqs: Store<Aol<Pattern>>,
    str_seqs: Store<StrId>,
    field_decls: Store<FieldDecl>,
    entry_splices: Store<EntrySplice>,
    record_type_fields: Store<RecordTypeField>,
    field_inits: Store<FieldInit>,
    field_pats: Store<FieldPat>,
    payload_fields: Store<PayloadField>,
    variant_decls: Store<VariantDecl>,
    clauses: Store<Clause>,
    arms: Store<Arm>,
    lam_params: Store<LamParam>,
    row_entries: Store<RowEntry>,
    items: Store<Item>,
    item_spans: Store<ItemSpan>,
    slice_slots: Store<SliceSlot>,
    use_fields: Store<UseField>,
    /// The level parameters of a signature's leading `&{u: @l, ...} ->`,
    /// keyed by the signature (the handle `Item::Def::sig` and the checker's
    /// context tables carry). Each field's `ty` is its `@l`.
    pub level_params: SecondaryMap<Expr, Slice<UseField>>,
    /// The `if` that closes a signature's leading `&`, `{n: @l, m: @l if
    /// n < m}`: the constraints on its levels, keyed like
    /// [`Ast::level_params`].
    pub level_constraints: SecondaryMap<Expr, Aol<Expr>>,
    /// The other `&` fields of a signature, keyed like
    /// [`Ast::level_params`], in the order written. What each is the checker
    /// decides from its type (#590): a sort (`@Type`, `@Nat`, `@Row`,
    /// `@Effect`, or a global standing for one) binds a variable unification
    /// solves; any other field is an instance or a proof, passed in the
    /// definition's one leading context parameter.
    pub ctx_params: SecondaryMap<Expr, Slice<UseField>>,
    /// Source span of each `Expr` node, for diagnostics. Populated by the parser;
    /// a node absent here (e.g. one synthesized by a later pass) has no span.
    pub expr_spans: SecondaryMap<Expr, Span>,
    /// Source span of each `Pattern` node, for diagnostics on match arms.
    pub pat_spans: SecondaryMap<Pattern, Span>,
    /// Source span of the name of each named-parameter arrow `(x: A) -> B`.
    pub binder_spans: SecondaryMap<Expr, Span>,
    /// A definition body's lambda whose leading parameters the parser added for
    /// its signature (the instance fields and the parameters the signature binds),
    /// with how many: the written ones follow.
    pub sig_bound: SecondaryMap<Expr, u32>,
    /// The `@Class` declarations, keyed by their signature, whose universe the
    /// parser reads as `@Type`: a dictionary is a record to everything after
    /// the instance search.
    pub classes: SecondaryMap<Expr, ()>,
}

/// An element type stored in a run: names the [`Store`] on the [`Ast`] that holds
/// its runs, so [`Ast::slice`] / [`Ast::make_slice`] work uniformly.
pub trait Sliced: Sized {
    fn store(ast: &Ast) -> &Store<Self>;
    fn store_mut(ast: &mut Ast) -> &mut Store<Self>;
}

macro_rules! sliced {
    ($($ty:ty => $field:ident),+ $(,)?) => {$(
        impl Sliced for $ty {
            fn store(ast: &Ast) -> &Store<Self> { &ast.$field }
            fn store_mut(ast: &mut Ast) -> &mut Store<Self> { &mut ast.$field }
        }
    )+};
}

sliced! {
    Aol<Expr> => expr_seqs,
    Aol<Pattern> => pat_seqs,
    StrId => str_seqs,
    FieldDecl => field_decls,
    EntrySplice => entry_splices,
    RecordTypeField => record_type_fields,
    FieldInit => field_inits,
    FieldPat => field_pats,
    PayloadField => payload_fields,
    VariantDecl => variant_decls,
    Clause => clauses,
    Arm => arms,
    LamParam => lam_params,
    RowEntry => row_entries,
    Item => items,
    ItemSpan => item_spans,
    SliceSlot => slice_slots,
    UseField => use_fields,
}

impl Ast {
    pub fn new() -> Ast {
        Ast::default()
    }

    /// Read a run's elements.
    pub fn slice<T: Sliced>(&self, s: Slice<T>) -> &[T] {
        T::store(self).lookup_slice(s)
    }

    /// Store a run contiguously and return its handle.
    pub fn make_slice<T: Sliced>(&mut self, xs: impl IntoIterator<Item = T>) -> Slice<T> {
        T::store_mut(self).create_slice(xs)
    }

    /// Resolve an interned name to text.
    pub fn text(&self, id: StrId) -> &'static str {
        id.as_str()
    }
    /// Resolve an interned byte string (literals are byte vectors).
    pub fn bytes(&self, id: StrId) -> &'static [u8] {
        id.bytes()
    }
    pub fn expr(&self, id: Aol<Expr>) -> &Expr {
        self.exprs.lookup(id)
    }
    /// The source span recorded for an `Expr`, if the parser stamped one.
    pub fn expr_span(&self, id: Aol<Expr>) -> Option<Span> {
        self.expr_spans.get(id).copied()
    }
    /// Make the `Expr` node `id` read as `e`, keeping its handle and span.
    pub fn replace_expr(&mut self, id: Aol<Expr>, e: Expr) {
        *self.exprs.lookup_mut(id) = e;
    }

    // Reading an expression in type position.

    /// The type variable `e` names in type position: a lowercase name.
    pub fn type_var(&self, e: Aol<Expr>) -> Option<StrId> {
        match self.expr(e) {
            Expr::Var { module: None, name } if name.as_str().starts_with(|c: char| c.is_ascii_lowercase()) => Some(*name),
            _ => None,
        }
    }

    /// The type `e` names in type position: any other name but `_` and
    /// `@Tensor`, or a qualified one, `M.T`.
    pub fn type_con(&self, e: Aol<Expr>) -> Option<(Option<StrId>, StrId)> {
        match self.expr(e) {
            Expr::Var { module: None, name } if matches!(name.as_str(), "_" | "@Tensor") => None,
            Expr::Var { module: None, name } if name.as_str().starts_with(|c: char| c.is_ascii_lowercase()) => None,
            Expr::Var { module, name } => Some((*module, *name)),
            Expr::Variant { module: None, ty: Some(m), tag, fields } if self.slice(*fields).is_empty() => Some((Some(*m), *tag)),
            _ => None,
        }
    }

    /// Whether `e` is the bare name `name`.
    pub fn is_name(&self, e: Aol<Expr>, name: &str) -> bool {
        matches!(self.expr(e), Expr::Var { module: None, name: n } if n.as_str() == name)
    }

    /// The size and element of a tensor type `@Tensor size elem`.
    pub fn tensor_parts(&self, e: Aol<Expr>) -> Option<(Aol<Expr>, Aol<Expr>)> {
        let Expr::App(f, elem) = *self.expr(e) else { return None };
        let Expr::App(head, size) = *self.expr(f) else { return None };
        self.is_name(head, "@Tensor").then_some((size, elem))
    }

    /// The operands of a size sum `a + b` or product `a * b`.
    pub fn size_operands(&self, e: Aol<Expr>) -> Option<(Aol<Expr>, Aol<Expr>)> {
        match self.expr(e) {
            Expr::BinOp { op, lhs, rhs } if matches!(op.as_str(), "+" | "*") => Some((*lhs, *rhs)),
            _ => None,
        }
    }

    /// The head of the application spine `e` and its arguments, in order.
    pub fn spine(&self, e: Aol<Expr>) -> (Aol<Expr>, Vec<Aol<Expr>>) {
        let mut args = Vec::new();
        let mut head = e;
        while let Expr::App(f, a) = *self.expr(head) {
            args.push(a);
            head = f;
        }
        args.reverse();
        (head, args)
    }

    /// Whether `e` applies a lambda, a redex rather than a type form.
    pub fn lambda_headed(&self, e: Aol<Expr>) -> bool {
        matches!(self.expr(e), Expr::App(..)) && matches!(self.expr(self.spine(e).0), Expr::Lambda { .. })
    }

    /// The type the arrows of `sig` end in.
    pub fn codomain(&self, sig: Aol<Expr>) -> Aol<Expr> {
        let mut cod = sig;
        while let Expr::Arrow { to, .. } = self.expr(cod) {
            cod = *to;
        }
        cod
    }
    /// The source span recorded for a `Pattern`, if the parser stamped one.
    pub fn pat_span(&self, id: Aol<Pattern>) -> Option<Span> {
        self.pat_spans.get(id).copied()
    }
    pub fn pat(&self, id: Aol<Pattern>) -> &Pattern {
        self.pats.lookup(id)
    }

    /// A declared type rendered back to source that parses as the same type, or
    /// None while it still holds a `!` splice or a term no type form spells.
    /// Reflection reports field and payload types this way, for a generator to
    /// copy them into a declaration.
    pub fn ty_source(&self, ty: Aol<Expr>) -> Option<String> {
        self.ty_src(ty, 0)
    }

    /// `prec` is what the context binds: 0 takes any type, 1 a sum (an
    /// arrow's domain), 2 a product, 3 an application, 4 an atom (an
    /// application's argument).
    fn ty_src(&self, ty: Aol<Expr>, prec: u8) -> Option<String> {
        let wrap = |s: String, at: u8| if prec > at { format!("({s})") } else { s };
        Some(match self.expr(ty) {
            Expr::Var { module: Some(m), name } => format!("{m}.{name}"),
            Expr::Var { module: None, name } if name.as_str() != "_" => name.to_string(),
            Expr::Variant { module: None, ty: Some(m), tag, fields } if self.slice(*fields).is_empty() => format!("{m}.{tag}"),
            Expr::Int(n) if *n >= 0 => n.to_string(),
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "+" => {
                wrap(format!("{} + {}", self.ty_src(*lhs, 1)?, self.ty_src(*rhs, 2)?), 1)
            }
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "*" => {
                wrap(format!("{} * {}", self.ty_src(*lhs, 2)?, self.ty_src(*rhs, 3)?), 2)
            }
            Expr::App(head, arg) => wrap(format!("{} {}", self.ty_src(*head, 3)?, self.ty_src(*arg, 4)?), 3),
            Expr::Arrow { binder, from, effect, to } => {
                let row = match effect {
                    Some(row) => format!("{} ", self.row_src(row)?),
                    None => String::new(),
                };
                let from = match binder {
                    Some(x) => format!("({x}: {})", self.ty_src(*from, 0)?),
                    None => self.ty_src(*from, 1)?,
                };
                wrap(format!("{from} -> {row}{}", self.ty_src(*to, 0)?), 0)
            }
            Expr::Unit => "{}".to_string(),
            Expr::Tuple(items) => {
                let items: Option<Vec<String>> = self.slice(*items).iter().map(|t| self.ty_src(*t, 0)).collect();
                format!("{{{}}}", items?.join(", "))
            }
            Expr::RecordType { fields, tail } => {
                let fields: Option<Vec<String>> = self
                    .slice(*fields)
                    .iter()
                    .map(|f| Some(format!("{}: {}", f.name, self.ty_src(f.ty, 0)?)))
                    .collect();
                let tail = tail.map_or(String::new(), |t| format!(" | {t}"));
                format!("{{{}{tail}}}", fields?.join(", "))
            }
            _ => return None,
        })
    }

    /// The `if` on a signature's levels rendered back to source: comparisons
    /// of levels joined by `&&`. `prec` is what the context binds: 0 a
    /// conjunction, 1 a comparison, 2 a sum, 3 an atom.
    pub fn level_constraint_source(&self, e: Aol<Expr>, prec: u8) -> Option<String> {
        let wrap = |s: String, at: u8| if prec > at { format!("({s})") } else { s };
        Some(match self.expr(e) {
            Expr::If { cond, then, alt } if matches!(self.expr(*alt), Expr::Bool(false)) => wrap(
                format!(
                    "{} && {}",
                    self.level_constraint_source(*cond, 1)?,
                    self.level_constraint_source(*then, 0)?
                ),
                0,
            ),
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "+" => wrap(
                format!("{} + {}", self.level_constraint_source(*lhs, 2)?, self.level_constraint_source(*rhs, 3)?),
                2,
            ),
            Expr::BinOp { op, lhs, rhs } => wrap(
                format!("{} {op} {}", self.level_constraint_source(*lhs, 2)?, self.level_constraint_source(*rhs, 2)?),
                1,
            ),
            Expr::App(f, b) => wrap(
                format!("{} {}", self.level_constraint_source(*f, 2)?, self.level_constraint_source(*b, 3)?),
                2,
            ),
            Expr::Int(n) => n.to_string(),
            Expr::Var { module: None, name } => name.to_string(),
            _ => return None,
        })
    }

    fn row_src(&self, row: &EffectRow) -> Option<String> {
        let mut entries = Vec::new();
        for e in self.slice(row.entries) {
            if e.meta.is_some() {
                return None;
            }
            let mut parts = vec![e.name.to_string()];
            for arg in self.slice(e.args) {
                parts.push(self.ty_src(*arg, 4)?);
            }
            entries.push(parts.join(" "));
        }
        Some(match (entries.is_empty(), row.tail) {
            (true, None) => "<>".to_string(),
            (true, Some(t)) => format!("<{t}>"),
            (false, None) => format!("<{}>", entries.join(", ")),
            (false, Some(t)) => format!("<{} | {t}>", entries.join(", ")),
        })
    }
}

/// A whole compilation unit: `$ @mod NAME` followed by top-level items.
#[derive(Clone, Debug)]
pub struct Program {
    pub module: StrId,
    /// The `$ @mod NAME` header.
    pub header: Span,
    pub items: Slice<Item>,
    /// Where each item sits in the source, parallel to `items`.
    pub spans: Slice<ItemSpan>,
    /// Names of items that failed to parse and were skipped. The checker gives
    /// their uses the error type instead of reporting them unbound.
    pub broken: Slice<StrId>,
}

/// An item's whole extent (from its `$` to its last token) and the span of the
/// name it defines, when it defines one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ItemSpan {
    pub full: Span,
    pub name: Option<Span>,
}

// -- top-level items ---------------------------------------------------------

/// A top-level `$ ...` declaration.
#[derive(Clone, Debug)]
pub enum Item {
    /// `$ name [: ty] = body`. The `&` fields of `sig` are filed under it
    /// in [`Ast::level_params`] and [`Ast::ctx_params`].
    Def {
        name: StrId,
        sig: Option<Aol<Expr>>,
        body: Aol<Expr>,
    },
    /// `$ Name : sig = @struct [@extern "abi"] field, ...`. `sig` states the
    /// parameters, `(a: @Type) -> (n: @Nat) -> @Type`, and `params` are their
    /// names, in order. `splices` are the `!X` entries whose
    /// generated fields the expand loop splices in before the final compile. `abi` is set when
    /// the struct is a C-layout foreign type (`@struct @extern "C"`): its runtime
    /// representation is a flat, unboxed C struct, so it can cross the `@extern`
    /// boundary by value. The string names the ABI, matching the function form.
    Struct {
        name: StrId,
        sig: Aol<Expr>,
        params: Slice<StrId>,
        splices: Slice<EntrySplice>,
        fields: Slice<FieldDecl>,
        abi: Option<StrId>,
        /// A C `union` (`@union @extern "abi"`): the members share offset 0 and the
        /// size is the largest. Parsed with the struct-field syntax and otherwise
        /// handled as a C-repr struct, so it reuses construction and access.
        c_union: bool,
    },
    /// `$ Name : sig = @union Tag: payload, ...`. `params` name the leading
    /// binders of `sig` that every constructor's stated result passes through
    /// as themselves; the binders after them are indices, which a constructor
    /// states after its payload, `Cons: &{n: @Nat} -> {a, Vec a n} -> Vec a (n + 1)`.
    /// `splices` are `!X` entries generating variants, as for structs.
    Union {
        name: StrId,
        sig: Aol<Expr>,
        params: Slice<StrId>,
        splices: Slice<EntrySplice>,
        variants: Slice<VariantDecl>,
    },
    /// A type-level function, a global whose signature ends in `@Type` (#535):
    /// `$ MapInt : @Type -> @Type = \v => Map @Int v`. The checker reads it as
    /// a transparent alias: `params` are the lambda's parameters, one per arrow
    /// of `sig`, and `ty` is the body read as a type. `body` is the definition
    /// as written, which the kernel reads as any other.
    Alias {
        name: StrId,
        params: Slice<StrId>,
        ty: Aol<Expr>,
        sig: Aol<Expr>,
        body: Aol<Expr>,
    },
    /// `$ Name : sig = op : ty, ...` (or `= {}`), `sig` ending in `@Effect`
    /// and stating the parameters as for a struct. An operation's type may
    /// mention only the effect's parameters: a handler fixes them for every
    /// operation it serves.
    Effect {
        name: StrId,
        sig: Aol<Expr>,
        params: Slice<StrId>,
        ops: Slice<FieldDecl>,
    },
    /// `$ @import module`, or `$ @import ALIAS = module`: a qualified-only import whose
    /// names are reachable only as `ALIAS.name`. `span` covers the module path.
    Import {
        module: Slice<StrId>,
        alias: Option<StrId>,
        span: Span,
    },
    /// `$ @private`: marks every following declaration in the file as
    /// module-private (not exported). Symbols are public by default; there is no
    /// `@public` counterpart, so a module's public interface sits above the marker.
    Private,
    /// `$ !expr`: run the `@Code`-valued expression at compile time and insert
    /// the code it returns in place of the directive (see the driver). Also an
    /// expression/type intrinsic; this is the item form. The `Span` is the whole
    /// directive, which the driver replaces.
    Run(Aol<Expr>, Span),
}

/// A `name : Type` field (struct fields and effect operations share this shape).
#[derive(Clone, Copy, Debug)]
pub struct FieldDecl {
    pub name: StrId,
    pub ty: Aol<Expr>,
}

/// One `!X` entry of a struct or union declaration: `X` builds the `@Code` of
/// a list of fields or variants, which the driver checks and splices in place
/// of the entry. `span` covers the whole entry.
#[derive(Clone, Copy, Debug)]
pub struct EntrySplice {
    pub expr: Aol<Expr>,
    pub span: Span,
}

/// One `Tag : payload` arm of a union declaration. `result` is the stated
/// result of an indexed family's constructor, `Tag: {fields} -> D a i`, and
/// `ctx` the `&` fields binding the constructor's own variables,
/// `Cons: &{n: @Nat} -> {a, Vec a n} -> Vec a (n + 1)`.
#[derive(Clone, Debug)]
pub struct VariantDecl {
    pub tag: StrId,
    /// Where the tag is written.
    pub tag_span: Span,
    pub ctx: Slice<UseField>,
    /// Where what follows `Tag:` starts, the place a new `&` goes.
    pub ctx_at: Option<usize>,
    pub payload: Payload,
    pub result: Option<Aol<Expr>>,
}

/// A union variant's payload.
#[derive(Clone, Debug)]
pub enum Payload {
    /// `Tag` with no payload.
    None,
    /// `Tag : { a, b }` / `Tag : { x: A, y: B }` positional or named fields.
    Fields(Slice<PayloadField>),
    /// `Tag : Type` a single bare (non-brace) type.
    Bare(Aol<Expr>),
}

/// A payload field: positional (`type`) or named (`name : type`).
#[derive(Clone, Copy, Debug)]
pub struct PayloadField {
    pub name: Option<StrId>,
    pub ty: Aol<Expr>,
}

// -- types -------------------------------------------------------------------
//
// Types are expressions (#406): a type is an [`Expr`] read in type position.
// A lowercase name is a type variable, any other name a type, `M.T` a
// qualified one, `@Tensor n T` a sized tensor, a numeral or `+`/`*` a size,
// and [`Expr::Arrow`] and [`Expr::RecordType`] the function and record types.

/// An effect row `< A, B | `e >` on a function arrow.
#[derive(Clone, Debug)]
pub struct EffectRow {
    pub entries: Slice<RowEntry>,
    pub tail: Option<StrId>,
    pub tail_span: Option<Span>,
}

/// One comma-separated entry of an effect row: an effect label with its type
/// arguments (`<Chan @Int e>`). `args` are type atoms, empty for a bare label. `meta`
/// holds `X` for a compile-time splice `<!X>`, whose code supplies the
/// entries; its `name` is `!` and it has no `args`.
#[derive(Clone, Copy, Debug)]
pub struct RowEntry {
    pub name: StrId,
    pub args: Slice<Aol<Expr>>,
    pub span: Span,
    pub meta: Option<Aol<Expr>>,
}

// -- patterns ----------------------------------------------------------------

#[derive(Clone, Debug)]
pub enum Pattern {
    /// `_`
    Wild,
    /// A lowercase name that binds the scrutinee.
    Var(StrId),
    Int(i64),
    Real(f64),
    Str(StrId),
    /// An inclusive numeric range `lo ... hi`: matches when `lo <= x <= hi`. Both
    /// bounds are numeric literal patterns (`Int`/`Real`). An open range `lo ...`
    /// omits the upper bound and matches when `lo <= x`. Refutable; binds nothing.
    Range {
        lo: Aol<Pattern>,
        hi: Option<Aol<Pattern>>,
    },
    /// A `++` chain: fixed pieces before and after one variable-length part,
    /// `pre ++ mid ++ suf`. Each piece is a `Str` or a closed `List`; `h :: t` is
    /// `[h] ++ t`. `mid` is absent only when the pieces mix kinds and leave no
    /// hole (`"a" ++ [98]`), in which case `suf` is empty and the remainder after
    /// `pre` must be empty. Adjacent pieces of one kind are merged by the parser.
    Concat {
        pre: Slice<Aol<Pattern>>,
        mid: Option<Aol<Pattern>>,
        suf: Slice<Aol<Pattern>>,
    },
    /// `[a, b]` / `[]`: exactly these elements.
    List(Slice<Aol<Pattern>>),
    /// `{ a, b }`
    Tuple(Slice<Aol<Pattern>>),
    /// `Type.{ field-patterns }`
    Struct {
        ty: StrId,
        fields: Slice<FieldPat>,
    },
    /// An anonymous record pattern `{ .x = p, .y = q [, ..rest] }`: match a record
    /// (open-row value or struct) by field name. `rest` binds the remaining fields
    /// (`..name`) or discards them (`.._`); absent, the unlisted fields are ignored.
    Record {
        fields: Slice<FieldPat>,
        rest: Option<Aol<Pattern>>,
    },
    /// `.Tag`, `Type.Tag`, `Module.Type.Tag`, each with an optional payload.
    Variant {
        module: Option<StrId>,
        ty: Option<StrId>,
        tag: StrId,
        fields: Slice<FieldPat>,
    },
    /// `!X`: a pattern a generator produces. `X` builds the `@Code`, and the
    /// driver splices its source here before the final compile.
    MetaE(Aol<Expr>),
}

/// A field pattern inside a struct pattern or variant payload.
#[derive(Clone, Copy, Debug)]
pub enum FieldPat {
    /// `.field = pat`
    Named { name: StrId, pat: Aol<Pattern> },
    /// `.field` shorthand, binding the field to its own name.
    Shorthand(StrId),
    /// A positional pattern.
    Positional(Aol<Pattern>),
}

// -- expressions -------------------------------------------------------------

/// One axis position in a multi-axis tensor slice `t.[s0, s1, ...]`.
#[derive(Clone, Debug)]
pub enum SliceSlot {
    /// `i`: index (reduce) this axis.
    Index(Aol<Expr>),
    /// `lo ... hi`: keep this axis, narrowed to the inclusive range `[lo, hi]`.
    Range(Aol<Expr>, Aol<Expr>),
    /// `..`: keep this axis whole.
    Full,
}

#[derive(Clone, Debug)]
pub enum Expr {
    Int(i64),
    Real(f64),
    Str(StrId),
    Bool(bool),
    /// The unit value `{}`.
    Unit,
    /// A variable, optionally module-qualified (`Module.name`).
    Var {
        module: Option<StrId>,
        name: StrId,
    },
    /// Application by juxtaposition `f x`.
    App(Aol<Expr>, Aol<Expr>),
    /// A binary operator, keyed by lexeme (`+`, `==`, `::`, `;`, `|>`, ...).
    BinOp {
        op: StrId,
        lhs: Aol<Expr>,
        rhs: Aol<Expr>,
    },
    /// A prefix operator; `op` is the canonical name (`neg`, `not`).
    UnOp {
        op: StrId,
        operand: Aol<Expr>,
    },
    /// An interpolated string `"a ?(x) b"`, as two readings the checker chooses
    /// between by the expected type. `default` is the `@Str` concatenation
    /// `"a " ++ to_string x ++ " b"`. `target` binds the holes in order, then
    /// builds through the blessed interpolation interfaces:
    /// `let #h0 = x in @IInterp (\#b => @IInterpText (@IInterpHole (@IInterpText
    /// #b "a ") #h0) " b")`. Both share the hole expressions. `quoted` is the
    /// reading as a CORE `Template`, whose holes are not evaluated but quoted:
    /// `.{ .pieces = ["a ", " b"], .holes = [@code "x"] }`. Only the chosen one is
    /// checked and lowered.
    Interp {
        default: Aol<Expr>,
        target: Aol<Expr>,
        quoted: Aol<Expr>,
    },
    /// The build-time splice `!e`: `e` runs at compile time and its result
    /// replaces the site, spliced in when it is `@Code` and inserted as a literal
    /// when it is first-order data.
    Splice(Aol<Expr>),
    /// `{ a, b, ... }` (n >= 1).
    Tuple(Slice<Aol<Expr>>),
    /// `[ a, b, ... ]` / `[]`.
    List(Slice<Aol<Expr>>),
    /// The inclusive range builder `[lo ... hi]`. A TYPE-DIRECTED literal: it
    /// materializes into a sized tensor `@Tensor n T` (when a tensor is expected and the
    /// bounds are literals, so the length is a compile-time constant), otherwise a
    /// `List Int` (the default). Both bounds are `Int`. An open range `[lo ...]`
    /// omits the upper bound and builds an unbounded `Stream Int`.
    Range {
        lo: Aol<Expr>,
        hi: Option<Aol<Expr>>,
    },
    /// Multi-axis tensor slice `recv.[s0, s1, ...]` where at least one slot is a
    /// range or a full `..` (an all-index access desugars to `index` instead). An
    /// `Index` slot reduces its axis; a `Range`/`Full` slot keeps it (a view).
    Slice {
        recv: Aol<Expr>,
        slots: Slice<SliceSlot>,
    },
    /// `@Array.{ n }` (size form) or `@Array.{ .field = n }`.
    Array {
        size: Aol<Expr>,
    },
    /// Field access / tuple index `record.field` (numeric fields for `.0`).
    Field {
        record: Aol<Expr>,
        name: StrId,
    },
    /// `Type.{ ... }` / bare `.{ ... }` (type inferred), with an optional trailing
    /// `| base` update: `spread` is `base`, its unlisted fields filling the result.
    StructLit {
        ty: Option<StrId>,
        fields: Slice<FieldInit>,
        spread: Option<Aol<Expr>>,
    },
    /// An anonymous, structural record value: `{ .foo = 1, .bar = 2 }` (plain),
    /// `{ .foo = v | base }` (update: the rest come from `base`), or
    /// `{ .foo = 1, ..base }` (extend: this record's fields on top of `base`'s).
    /// Its type is a [`crate::typing::types::TypeNode::Record`] row, not a nominal struct.
    Record {
        fields: Slice<FieldInit>,
        extend: Option<Aol<Expr>>,
        update: Option<Aol<Expr>>,
    },
    /// `Type.Tag.{ ... }` / `.Tag` variant construction.
    Variant {
        module: Option<StrId>,
        ty: Option<StrId>,
        tag: StrId,
        fields: Slice<FieldInit>,
    },
    /// `let p = e in body`.
    Let {
        binding: Binding,
        body: Aol<Expr>,
    },
    /// `if cond then a else b`.
    If {
        cond: Aol<Expr>,
        then: Aol<Expr>,
        alt: Aol<Expr>,
    },
    /// A match on `scrut`: the body of a multi-arm lambda `\ | p => e ...`, or of
    /// `@absurd` (no arms). There is no default arm; a catch-all is written as an
    /// ordinary `| _ => d` or `| x => d` arm.
    ///
    /// `arity` is how many arguments of a multi-arm lambda the arms match. It is
    /// 1 unless the arms list several comma-separated patterns, `| p, q => e`:
    /// then `scrut` is the tuple of the lambda's parameters and each pattern
    /// list is a tuple pattern over it. See Note [Multi-argument arms].
    Match {
        scrut: Aol<Expr>,
        arms: Slice<Arm>,
        arity: u32,
    },
    /// `\p1 p2 => body`.
    Lambda {
        params: Slice<LamParam>,
        body: Aol<Expr>,
    },
    /// `do body [is k clauses ...]`.
    Handle {
        body: Aol<Expr>,
        handler: Option<Box<Handler>>,
    },
    /// `@extern "abi" "symbol" "lib"`, or `@extern "load"` (no symbol or
    /// library: both are empty).
    Extern {
        abi: StrId,
        symbol: StrId,
        lib: StrId,
    },
    /// `@extern "ares"`: the definition it is the body of IS the runtime builtin
    /// of the same name. Only CORE declares these, so a builtin has a signature and
    /// a doc comment in source; every reference lowers to the bare builtin.
    Builtin,
    /// `(e : T)`: an ascription. Checks `e` against `T` and has type `T`. Purely a
    /// checking hint; lowering emits `e` unchanged.
    Ascribe {
        expr: Aol<Expr>,
        ty: Aol<Expr>,
    },
    /// `&{.f = e, ...}` in argument position: values for the named `&`
    /// fields of the callee, its levels, types, sizes and instances; the ones
    /// it omits are solved as usual.
    CtxArg(Slice<FieldInit>),
    /// A function type `A -> B`, optionally carrying an effect row. `binder`
    /// names the parameter of `(x: A) -> B`, whose `from` is `A`. As a value
    /// its type is a universe, and it erases to `{}`.
    Arrow {
        binder: Option<StrId>,
        from: Aol<Expr>,
        effect: Option<EffectRow>,
        to: Aol<Expr>,
    },
    /// A record type `{x: A, y: B}` (closed) or `{x: A | r}` (open, `tail` is
    /// the row variable). As a value its type is a universe, and it erases to
    /// `{}`.
    RecordType {
        fields: Slice<RecordTypeField>,
        tail: Option<StrId>,
    },
}

/// A field `name: ty` of a record type written as an expression.
#[derive(Clone, Copy, Debug)]
pub struct RecordTypeField {
    pub name: StrId,
    pub ty: Aol<Expr>,
}

/// A field initializer in a struct literal or variant payload.
#[derive(Clone, Copy, Debug)]
pub enum FieldInit {
    /// `.field = value`
    Named { name: StrId, value: Aol<Expr> },
    /// A positional value.
    Positional(Aol<Expr>),
}

/// One field of a `&{name: Type, ...}` parameter. `before` counts the
/// explicit parameters the signature declares ahead of it, which is where an
/// explicit `&{.name = e}` argument goes.
#[derive(Clone, Copy, Debug)]
pub struct UseField {
    pub name: StrId,
    pub ty: Aol<Expr>,
    pub before: u32,
    pub span: Span,
}

/// The type of a `&{n: @Nat}` field as a value in its definition's
/// body: `@Size n` holds the natural number `n` stands for.
pub const SIZE_OF: &str = "@Size";

/// The binding of a `let`: `p: T = value`.
#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub pat: Aol<Pattern>,
    pub sig: Option<Aol<Expr>>,
    pub value: Aol<Expr>,
}

/// One parameter of a lambda: its pattern and an optional `: T` annotation
/// (`\(x: Int) => x`, `\(x: Int) y => x`).
#[derive(Clone, Copy, Debug)]
pub struct LamParam {
    pub pat: Aol<Pattern>,
    pub sig: Option<Aol<Expr>>,
}

/// One arm of a match, or a value arm of a handler. Or-patterns (`| p1 | p2 => e`)
/// share a body and guard.
#[derive(Clone, Debug)]
pub struct Arm {
    pub patterns: Slice<Aol<Pattern>>,
    pub guard: Option<Aol<Expr>>,
    pub body: Aol<Expr>,
}

/// A `is k ...` handler attached to a `do` block.
#[derive(Clone, Debug)]
pub struct Handler {
    pub continuation: StrId,
    pub clauses: Slice<Clause>,
    /// The return clause, run when the body finishes normally: a binder for the
    /// body's value and the result expression. The parser builds it from the
    /// handler's value arms (`| p => e`); `None` means the identity.
    pub value: Option<(StrId, Aol<Expr>)>,
}

/// One `| Effect.op arg => body` handler clause.
#[derive(Clone, Copy, Debug)]
pub struct Clause {
    pub effect: Option<StrId>,
    pub op: StrId,
    pub arg: StrId,
    pub body: Aol<Expr>,
}
