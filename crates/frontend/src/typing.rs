//! The type checker: Hindley-Milner inference over the handle-based AST.
//!
//! A [`Checker`] checks one module. [`Checker::check_program`] registers the
//! module's type and effect declarations, imports what other modules export,
//! then groups the global definitions into strongly connected components of
//! the reference graph (Tarjan, see [`utilities::tarjan`]) and checks them in
//! dependency order. Members of one component share monomorphic types while
//! their bodies are inferred, so self and mutual recursion resolve; the
//! component is generalized before the components that depend on it.
//!
//! Inference is Algorithm W, bidirectional (`algorithm_w`), over the
//! [`Unifier`] ([`unify`]). A name has one definition; polymorphism over types
//! goes through interfaces, whose instance arguments are resolved by type
//! (`instances`). Matches are checked for exhaustiveness ([`usefulness`]).
//! What desugaring needs from all this is in [`resolved`]. The other private
//! modules each hold one concern of the [`Checker`]: `declarations`,
//! `signatures` (written types), `patterns`, `imports` and `externs`.
//!
//! The AST is read through a borrowed [`Ast`]: `Checker::node` and
//! `pnode` resolve handles to `'a`-lived data, independent of the `&mut self`
//! borrow, so a node can be read and its children inferred in the same method.
//! Names stay [`StrId`]s throughout: the checker's tables are keyed by them, and
//! a name becomes text only when a diagnostic or a printed type renders it.
//!
//! Input: one parsed module, plus the checkers of its imports. Output: each
//! global's generalized type, diagnostics, and the side tables in
//! [`resolved`].
//!
//! Entry point: [`Checker::check_program`].

mod algorithm_w;
pub(crate) mod declarations;
mod externs;
mod imports;
mod ctx_fields;
mod ctx_sizes;
mod instances;
mod patterns;
mod positivity;
mod propositions;
mod proving;
pub mod resolved;
mod signatures;
pub mod types;
pub mod unify;
pub mod usefulness;
#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};
use std::fmt::Display;
use std::rc::Rc;

use crate::parser::data::{
    Ast, Binding, EffectRow, EntrySplice, Expr, FieldInit, FieldPat, Item, LamParam, Pattern, Payload, Program,
    RowEntry, SliceSlot, UseField, SIZE_OF,
};
use utilities::{Aol, Slice, StrId};
use utilities::{diag, Applicability, Code, Diagnostic, Edit, ExternArg, Result, Span};

use crate::typing::types::{self as ty, Type, TypeNode, Types, VarId};
use crate::typing::unify::Unifier;

use algorithm_w::*;
use declarations::*;
use imports::*;
use signatures::{FreeNames, Unbound};
use ctx_sizes::{SizePending, SizeUse};
pub use resolved::{
    collect_resolved, CtxVal, Declarations, ExternSpec, HookImpl, LazySlots, ReflectInfo, Resolved, Shape, StructShape,
    UnionShape,
};
pub use types::BASE_TYPES;
use types::*;

/// What a declared type's parameter ranges over, as its signature states:
/// `(a: @Type)`, `(n: @Nat)` (a size) or `(e: @Row)` (an effect or record
/// row).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ParamKind {
    Type,
    Nat,
    Row,
    /// An effect of a row, `l: @Effect` (#585). Only a signature's `&`
    /// binds one: a declaration takes none.
    Effect,
}

impl ParamKind {
    /// The kind as a signature writes it.
    fn written(self) -> &'static str {
        match self {
            ParamKind::Type => "@Type",
            ParamKind::Nat => "@Nat",
            ParamKind::Row => "@Row",
            ParamKind::Effect => "@Effect",
        }
    }
}

/// A declared struct type. `params` are its parameters, in order, and
/// `kinds` what each ranges over; `fields` keeps declaration order (which is
/// also the positional-constructor order).
/// `crepr` is set for a C-layout foreign struct (`@struct @extern "abi"`): its
/// runtime value is a flat, unboxed C struct rather than a boxed record, and it
/// may cross the `@extern` boundary by value.
#[derive(Clone)]
struct StructInfo {
    params: Vec<StrId>,
    kinds: Vec<ParamKind>,
    fields: Vec<(StrId, Aol<Expr>)>,
    crepr: bool,
    /// A C `union` (`@union @extern`): members share offset 0. Handled as a C-repr
    /// struct otherwise; only its layout and single-member construction differ.
    c_union: bool,
    /// Declared at `@Class`: an interface, whose values instance search finds.
    class: bool,
    /// The `@Nat` fields a later field's type mentions, `len` in
    /// `@struct len: @Nat, items: Vec a len`. See Note [Dependent fields].
    own: Vec<StrId>,
}

/// A declared union type: its parameters and then its indices, `kinds` what
/// each ranges over, and one [`VariantSig`] per variant. The first `uniform`
/// of `params` are the parameters; an unnamed index is called `i1`, `i2`, ...
/// by its position.
#[derive(Clone)]
struct UnionInfo {
    params: Vec<StrId>,
    kinds: Vec<ParamKind>,
    uniform: usize,
    variants: Vec<VariantSig>,
}

/// A union variant: its tag, its (normalized) payload fields, each an optional
/// name and its declared type, and the result it states, `-> Vec a (n + 1)`,
/// if any. Every constructor of an indexed union states one.
#[derive(Clone)]
struct VariantSig {
    tag: StrId,
    payload: Vec<(Option<StrId>, Aol<Expr>)>,
    result: Option<Aol<Expr>>,
    /// The variables of a stated result that are not parameters, `n` in
    /// `Cons: &{n: @Nat} -> {a, Vec a n} -> Vec a (n + 1)`, each with what it ranges over.
    own: Vec<(StrId, ParamKind)>,
}

/// A variable of a constructor matched by a pattern, `n` of `Cons` in
/// `Vec.Cons.{ h, t }`. Outside its arm nothing tells what it is, so once the
/// definition is checked it must still be a variable, apart from the
/// signature's and from every other one, unless the arm's equations solved
/// it. See Note [Index refinement].
#[derive(Clone, Copy)]
struct OpaqueVar {
    name: StrId,
    tag: StrId,
    span: Span,
    ty: Type,
    /// Where the variable comes from.
    from: OpaqueFrom,
}

/// What an [`OpaqueVar`] stands for.
#[derive(Clone, Copy, PartialEq)]
enum OpaqueFrom {
    /// A constructor's own variable.
    Constructor,
    /// The size of a struct's dependent field, `len` of a `Sized`, which a
    /// pattern binds. See Note [Dependent fields].
    Pattern,
    /// The same size, under a projection of a later field.
    Projection,
}

/// What the match arms around a `???` knew there: what each variable their
/// equations solved stood for, and the constructor variables they left open,
/// with the names the constructors give them. See Note [Index refinement].
struct HoleArms {
    links: HashMap<VarId, Type>,
    own: Vec<(VarId, StrId)>,
}

/// A variant's payload instantiated to concrete types: one `(optional-name,
/// type)` pair per field, in declaration order.
type VariantPayload = Vec<(Option<StrId>, Type)>;

/// The effects one handler handles, in the order its clauses first name
/// them, each with the instance of its parameters the handler fixes (a
/// [`TypeNode::Tuple`] of them, or [`TypeNode::RowEmpty`] for none), the
/// effect each clause handles, and the type each clause sees its operation
/// at, by clause: the operation's own types are rigid there, one per clause
/// (see `Unifier::instantiate_for_handler`).
#[derive(Clone, Debug)]
pub struct Handled {
    pub effects: Vec<(StrId, Type)>,
    pub clauses: Vec<StrId>,
    pub ops: Vec<Option<Type>>,
}

pub struct Checker<'a> {
    ast: &'a Ast,
    unifier: Unifier,
    scopes: Vec<HashMap<StrId, Type>>,
    /// Where each local of `scopes` was bound, parallel to it, for the binders
    /// whose name has a span.
    local_sites: Vec<HashMap<StrId, Span>>,
    /// Each reference to a local, with the span of the binder it names.
    local_refs: HashMap<Aol<Expr>, Span>,
    structs: HashMap<StrId, StructInfo>,
    unions: HashMap<StrId, UnionInfo>,
    /// Which slots of a declared type hold their value lazily, keyed by
    /// `(type, Some(variant tag))` for a union and `(type, None)` for a struct,
    /// one flag per slot in declaration order. See [`Self::compute_lazy_slots`].
    lazy_slots: LazySlots,
    /// Computed C memory layout for each `@struct @extern "abi"` (C-repr) struct,
    /// keyed by type name. Used to marshal a struct value across the `@extern`
    /// boundary by value.
    crepr_layouts: HashMap<StrId, utilities::CLayout>,
    /// Type aliases: `name -> (declared params, body)`. An applied alias is
    /// expanded by substituting its arguments for the parameters in the body.
    aliases: HashMap<StrId, (Vec<StrId>, Aol<Expr>)>,
    /// For each alias, the level of each parameter its signature puts in a
    /// numbered universe, `1` of `(t: @Type 1)`: an argument must fit it.
    alias_param_levels: HashMap<StrId, Vec<Option<u32>>>,
    /// Type arguments in the wrong universe, met while expanding an alias:
    /// reported by the declaration being checked, or at the end of the module.
    universe_errors: Vec<Diagnostic>,
    /// The level variables that stand for a signature's `&{u: @l}`
    /// names. See Note [Level parameters].
    level_names: HashSet<Type>,
    /// Globals of type `@Nat`, by name, with their bodies: a lowercase name in
    /// a size means one of these before a size variable, and unfolds to its
    /// value (#535).
    nat_consts: HashMap<StrId, Aol<Expr>>,
    /// The `@Nat` constants whose bodies are being unfolded, innermost last.
    unfolding: Vec<StrId>,
    /// The names a type-level `let` or an applied lambda binds while its body
    /// is elaborated: `let u = {t, t} in u -> u` reads `u` as `{t, t}`. Each
    /// binding links to the one in scope before it, and `type_scope` is the
    /// innermost in scope now. See [`signatures::TypeBinding`].
    type_env: Vec<signatures::TypeBinding>,
    type_scope: signatures::TypeScope,
    /// Each declared effect's operations, `effect -> op -> its `Arg -> Res`
    /// scheme. Used to type a handler clause head, which cannot be resolved by
    /// inference alone.
    effect_ops: HashMap<StrId, HashMap<StrId, Type>>,
    /// The same for effects imported from other modules, consulted after
    /// `effect_ops` so a handler of an imported effect types its clauses too.
    imported_effect_ops: HashMap<StrId, HashMap<StrId, Type>>,
    /// How many type parameters each visible effect declares.
    effect_arity: HashMap<StrId, usize>,
    /// What each effect's parameters range over, by effect.
    effect_kinds: HashMap<StrId, Vec<ParamKind>>,
    /// While an effect's operations are elaborated: that effect and its
    /// parameters, which a bare mention of it in an operation type stands for.
    effect_self: Option<(StrId, Type)>,
    /// Operation names several EFFECTS declare, mapped to one candidate per effect.
    /// The only argument-type-driven selection left (see [`Cand`]).
    overloads: HashMap<StrId, Vec<Cand>>,
    /// Effect-operation uses that were ambiguous when first seen. Solved to a
    /// fixpoint at each definition boundary.
    pending: Vec<Pending>,
    /// Names this module defines itself, so a use of one is NOT rewritten to an
    /// imported module's copy.
    local_defs: HashSet<StrId>,
    /// Single imported values, `name -> module`, so a bare use lowers to the
    /// owning module even when another loaded module defines the same name.
    value_module: HashMap<StrId, StrId>,
    /// Names more than one import brings in, mapped to the modules that export
    /// them. A bare use is an error naming the owners; `Module.name` still works.
    ambiguous_imports: HashMap<StrId, Vec<StrId>>,
    /// Types imported bare, `name -> module`. Types and values share one
    /// namespace, so a type and a value two imports bring in are ambiguous.
    imported_types: HashMap<StrId, StrId>,
    /// Bare-call sites resolved to a specific module. Lowering rewrites the
    /// referenced `Expr::Var` to `MOD.name`.
    resolved_calls: HashMap<Aol<Expr>, StrId>,
    /// The context parameter type of each context-bearing definition in this
    /// module, sharing its variables with the exposed type, so a printed signature
    /// can show the instance fields.
    decl_ctx: HashMap<StrId, Type>,
    /// Top-level definitions whose signature has instance fields in its `&`
    /// parameter, by name, as the signature's AST handle (the context type is its
    /// first `from`). A use site plans the context from it and records the resolved
    /// value in [`Self::ctx_args`]; lowering injects it as a leading argument.
    /// Populated up front (own module) so resolution is order-independent, and
    /// extended from imports.
    global_ctx: HashMap<StrId, Aol<Expr>>,
    /// The same, keyed by `(module, name)` so a QUALIFIED use (`MOD.f`) plans its
    /// context too (the bare-keyed map collides when two modules define the name).
    qualified_ctx: HashMap<(StrId, StrId), Aol<Expr>>,
    /// This module's own context-bearing definitions, re-exported to importers.
    own_ctx: Vec<(StrId, Aol<Expr>)>,
    /// The signatures with `&` fields, by bare and by qualified name, and
    /// this module's own: an explicit `&{.t = T}` argument names a field.
    ctx_sigs: HashMap<StrId, Aol<Expr>>,
    qualified_ctx_sigs: HashMap<(StrId, StrId), Aol<Expr>>,
    own_ctx_sigs: Vec<(StrId, Aol<Expr>)>,
    /// The context scheme of each signature with a `&` that binds levels
    /// or fields (own and imported), and this module's own to export.
    /// See Note [Context schemes].
    ctx_schemes: HashMap<Aol<Expr>, Type>,
    own_ctx_schemes: Vec<(Aol<Expr>, Type)>,
    /// While a component is checked, the scheme each signed member's uses
    /// inside it instantiate. See Note [Recursive uses share levels].
    rec_schemes: HashMap<Aol<Expr>, Type>,
    /// Explicit `&{...}` arguments, keyed by the head reference site.
    ctx_given: HashMap<Aol<Expr>, Vec<UseOverride>>,
    /// `@Nat` fields passed at run time (see `ctx_sizes`): the definition whose
    /// body is being checked; each definition's signature and `@Nat` fields
    /// with their variables; the fields each body reads; the references to
    /// globals with `@Nat` fields, before and after the types are pinned; the
    /// fields each signature takes at run time (own and imported), this
    /// module's to export; and the results lowering reads.
    checking_def: Option<StrId>,
    /// The signature of the definition whose body is being checked.
    checking_sig: Option<Aol<Expr>>,
    def_sizes: HashMap<StrId, (Aol<Expr>, Aol<Expr>, Vec<(StrId, Type)>)>,
    /// The variables each definition's signature names, for showing its type
    /// in the signature's own terms.
    var_names: HashMap<StrId, Vec<(Type, StrId)>>,
    size_refs: HashMap<StrId, HashSet<StrId>>,
    size_pending: Vec<SizePending>,
    size_uses: Vec<SizeUse>,
    runtime_sizes: HashMap<Aol<Expr>, Vec<StrId>>,
    own_runtime_sizes: Vec<(Aol<Expr>, Vec<StrId>)>,
    size_params: HashMap<Aol<Expr>, Vec<StrId>>,
    size_args: HashMap<Aol<Expr>, Vec<CtxVal>>,
    /// The instance fields each definition, by its body, binds in its leading
    /// context parameter (see `ctx_fields`).
    use_params: HashMap<Aol<Expr>, Vec<StrId>>,
    /// This module's type-level globals by name, each the type it unfolds
    /// to, known before their registration so a `&` field's sort can be
    /// read through one anywhere in the module.
    own_alias_bodies: HashMap<StrId, (Vec<StrId>, Aol<Expr>)>,
    /// This module's interface wrappers: a context-bearing definition whose body
    /// only projects one field of its context, mapped to that field (see
    /// [`instances::wrapper_field`]).
    own_wrappers: HashMap<StrId, StrId>,
    /// Each use site of a context-bearing function, mapped to the resolved context
    /// value lowering injects ahead of the explicit arguments.
    ctx_args: HashMap<Aol<Expr>, CtxVal>,
    /// Context resolutions deferred to the enclosing definition's boundary, where
    /// inference has pinned the requirement's type variables.
    ctx_pending: Vec<PendingCtx>,
    /// Positional projections `e.1` taken while `e`'s type was unknown, as
    /// `(e's type, index, the projection's type)`: solved once `e` turns out a
    /// tuple, which an instance chosen at the definition's boundary may decide
    /// (`foldl (\acc e => .. e.1 ..) z xs` learns `e` from `xs`'s instance).
    pending_projs: Vec<(Type, usize, Type)>,
    /// Fields read off a value whose type was still a variable, as `(its type,
    /// the field, the read's type, where)`.
    /// See Note [Fields of a type not yet known].
    pending_fields: Vec<(Type, StrId, Type, Span)>,
    /// The elaborated signature of the definition currently being checked. Its type
    /// variables are the caller's to choose, so context resolution may not bind
    /// them: a `$ g : a -> @Str = \x => show x` must declare the context rather than
    /// have `a` silently specialized to the one instance that happens to exist. The
    /// signature is kept as a type (not a variable set) because unification may
    /// point its variables at others, and zonking at resolution time follows that.
    current_sig: Option<Type>,
    /// The instance fields of explicit `&{...}` arguments, keyed by the head
    /// reference site they apply to. Consumed when that reference plans its
    /// context.
    ctx_override: HashMap<Aol<Expr>, Vec<UseOverride>>,
    /// Every global whose type's head is a `@Class`, keyed by that head's name:
    /// the candidates a context requirement searches. Implementing an interface
    /// is just defining a value of its type, so there is nothing to mark.
    instances: HashMap<StrId, Vec<Inst>>,
    /// This module's own instances, re-exported to importers.
    own_instances: Vec<(StrId, Inst)>,
    /// This module's types that still hold `!` entry splices. A lenient round
    /// holds back a global whose body fails while any remain, since the entries a
    /// generator has yet to splice in may be what it is missing.
    pending_types: HashSet<StrId>,
    /// The operands of this module's `!` entries in `@struct`/`@union` bodies,
    /// checked once the module's globals are in scope, as `$ !` directives are.
    entry_splices: Vec<Aol<Expr>>,
    /// Whether a module this one imports awaits `!` entry splices, itself or
    /// through its own imports: their types reach this module incomplete too.
    imported_pending: bool,
    /// Type variables introduced by integer literals, which may be Int or Real;
    /// leftovers default to Int at the definition boundary. Each carries the
    /// literal's source span so a defaulting error can point at it.
    numeric: Vec<(Type, Span)>,
    /// This module's own exports, recorded after checking.
    own_values: Vec<(StrId, Type)>,
    own_type_names: Vec<StrId>,
    /// Types this module reaches through an import's declarations without
    /// importing their home module (`BB.Outer`'s field of `AA.Inner`), each with
    /// that home. They are in `structs`/`unions`/`aliases` so imported
    /// declarations elaborate, but a type this module writes cannot name them.
    hidden_types: HashMap<StrId, StrId>,
    /// The module that declares each type in scope, to name the import a use of
    /// a hidden type is missing.
    type_home: HashMap<StrId, StrId>,
    /// The module that declares each imported effect in scope.
    effect_home: HashMap<StrId, StrId>,
    /// Every type node of an imported declaration (struct fields, variant
    /// payloads, alias bodies, context signatures). Elaborating one of these
    /// may name a hidden type.
    foreign_tys: HashSet<Aol<Expr>>,
    /// The effects this module declares, exported so an importer can type a
    /// qualified `Effect.op` reference.
    own_effects: Vec<StrId>,
    /// Names declared after a `$ @private` marker: defined and usable within this
    /// module, but not exported, so no importer can bind or qualify them.
    private_names: HashSet<StrId>,
    /// Private names of the modules this one imports, `module -> names`. A
    /// qualified reference (`A.helper`) to one is rejected rather than deferred to
    /// the runtime, which would otherwise reach the still-present global.
    imported_private: HashMap<StrId, HashSet<StrId>>,
    /// Value schemes pulled in from imports (with their source module), finalized
    /// once.
    imported: HashMap<StrId, Vec<(Type, StrId)>>,
    /// Imported names reachable qualified as `MOD.name` (or `ALIAS.name`).
    qualified: HashMap<StrId, HashMap<StrId, Vec<Type>>>,
    /// Each import alias in scope (`$ @import V = VEC`), mapped to its module.
    alias_modules: HashMap<StrId, StrId>,
    /// Every name that qualifies imported names here: imported modules (bare or
    /// qualified-only) and import aliases.
    module_scopes: HashSet<StrId>,
    /// Values an aliased-only import exports, mapped to the aliases that reach
    /// them, so a bare use can name the qualified form.
    alias_values: HashMap<StrId, Vec<StrId>>,
    /// Types an aliased-only import exports, mapped to the alias that reaches
    /// them. Like a hidden type, a bare mention is an error; a qualified one
    /// (`V.Type`) is not.
    alias_types: HashMap<StrId, StrId>,
    module_name: StrId,
    /// The file this checker checked, which importers name: the module's own
    /// name, or one part of it (`ARESxMAP` declares `$ @mod ARES`).
    unit_name: Option<StrId>,
    /// The file each imported name comes from (`cmp_int` -> `ARESxMATH`), and the
    /// module each imported file is part of (`ARESxMATH` -> `ARES`).
    name_units: HashMap<StrId, StrId>,
    unit_modules: HashMap<StrId, StrId>,
    /// `[..]` literal sites resolved to a sized tensor `@Tensor n T`: the one `[...]`
    /// shape no hook can build, since the payload cannot carry the static size.
    /// Lowering flattens the collected elements with `@tensor_stack`.
    tensor_exprs: HashSet<Aol<Expr>>,
    /// Interpolated strings that build through an `@IInterp` instance; lowering
    /// takes their builder reading instead of the `@Str` default.
    interp_targets: HashSet<Aol<Expr>>,
    /// Interpolated strings built as a `Template`; lowering takes their quoted
    /// reading.
    interp_quoted: HashSet<Aol<Expr>>,
    /// The locals in scope at each expression splice `!X`, by the splice's span,
    /// so `@check` there sees them.
    splice_locals: Vec<(Span, Vec<(StrId, Type)>)>,
    /// String literals and interpolations built as `@Code`: the quotations.
    /// Lowering marks the code a generator's quotation writes with its module, so
    /// the splice site can resolve its names there.
    quotations: HashSet<Aol<Expr>>,
    /// Types written where a value stands (`f @Int`, `pair (@Int -> @Int)`),
    /// typed by their kind, and proofs (`@refl a`, `@transp ...`). They carry
    /// nothing at run time, so lowering erases each to `{}` (#535, #539).
    type_terms: HashSet<Aol<Expr>>,
    /// Each `@cast A B e x` along a proof, mapped to its `x`: the proof is
    /// erased, so lowering emits `x` (#539).
    proof_casts: HashMap<Aol<Expr>, Aol<Expr>>,
    /// The value a `let` binds, as the checker evaluates it, by the local's
    /// type: a `let` stays transparent in a proposition. See Note [Propositions].
    let_statics: HashMap<Type, propositions::Sorted>,
    /// The facts the branches enclosing the expression being checked
    /// establish (`c ~ true` in an `if`'s then-branch), innermost last.
    /// See Note [Proving propositions].
    hypotheses: Vec<Type>,
    /// The value a match lambda applied on the spot (`s |> \ | ...`) is
    /// matching, by its `Match` node, when the checker evaluates it.
    match_scruts: HashMap<Aol<Expr>, propositions::Sorted>,
    /// The hypotheses at the use being resolved, for its proposition fields,
    /// and the definition it stands in.
    proving: (Option<StrId>, Vec<Type>),
    /// Argument sites promoted to a record: a bare scalar `1` or a positional
    /// `{1, 2}` passed where a record is expected, mapped to the target record's
    /// field names (in order). Lowering wraps the value into a name-keyed record.
    promotions: HashMap<Aol<Expr>, Vec<StrId>>,
    /// `.{ ... }` struct-literal sites, mapped to the nominal struct name the
    /// checker resolved them to (from a type annotation / expected type, or the
    /// field set). Lowering reads this so a positional literal gets the right field
    /// names instead of falling back to positional indices.
    struct_lit_names: HashMap<Aol<Expr>, StrId>,
    /// Literal sites (`"..."`, `[..]`, an int, a real) that a blessed `@I*`
    /// construction interface builds into a user type instead of the built-in default,
    /// mapped to the resolved hook's `(owning module, emitted name)`. Lowering wraps
    /// the raw payload term in a call to this hook; an unrecorded literal folds to the
    /// plain built-in constant (no hook, no conversion).
    literal_hooks: HashMap<Aol<Expr>, HookImpl>,
    /// Blessed-interface VALUE sites (the `@IIndex` / `@IImagLit` head a desugar
    /// emits), mapped to the single field lowering projects off the instance that
    /// `ctx_args` records for the same site.
    blessed_sites: HashMap<Aol<Expr>, StrId>,
    /// Literal PATTERN sites (`| "foo"`, `| 42`) whose scrutinee is a user type,
    /// mapped to the resolved `(build hook, equality hook)`: the pattern matches by
    /// building the literal into the user type (build hook) and comparing it against
    /// the scrutinee (equality hook), instead of the built-in `==` on a primitive.
    literal_pattern_hooks: HashMap<Aol<Pattern>, (HookImpl, HookImpl)>,
    /// Sequence PATTERN pieces (`| [a, b]`, the `[h]` of `h :: t`, the `[z]` of
    /// `r ++ [z]`), mapped to the resolved view: `@ISeqView` for a piece matched
    /// from the front, `@ISeqViewBack` for one matched from the back. Lowering
    /// unfolds the piece through it.
    sequence_pattern_hooks: HashMap<Aol<Pattern>, HookImpl>,
    /// Sequence patterns on a sized tensor, mapped to the tensor's (static) size.
    /// Lengths are checked here, so lowering reads elements and slices directly.
    tensor_patterns: HashMap<Aol<Pattern>, u64>,
    /// The union each variant pattern resolved to, so the exhaustiveness check
    /// reads the same union a bare `.Tag` was typed against.
    variant_pattern_unions: HashMap<Aol<Pattern>, StrId>,
    /// `M.T.{ .. }` patterns with `M` a module, so `T` is a struct (#449).
    qualified_struct_pats: HashSet<Aol<Pattern>>,
    /// The scrutinee type of each literal, range, record and sequence pattern
    /// piece, read once the match is typed: the exhaustiveness check takes an
    /// integer type's value range from it, and the kernel's re-check the type
    /// a literal is tested at, a sequence viewed at or a record taken apart,
    /// and the record type a record pattern's `..rest` binds.
    literal_pattern_tys: HashMap<Aol<Pattern>, Type>,
    /// Each `@cast` application under 64 bits, mapped to its target's signedness
    /// and width. Lowering wraps the operand into that range.
    cast_widths: HashMap<Aol<Expr>, (bool, u32)>,
    /// Every integer literal's type, value, and span, in an expression or a
    /// pattern, range-checked once the module is solved (see [`Self::check_int_literals`]).
    int_literals: Vec<(Type, i64, Span)>,
    /// Non-fatal diagnostics (unreachable match arms), in source order.
    warnings: Vec<Diagnostic>,
    /// Errors the check recovered from, in the order met: a definition that fails
    /// is recorded here, given the error type, and checking moves on to the next.
    errors: Vec<Diagnostic>,
    /// Names of items the parser could not read. A use of one is not reported
    /// again: it gets the error type.
    broken: HashSet<StrId>,
    /// Where a missing `$ @import M` goes, and the text around the module name:
    /// after the last import, or before the first item.
    import_anchor: Option<(usize, &'static str, &'static str)>,
    /// Modules the driver could import, by the value names they define, for an
    /// "import it" fix on an unbound name.
    import_hints: Rc<HashMap<StrId, Vec<StrId>>>,
    /// Every `???` met, with its type and the binders in scope there (the
    /// candidates for filling it), reported once the definition is solved,
    /// and what the variables the enclosing arms refined stood for there.
    holes: Vec<(Aol<Expr>, Type, Vec<(StrId, Type)>, (Option<StrId>, Vec<Type>), HoleArms)>,
    /// Each expression's inferred type, kept only when an editor asks
    /// ([`Self::set_record_types`]): hover reads it after the check.
    expr_types: Option<HashMap<Aol<Expr>, Type>>,
    /// The type each use requires of its instance fields (a tuple for
    /// several), kept with [`Self::expr_types`]: the kernel's re-check reads
    /// the type fields only an instance fixes off it.
    ctx_reqs: HashMap<Aol<Expr>, Type>,
    /// What each handler handles, kept with [`Self::expr_types`]: the
    /// kernel's re-check states a handler by the effects it removes.
    handlers: HashMap<Aol<Expr>, Handled>,
    /// Each `@extern` node's type variable, zonked after solving to recover the
    /// concrete arrow the declaration constrained it to. Lowering reads the
    /// flattened arg/result marshalling names off this.
    extern_tys: HashMap<Aol<Expr>, Type>,
    /// Each `@extern` node's marshalling spec, built from `extern_tys` once the
    /// program is solved (see `build_extern_specs`): how the single applied Ares
    /// value maps to positional C arguments, the flattened C argument type names,
    /// and the result type name.
    extern_specs: HashMap<Aol<Expr>, ExternSpec>,
    /// This module's own foreign functions, keyed by the global name bound to the
    /// bare `@extern`. Aggregated with every dependency's `own_externs` (keyed by
    /// owner module) so lowering can flatten a foreign call it did not itself
    /// resolve across modules.
    own_externs: HashMap<StrId, ExternSpec>,
    /// This module's `@extern "ares"` definitions, each named for the runtime
    /// builtin it declares.
    own_builtins: HashSet<StrId>,
    /// The builtins imported modules declare, which no definition may reuse.
    imported_builtins: HashSet<StrId>,
    /// The ambient effect row: the effects the expression currently being
    /// inferred is allowed to perform. A call subsumes its callee's latent effect
    /// into this; a lambda body and a handler body run under a fresh/extended
    /// ambient; a top-level body runs under the empty closed row, so an unhandled
    /// effect fails to unify.
    ambient: Type,
    /// The first unknown type name met while converting a signature (a bare
    /// `Con` that is neither a base type nor a declared struct/union/alias). A
    /// type variable is a lowercase name, so an unknown capitalized name is a
    /// typo, surfaced at the end of the check.
    unknown_type: Option<Diagnostic>,
    /// Whether a type-level global's body is being elaborated, where the
    /// sorts `@Row` and `@Effect` are types of their own (`$ E : @Type 1 =
    /// @Row`).
    in_type_global: bool,
    /// Whether elaborating a type reports a lowercase name nothing binds
    /// ([`FreeNames`]), and the names found unbound so far.
    free_names: FreeNames,
    unbound: Vec<Unbound>,
    /// The variables of the signature whose body is being checked, by name:
    /// what an annotation inside the body may mention.
    scoped_tvars: HashMap<StrId, Type>,
    /// The `_`s met while elaborating a type, each a fresh variable the
    /// elaboration solves (#535), with the span it was written at. A
    /// definition's check takes the ones its signature wrote.
    wildcards: Vec<(Span, Type)>,
    /// The variables of the constructors matched so far in the definition
    /// being checked, which must stay opaque (see [`OpaqueVar`]).
    opaque_vars: Vec<OpaqueVar>,
    /// Set while a match arm's patterns are typed: only they refine
    /// indices. See Note [Index refinement].
    arm_patterns: bool,
    /// The variables the patterns of the enclosing arms solved, put back
    /// unbound as each arm ends.
    refined: Vec<unify::Refined>,
    /// The constructor variables the enclosing arms' patterns left unsolved,
    /// as rigid within those arms as the signature's own.
    arm_own: Vec<(VarId, StrId)>,
    /// Set during a metaprogram-expansion round (`$ !` codegen not yet run): an
    /// unbound value name is treated as a fresh type variable rather than an error,
    /// so a module that forward-references an about-to-be-injected definition still
    /// checks well enough to run its generators. The final round checks strictly.
    lenient: bool,
    /// Whether a lenient check took any of its lenient branches. One that did not
    /// is exactly the strict check of the same module.
    deferred: bool,
    /// The expression sites a lenient check deferred (an unbound name, an
    /// unresolved context or overload). Lowering marks the globals that contain
    /// one, so the driver does not run a `!` that would reach them.
    /// See Note [Deferred sites hold back generators].
    deferred_sites: HashSet<Aol<Expr>>,
    /// Set for the interactive shell: a top-level body is checked under an open
    /// ambient effect row rather than the pure closed row, so an entered expression
    /// may perform effects (`println`, file IO) the way a `main` body can. A
    /// batch-compiled file leaves this off, so its top level stays pure.
    open_effects: bool,
    /// The one global allowed to omit its signature: the binding a tool (the shell,
    /// `@eval`) wraps around an expression to learn its type. Never set for a file.
    inferred: Option<StrId>,
}

/// One candidate of an operation name that several EFFECTS declare (`ask` in both
/// `Reader` and `Config`). This is the one place left that picks a definition from
/// argument types: values are never overloaded, a name has one definition.
#[derive(Clone)]
struct Cand {
    ty: Type,
    module: Option<StrId>,
}

impl Cand {
    /// An effect-operation candidate, owned by no module (never rewritten to a
    /// qualified reference).
    fn local(ty: Type) -> Cand {
        Cand { ty, module: None }
    }
}

/// One candidate value for a context requirement: a global whose type's head is
/// the requirement's head constructor. `bundle` packs its exposed type and, when
/// the instance itself takes a context, that requirement, generalized together so
/// instantiating the bundle keeps their variables aligned.
#[derive(Clone)]
struct Inst {
    /// The global's name.
    name: StrId,
    module: Option<StrId>,
    bundle: Type,
    has_ctx: bool,
}

/// One binder in scope that could satisfy a context requirement. `index` is set
/// when the binder holds a BUNDLE of contexts and this is one component of it, so
/// the resolved value is `name.index`.
#[derive(Clone)]
struct CtxLocal {
    depth: usize,
    name: StrId,
    ty: Type,
    index: Option<usize>,
}

/// A context resolution deferred to the enclosing definition's boundary, where the
/// requirement's type variables are pinned.
struct PendingCtx {
    site: Aol<Expr>,
    fname: StrId,
    req: Type,
    /// The enclosing definition's signature, whose variables resolution may not
    /// bind (zonked at resolution time, so a variable chain is followed).
    sig: Option<Type>,
    /// Binders in scope at the use site that could satisfy the requirement. Captured
    /// there because the scopes are gone by the time the boundary resolves.
    locals: Vec<CtxLocal>,
    /// The fields of a several-field bundle an explicit `&` argument gave, by
    /// position in the bundle, already checked; the rest are searched.
    given: Vec<(usize, Aol<Expr>)>,
    /// The definition the use stands in, and the hypotheses in scope there,
    /// which prove its proposition fields.
    hyps: (Option<StrId>, Vec<Type>),
}

/// An explicit `&{.f = e}` argument of a call, off the spine: its fields, or
/// those of one kind (instances, or what unification solves), and how many
/// explicit arguments precede it.
#[derive(Clone, Debug)]
pub(crate) struct UseOverride {
    pub(crate) at: u32,
    pub(crate) inits: Vec<FieldInit>,
    pub(crate) site: Aol<Expr>,
}

/// A deferred overload use: its candidate set, the argument types, the fresh
/// result variable standing in for the (not-yet-known) result, and the call site
/// to annotate once it resolves.
struct Pending {
    name: StrId,
    candidates: Vec<Cand>,
    args: Vec<Type>,
    result: Type,
    site: Option<Aol<Expr>>,
}

/// The outcome of trying a candidate set against argument types.
enum Match {
    Unique(usize),
    None,
    Ambiguous,
}

// ## Construction

/// Where a module's bare names are defined, from [`Checker::homes`].
#[derive(Clone, Debug, Default)]
pub struct Homes {
    /// Each value name reached bare, to the module that defines it.
    pub values: HashMap<StrId, StrId>,
    /// Each type name reached bare, to the module that declares it.
    pub types: HashMap<StrId, StrId>,
    /// Each effect in scope, to the module that declares it: a row's labels
    /// are effects, whatever types share their names.
    pub effects: HashMap<StrId, StrId>,
    /// Each qualifier in scope (an imported module's name, an alias), to its module.
    pub modules: HashMap<StrId, StrId>,
    /// Each module reached qualified, to the qualifier that reaches it, its own
    /// name over an alias.
    pub qualifiers: HashMap<StrId, StrId>,
    /// Each value and type name reached bare, to the file that defines it: its
    /// module's, or the part of it (`cmp_int` -> `ARESxMATH`).
    pub units: HashMap<StrId, StrId>,
}

impl<'a> Checker<'a> {
    pub fn new(ast: &'a Ast, types: Rc<Types>) -> Checker<'a> {
        let unifier = Unifier::new(types);
        let ambient = unifier.types.row_empty();
        let mut c = Checker {
            ast,
            unifier,
            scopes: vec![HashMap::new()],
            local_sites: vec![HashMap::new()],
            local_refs: HashMap::new(),
            structs: HashMap::new(),
            unions: HashMap::new(),
            lazy_slots: HashMap::new(),
            crepr_layouts: HashMap::new(),
            aliases: HashMap::new(),
            alias_param_levels: HashMap::new(),
            universe_errors: Vec::new(),
            level_names: HashSet::new(),
            nat_consts: HashMap::new(),
            unfolding: Vec::new(),
            type_env: Vec::new(),
            type_scope: None,
            effect_ops: HashMap::new(),
            imported_effect_ops: HashMap::new(),
            effect_arity: HashMap::new(),
            effect_kinds: HashMap::new(),
            effect_self: None,
            overloads: HashMap::new(),
            pending: Vec::new(),
            local_defs: HashSet::new(),
            value_module: HashMap::new(),
            ambiguous_imports: HashMap::new(),
            imported_types: HashMap::new(),
            resolved_calls: HashMap::new(),
            decl_ctx: HashMap::new(),
            global_ctx: HashMap::new(),
            qualified_ctx: HashMap::new(),
            own_ctx: Vec::new(),
            ctx_sigs: HashMap::new(),
            qualified_ctx_sigs: HashMap::new(),
            own_ctx_sigs: Vec::new(),
            ctx_schemes: HashMap::new(),
            own_ctx_schemes: Vec::new(),
            rec_schemes: HashMap::new(),
            ctx_given: HashMap::new(),
            checking_def: None,
            checking_sig: None,
            def_sizes: HashMap::new(),
            var_names: HashMap::new(),
            size_refs: HashMap::new(),
            size_pending: Vec::new(),
            size_uses: Vec::new(),
            runtime_sizes: HashMap::new(),
            own_runtime_sizes: Vec::new(),
            size_params: HashMap::new(),
            size_args: HashMap::new(),
            use_params: HashMap::new(),
            own_alias_bodies: HashMap::new(),
            own_wrappers: HashMap::new(),
            ctx_args: HashMap::new(),
            ctx_pending: Vec::new(),
            pending_projs: Vec::new(),
            pending_fields: Vec::new(),
            current_sig: None,
            ctx_override: HashMap::new(),
            instances: HashMap::new(),
            own_instances: Vec::new(),
            pending_types: HashSet::new(),
            entry_splices: Vec::new(),
            imported_pending: false,
            numeric: Vec::new(),
            own_values: Vec::new(),
            own_type_names: Vec::new(),
            hidden_types: HashMap::new(),
            type_home: HashMap::new(),
            effect_home: HashMap::new(),
            foreign_tys: HashSet::new(),
            own_effects: Vec::new(),
            private_names: HashSet::new(),
            imported_private: HashMap::new(),
            imported: HashMap::new(),
            qualified: HashMap::new(),
            alias_modules: HashMap::new(),
            module_scopes: HashSet::new(),
            alias_values: HashMap::new(),
            alias_types: HashMap::new(),
            module_name: StrId::intern(""),
            unit_name: None,
            name_units: HashMap::new(),
            unit_modules: HashMap::new(),
            tensor_exprs: HashSet::new(),
            interp_targets: HashSet::new(),
            interp_quoted: HashSet::new(),
            splice_locals: Vec::new(),
            quotations: HashSet::new(),
            type_terms: HashSet::new(),
            proof_casts: HashMap::new(),
            let_statics: HashMap::new(),
            hypotheses: Vec::new(),
            match_scruts: HashMap::new(),
            proving: (None, Vec::new()),
            promotions: HashMap::new(),
            struct_lit_names: HashMap::new(),
            literal_hooks: HashMap::new(),
            blessed_sites: HashMap::new(),
            literal_pattern_hooks: HashMap::new(),
            sequence_pattern_hooks: HashMap::new(),
            tensor_patterns: HashMap::new(),
            variant_pattern_unions: HashMap::new(),
            qualified_struct_pats: HashSet::new(),
            literal_pattern_tys: HashMap::new(),
            cast_widths: HashMap::new(),
            int_literals: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
            broken: HashSet::new(),
            import_anchor: None,
            import_hints: Rc::new(HashMap::new()),
            expr_types: None,
            ctx_reqs: HashMap::new(),
            handlers: HashMap::new(),
            holes: Vec::new(),
            extern_tys: HashMap::new(),
            extern_specs: HashMap::new(),
            own_externs: HashMap::new(),
            own_builtins: HashSet::new(),
            imported_builtins: HashSet::new(),
            ambient,
            unknown_type: None,
            in_type_global: false,
            free_names: FreeNames::Bind,
            unbound: Vec::new(),
            scoped_tvars: HashMap::new(),
            wildcards: Vec::new(),
            opaque_vars: Vec::new(),
            arm_patterns: false,
            refined: Vec::new(),
            arm_own: Vec::new(),
            lenient: false,
            deferred: false,
            deferred_sites: HashSet::new(),
            open_effects: false,
            inferred: None,
        };
        c.install_builtins();
        c
    }

    /// Enable lenient checking for a metaprogram-expansion round: an unbound value
    /// name becomes a fresh variable instead of an error, so a module that
    /// forward-references an about-to-be-injected definition still type-checks
    /// enough to run its `$ !` generators. The final round leaves this off.
    pub fn set_lenient(&mut self, lenient: bool) {
        self.lenient = lenient;
    }

    /// Whether a lenient check deferred anything (an unbound name, a missing
    /// instance or overload). When it did not, the check is the strict one.
    pub fn deferred(&self) -> bool {
        self.deferred
    }

    /// The sites a lenient check deferred. See [`Self::deferred_sites`].
    pub fn deferred_sites(&self) -> &HashSet<Aol<Expr>> {
        &self.deferred_sites
    }

    /// Whether some type this module sees, its own or an imported one, still
    /// waits for its `!` entries, so a body failing against it may only be early.
    pub fn awaits_splices(&self) -> bool {
        !self.pending_types.is_empty() || self.imported_pending
    }

    /// Take a lenient branch at `site`: leave it unresolved for a later round.
    fn defer(&mut self, site: Option<Aol<Expr>>) {
        self.deferred = true;
        self.deferred_sites.extend(site);
    }

    /// Point the checker at `ast`, a copy of its tree with nodes only appended
    /// since it checked. Every handle it holds resolves the same in the copy, so
    /// the copy can stand in for the original, which may then be dropped.
    pub fn rebind_ast(&mut self, ast: &'a Ast) {
        assert!(ast.exprs.len() >= self.ast.exprs.len(), "a rebound tree must extend the original");
        self.ast = ast;
    }

    /// Check top-level bodies under an open ambient effect row (see `open_effects`).
    /// The interactive shell turns this on so an entered expression may perform IO.
    pub fn set_open_effects(&mut self, open: bool) {
        self.open_effects = open;
    }

    /// Let the global `name` omit its signature (see `inferred`).
    pub fn set_inferred(&mut self, name: &'static str) {
        self.inferred = Some(StrId::intern(name));
    }

    /// Supply the module names an unbound name may suggest importing.
    pub fn set_import_hints(&mut self, hints: Rc<HashMap<StrId, Vec<StrId>>>) {
        self.import_hints = hints;
    }

    /// Keep every expression's type for [`Self::expr_type`].
    pub fn set_record_types(&mut self, on: bool) {
        self.expr_types = on.then(HashMap::new);
    }
}

// ## AST access

impl<'a> Checker<'a> {
    fn node(&self, e: Aol<Expr>) -> &'a Expr {
        self.ast.expr(e)
    }

    fn pnode(&self, p: Aol<Pattern>) -> &'a Pattern {
        self.ast.pat(p)
    }
}

// ## Checking a program

impl<'a> Checker<'a> {
    /// Check a whole program, returning the inferred (generalized) type of every
    /// global definition, in source order.
    pub fn check_program(&mut self, program: &Program) -> Result<Vec<(StrId, Type)>> {
        self.module_name = program.module;
        self.register_target_namespace();
        self.collect_private_names(program);
        self.check_import_aliases(program);
        self.finalize_imports();
        for item in self.ast.slice(program.items) {
            if let Item::Struct { name, .. } | Item::Union { name, .. } | Item::Alias { name, .. } = item {
                self.ambiguous_imports.remove(name);
            }
        }
        self.note_type_globals(program);
        self.register_types(program)?;
        self.check_type_module_clashes(program);
        self.validate_crepr_structs()?;
        // Row registration elaborates struct field types only to cache their rows
        // for the bridge; it must not report type errors (a field may reference a
        // type not imported into this module, e.g. a re-exported struct's internals).
        // Real unknown-type errors are still caught when definitions are elaborated.
        let saved_unknown = self.unknown_type.take();
        self.register_struct_rows();
        self.unknown_type = saved_unknown;
        self.register_effects(program)?;
        self.check_decl_kinds(program)?;
        self.check_decl_levels(program)?;
        self.check_alias_levels(program)?;
        self.check_positivity(program)?;

        let defs: Vec<Def> = self
            .ast
            .slice(program.items)
            .iter()
            .zip(self.ast.slice(program.spans))
            .filter_map(|(item, span)| match item {
                Item::Def {
                    name,
                    sig,
                    body,
                } => Some(Def {
                    name: *name,
                    name_span: span.name,
                    sig: *sig,
                    ctx: sig.is_some_and(|s| self.has_uses(s)),
                    body: *body,
                }),
                _ => None,
            })
            .collect();

        self.local_defs = defs.iter().map(|d| d.name).collect();
        for def in defs.iter().filter(|d| d.ctx) {
            let sig = def.sig.expect("an instance field is declared by a signature");
            let [one] = self.use_fields(sig)[..] else { continue };
            if let Some(field) = instances::wrapper_field(self.ast, one.name, def.body) {
                self.own_wrappers.insert(def.name, field);
            }
        }

        // One name, one definition: a module may not define a name twice, since a
        // name's type is its contract and two definitions would make it dishonest.
        // Types and values share the namespace: a type is a global of type `@Type`.
        let mut types: HashMap<StrId, Option<Span>> = HashMap::new();
        for (item, span) in self.ast.slice(program.items).iter().zip(self.ast.slice(program.spans)) {
            let (Item::Struct { name, .. } | Item::Union { name, .. } | Item::Alias { name, .. } | Item::Effect { name, .. }) =
                item
            else {
                continue;
            };
            if let Some(first) = types.get(name) {
                self.errors.push(defined_twice(*name, self.module_name, span.name.unwrap_or(span.full), *first, false));
            } else {
                types.insert(*name, span.name);
            }
        }
        let mut seen: HashSet<StrId> = HashSet::new();
        let mut defs = defs;
        let mut dups = Vec::new();
        for (i, d) in defs.iter().enumerate() {
            if self.imported_builtins.contains(&d.name) {
                let span = self.ast.expr_span(d.body).unwrap_or(Span::at(0));
                self.errors.push(diag!(
                    Code::DuplicateSymbol, span, 0,
                    "`{}` is a builtin and cannot be redefined", d.name;
                    note: "CORE declares it with `@extern \"ares\"`, and the compiler \
                           relies on its meaning"
                ));
                dups.push(i);
            } else if d.name.as_str() == ty::PROP_EQ {
                let span = d.name_span.or(self.ast.expr_span(d.body)).unwrap_or(Span::at(0));
                self.errors.push(diag!(
                    Code::DuplicateSymbol, span, 0,
                    "`~` is the equality of propositions and cannot be redefined";
                    note: "`a ~ b` is the proposition that `a` and `b` are equal, checked by the compiler"
                ));
                dups.push(i);
            } else if let Some(first) = types.get(&d.name) {
                let span = d.name_span.or(self.ast.expr_span(d.body)).unwrap_or(Span::at(0));
                self.errors.push(defined_twice(d.name, self.module_name, span, *first, true));
                dups.push(i);
            } else if !seen.insert(d.name) {
                let span = self.ast.expr_span(d.body).unwrap_or(Span::at(0));
                self.errors.push(diag!(
                    Code::DuplicateSymbol, span, 0,
                    "`{}` is defined twice in module `{}`", d.name, self.module_name;
                    note: "a name has one type";
                    help: "to give an operation several types, declare an interface and \
                           define one instance per type"
                ));
                dups.push(i);
            }
        }
        for i in dups.into_iter().rev() {
            defs.remove(i);
        }
        for name in self.ast.slice(program.broken) {
            self.broken.insert(*name);
        }
        self.import_anchor = import_anchor(self.ast, program);
        // A local definition SHADOWS an imported value of the same name, so the
        // import's binding, owner, and context registration all give way to it.
        for d in &defs {
            self.value_module.remove(&d.name);
            self.global_ctx.remove(&d.name);
            self.ctx_sigs.remove(&d.name);
            self.ambiguous_imports.remove(&d.name);
        }

        // Register context-bearing definitions up front so a use anywhere in the
        // module resolves them regardless of source order.
        for d in &defs {
            if !d.ctx {
                continue;
            }
            let sig = d.sig.expect("an instance field is declared by a signature");
            self.check_ctx_head(d.name, sig)?;
            self.own_ctx.push((d.name, sig));
            self.qualified_ctx.insert((self.module_name, d.name), sig);
            self.global_ctx.insert(d.name, sig);
        }

        // Index every global whose type's head is a `@Class`: these are the
        // instances a context requirement searches.
        for d in &defs {
            let Some(sig) = d.sig else { continue };
            if !self.sort_fields(sig).is_empty() || self.ast.level_params.get(sig).is_some() {
                self.own_ctx_sigs.push((d.name, sig));
                self.qualified_ctx_sigs.insert((self.module_name, d.name), sig);
                self.ctx_sigs.insert(d.name, sig);
            }
            self.check_ctx_fields(sig, true);
            let mut tvars = self.sig_tvars(sig);
            self.ty_reporting(sig, &mut tvars, Some(sig));
            let (exposed, ctx) = self.scheme_and_ctx(sig);
            let Some(head) = self.ctx_head(self.unifier.zonk(exposed)) else {
                continue;
            };
            if !self.is_class(head) {
                continue;
            }
            self.check_instance_terminates(d.name, sig, exposed, ctx);
            let bundle = self.instance_bundle(exposed, ctx);
            let inst = Inst {
                name: d.name,
                module: Some(self.module_name),
                bundle,
                has_ctx: ctx.is_some(),
            };
            self.own_instances.push((d.name, inst.clone()));
            self.instances.entry(head).or_default().push(inst);
        }

        let single_index: HashMap<StrId, usize> = defs
            .iter()
            .enumerate()
            .map(|(i, d)| (d.name, i))
            .collect();
        let graph = dependency_graph(self.ast, &defs, &single_index);

        let mut types: HashMap<StrId, Type> = HashMap::new();
        for component in utilities::tarjan::strongly_connected_components(&graph) {
            let level = self.unifier.level();
            let level_mark = self.unifier.level_mark();
            // An unknown type name met along the way is the likelier root cause
            // of whatever went wrong after it (`foo : MyTyp = .{..}` fails to
            // build a struct because `MyTyp` does not exist), so it wins.
            let checked = self.check_component(&component, &defs, &mut types);
            self.report_holes();
            if checked.is_err() {
                // A component that failed has no levels left to settle.
                self.unifier.forget_levels(level_mark);
            }
            match checked {
                Ok(()) => self.require_signatures(&component, &defs, &types),
                // A type still waiting on its generated entries may be what this
                // component lacks, so a lenient round holds it back for a later one
                // rather than failing. See Note [Deferred sites hold back generators].
                Err(_) if self.lenient && self.awaits_splices() => {
                    self.unknown_type = None;
                    for &i in &component {
                        self.defer(Some(defs[i].body));
                    }
                    self.recover_component(level, &component, &defs, &mut types);
                }
                Err(d) => {
                    let d = self.unknown_type.take().unwrap_or(d);
                    self.errors.push(d);
                    self.recover_component(level, &component, &defs, &mut types);
                }
            }
        }
        self.size_pending.clear();
        self.finish_sizes();
        self.finish_levels();

        let out: Vec<(StrId, Type)> =
            defs.iter().map(|d| (d.name, types[&d.name])).collect();

        self.own_values = out.clone();
        if let Some(d) = self.unknown_type.take() {
            self.errors.push(d);
        }
        if let Some(first) = self.first_error() {
            return Err(first);
        }
        self.check_int_literals()?;
        self.build_extern_specs()?;
        for d in &defs {
            match self.node(d.body) {
                Expr::Extern { .. } => {
                    if let Some(spec) = self.extern_specs.get(&d.body) {
                        self.own_externs.insert(d.name, spec.clone());
                    }
                }
                Expr::Builtin => {
                    self.own_builtins.insert(d.name);
                }
                _ => {}
            }
        }
        // Type-check `$ !<expr>` directives. All globals are in scope now, so
        // the expression resolves like a top-level body. The directive runs under
        // a closed `<@Meta>` handler and nothing else, so a stray `@IO` in a
        // generator is rejected (hermetic); `@build` is the one context that also
        // discharges `<@IO>`.
        let runs: Vec<Aol<Expr>> = self
            .ast
            .slice(program.items)
            .iter()
            .filter_map(|item| match item {
                Item::Run(e, _) => Some(*e),
                _ => None,
            })
            .collect();
        for e in std::mem::take(&mut self.entry_splices) {
            self.meta_splice_operand(e);
        }
        for e in runs {
            self.ambient = self.meta_ambient();
            let checked = self.check_run(e);
            if checked.is_err() && self.lenient && self.awaits_splices() {
                self.pending.clear();
                self.ctx_pending.clear();
                self.pending_fields.clear();
                self.defer(Some(e));
                continue;
            }
            checked?;
        }
        Ok(out)
    }

    /// Check a `$ !` directive's operand builds `@Code`, so a string literal
    /// there is a quotation. A directive is its own boundary: whatever it planned
    /// (an overload, a context) is resolved here, since no definition encloses it.
    fn check_run(&mut self, e: Aol<Expr>) -> Result<()> {
        let code = self.unifier.types.con("@Code");
        self.check(e, code)?;
        self.solve_pending()?;
        self.resolve_pending_ctx()?;
        self.settle_fields()?;
        match self.unsolved_equation() {
            Some(d) => Err(d.fill_span(self.ast.expr_span(e).unwrap_or(Span::at(0)))),
            None => Ok(()),
        }
    }

    /// The first size or row equation left unsolved, as an error, after
    /// dropping them all.
    fn unsolved_equation(&mut self) -> Option<Diagnostic> {
        let size = self.unifier.unsolved_size();
        let row = self.unifier.unsolved_row();
        size.or(row)
    }

    /// The ambient a top-level body starts under: the pure closed row normally, or
    /// a fresh open row for the shell (`open_effects`), so an entered expression may
    /// perform effects the way a `main` body can without leaking them into its type.
    fn top_level_ambient(&mut self) -> Type {
        if self.open_effects {
            self.unifier.fresh()
        } else {
            self.unifier.types.row_empty()
        }
    }

    fn check_component(
        &mut self,
        component: &[usize],
        defs: &[Def],
        types: &mut HashMap<StrId, Type>,
    ) -> Result<()> {
        // See Note [Rémy levels].
        self.unifier.enter_level();
        let level_mark = self.unifier.level_mark();
        // See Note [Recursive uses share levels].
        for &i in component {
            if let Some(sig) = defs[i].sig {
                let scheme = self.rec_scheme(sig);
                self.rec_schemes.insert(sig, scheme);
            }
        }
        let mut declared = Vec::with_capacity(component.len());
        for &i in component {
            let v = self.unifier.fresh();
            // A use inside the group sees a signed member's signature, so it may
            // recurse at another type. Not with a row tail: the body may extend
            // the row, and a use that saw only the signature would miss that.
            // Nor with a `_`: the body solves it, so until then the signature
            // is only a shape (a partial signature).
            let seen = match (defs[i].sig, defs[i].ctx) {
                (Some(sig), false) if !self.sig_has_row_tail(sig) && first_wildcard(self.ast, sig).is_none() => {
                    let TypeNode::Tuple(items) = self.unifier.types.node(self.rec_schemes[&sig]) else {
                        unreachable!("a context scheme is a tuple")
                    };
                    self.unifier.types.items(items)[0]
                }
                _ => v,
            };
            self.bind(defs[i].name, seen);
            declared.push(v);
        }
        // A member with a signature has its declared shape before any body in
        // the group is checked. Otherwise a call to it from a sibling checked
        // first meets a bare variable, and the effect of applying it is equated
        // with that sibling's ambient row, which the signature later closes.
        for (&i, decl) in component.iter().zip(&declared) {
            if component.len() > 1 {
                self.bind_signature(&defs[i], *decl)?;
            }
        }
        let mut sig_vars = Vec::new();
        for (&i, decl) in component.iter().zip(&declared) {
            if let Some(vars) = self.check_def_body(&defs[i], *decl)? {
                sig_vars.push(vars);
            }
        }
        self.solve_pending()?;
        self.resolve_pending_ctx()?;
        self.settle_fields()?;
        self.settle_sizes();
        if let Some(d) = self.unsolved_equation() {
            let first = &defs[component[0]];
            let span = first.name_span.or_else(|| self.ast.expr_span(first.body)).unwrap_or(Span::at(0));
            return Err(d.fill_span(span));
        }
        for vars in &sig_vars {
            self.check_sig_vars_rigid(vars)?;
            self.check_sig_wildcards(vars)?;
        }
        let mut keep = HashSet::new();
        for decl in &declared {
            self.unifier.vars_with_levels(*decl, &mut keep);
        }
        let ctx_schemes: Vec<(Aol<Expr>, Type)> = sig_vars.iter().filter_map(|v| v.ctx_scheme).collect();
        for (_, scheme) in &ctx_schemes {
            self.unifier.vars_with_levels(*scheme, &mut keep);
        }
        if let Err((c, _, _)) = self.unifier.settle_levels(level_mark, &keep) {
            let first = &defs[component[0]];
            let at = first.name_span.or_else(|| self.ast.expr_span(first.body)).unwrap_or(Span::at(0));
            let shown = self.unifier.show_all_named(&[c.lhs, c.rhs], self.sig_names(first.name));
            return Err(universe_error(c.span.unwrap_or(at), &shown[0], &shown[1]));
        }
        for &i in component {
            self.check_level_if(&defs[i], level_mark)?;
        }
        self.unifier.release_labels();
        self.unifier.leave_level();
        let mono = self.pending_vars();
        for (&i, decl) in component.iter().zip(&declared) {
            self.unifier.generalize_except(*decl, &mono);
            self.bind(defs[i].name, *decl);
            types.insert(defs[i].name, self.unifier.zonk(*decl));
        }
        self.rec_schemes.clear();
        for (sig, scheme) in ctx_schemes {
            self.unifier.generalize_except(scheme, &mono);
            let scheme = self.unifier.zonk(scheme);
            self.ctx_schemes.insert(sig, scheme);
            self.own_ctx_schemes.push((sig, scheme));
        }
        Ok(())
    }

    /// Settle the level constraints no definition took, those of types
    /// elaborated outside any (a global's signature at registration).
    fn finish_levels(&mut self) {
        let mut found = std::mem::take(&mut self.universe_errors);
        let mut seen = HashSet::new();
        found.retain(|d| {
            let r = d.root();
            seen.insert((r.span.start, r.span.end, d.to_string()))
        });
        self.errors.extend(found);
        if let Err((c, lhs, rhs)) = self.unifier.settle_levels(0, &HashSet::new()) {
            self.errors.push(universe_error(c.span.unwrap_or(Span::at(0)), &lhs, &rhs));
        }
    }

    /// Report each member of a checked component that has no signature. A global's
    /// type is its contract with every importer, so it is always written; the
    /// inferred type is offered as the annotation.
    fn require_signatures(&mut self, component: &[usize], defs: &[Def], types: &HashMap<StrId, Type>) {
        for &i in component {
            let d = &defs[i];
            if d.sig.is_some() || self.inferred == Some(d.name) {
                continue;
            }
            let shown = self.show(types[&d.name]);
            let span = d.name_span.or_else(|| self.ast.expr_span(d.body)).unwrap_or(Span::at(0));
            let mut diag = diag!(
                Code::TypeAnnotationRequired, span, 0,
                "global `{}` has no type annotation", d.name;
                note: "global symbols require a type annotation"
            );
            let rewrite = format!("the type `{shown}` was deduced for `{}`, rewrite it like this", d.name);
            diag = match d.name_span {
                Some(at) => diag.with_fix(
                    rewrite,
                    vec![Edit::new(Span::at(at.end), format!(" : {shown}"))],
                    Applicability::MachineApplicable,
                ),
                None => diag.with_help(format!("the type `{shown}` was deduced for `{}`", d.name)),
            };
            self.errors.push(diag);
        }
    }

    /// Undo what a failed [`Self::check_component`] left half done, then give
    /// each member a type its uses can lean on: its signature when it has one
    /// (callers are still checked against it), the error type otherwise.
    fn recover_component(
        &mut self,
        level: crate::typing::types::Level,
        component: &[usize],
        defs: &[Def],
        types: &mut HashMap<StrId, Type>,
    ) {
        self.unifier.unwind_level(level);
        self.rec_schemes.clear();
        let _ = self.unifier.unsolved_size();
        let _ = self.unifier.unsolved_row();
        self.unifier.release_labels();
        self.scopes.truncate(1);
        self.local_sites.truncate(1);
        self.pending.clear();
        self.ctx_pending.clear();
        self.pending_fields.clear();
        self.current_sig = None;
        self.ambient = self.unifier.types.row_empty();
        for &i in component {
            let d = &defs[i];
            let ty = match (d.sig, d.ctx) {
                (Some(sig), false) => self.scheme_and_ctx(sig).0,
                _ => self.unifier.types.error(),
            };
            self.unknown_type = None;
            self.bind(d.name, ty);
            types.insert(d.name, ty);
        }
    }

    /// Report each pending `???`: its type, and the names in scope that would
    /// fill it (GHC's valid hole fits), each offered as a fix.
    fn report_holes(&mut self) {
        let holes = std::mem::take(&mut self.holes);
        for (site, t, locals, (def, hyps), arms) in holes {
            // A hole in a match arm has the type the arm's equations give it.
            let t = self.unifier.apply_links(t, &arms.links);
            let locals: Vec<(StrId, Type)> = locals.iter().map(|&(n, t)| (n, self.unifier.apply_links(t, &arms.links))).collect();
            let goal = self.is_prop(t);
            // A hole names the variables of its definition as its signature
            // does, and those of the constructors it is matched under as they
            // do, primed where a name is taken.
            let mut names = def.map(|d| self.sig_names(d)).unwrap_or_default();
            for (v, name) in arms.own {
                let mut name = name.to_string();
                while names.values().any(|n| *n == name) {
                    name.push('\'');
                }
                names.entry(v).or_insert(name);
            }
            let shown = self.unifier.show_all_named(&[t], names.clone()).remove(0);
            let mut tys: Vec<Type> = locals.iter().map(|(_, t)| *t).collect();
            tys.push(t);
            let mut rigid = self.unifier.rigid_generics(&tys, "a type variable of the definition");
            let t = rigid.pop().unwrap();
            let locals: Vec<(StrId, Type)> = locals.iter().map(|(n, _)| *n).zip(rigid).collect();
            let globals: Vec<(StrId, Type)> = self.scopes[0].iter().map(|(n, t)| (*n, *t)).collect();
            let mut fits: Vec<StrId> = Vec::new();
            for (name, scheme) in locals.iter().chain(globals.iter()) {
                // `@` names are builtins and `#` names binders the parser made.
                if name.as_str().starts_with(['@', '#']) || *name == crate::lexer::HOLE || fits.contains(name) {
                    continue;
                }
                let save = self.unifier.save();
                let inst = self.unifier.instantiate(*scheme);
                let ok = self.unifier.unify(inst, t, "a hole fit").is_ok();
                self.unifier.restore(save);
                if ok {
                    fits.push(*name);
                }
            }
            // Locals first (they are the likeliest), then the rest by name.
            let n_local = fits.iter().filter(|f| locals.iter().any(|(l, _)| l == *f)).count();
            fits[n_local..].sort_unstable_by_key(|f| f.as_str());
            let span = self.ast.expr_span(site).unwrap_or(Span::at(0));
            let mut d = diag!(Code::TypedHole, span, 0, "hole `???` has type `{shown}`");
            if fits.is_empty() {
                d = d.with_note("nothing in scope has this type");
            } else {
                let listed: Vec<String> = fits.iter().take(MAX_HOLE_FITS).map(|f| format!("`{f}`")).collect();
                d = d.with_note(format!("in scope with this type: {}", listed.join(", ")));
                for f in fits.iter().take(MAX_HOLE_FITS) {
                    d = d.with_fix(
                        format!("fill the hole with `{f}`"),
                        vec![Edit::new(span, f.as_str())],
                        Applicability::MaybeIncorrect,
                    );
                }
            }
            // A hole where a proof stands is a goal: the hypotheses that
            // could prove it are what the author needs to see.
            if goal {
                d = match hyps.as_slice() {
                    [] => d.with_note("no hypothesis is in scope"),
                    _ => {
                        let shown: Vec<String> = self.unifier.show_all_named(&hyps, names).into_iter().map(|h| format!("`{h}`")).collect();
                        d.with_note(format!("hypotheses in scope: {}", shown.join(", ")))
                    }
                };
            }
            self.errors.push(d);
        }
    }

    /// Every error recovered from so far, most fundamental first, without the
    /// consequences of an earlier one (a message naming the error type).
    pub fn errors(&self) -> Vec<Diagnostic> {
        let mut seen = HashSet::new();
        self.errors
            .iter()
            .filter(|d| !mentions_error_type(d))
            .filter(|d| seen.insert((d.root().code.name(), d.root().span.start, d.root().span.end, d.root().msg.clone())))
            .cloned()
            .collect()
    }

    /// Whether the check recovered from any error (so [`Self::errors`] has the
    /// full report, possibly empty once consequences are dropped).
    pub fn recovered(&self) -> bool {
        !self.errors.is_empty()
    }

    /// This module's definitions and their types, as exported to importers. After
    /// a failed check a broken definition has its signature or the error type.
    pub fn own_values(&self) -> &[(StrId, Type)] {
        &self.own_values
    }

    fn first_error(&self) -> Option<Diagnostic> {
        self.errors.first().cloned()
    }

    /// The non-fatal diagnostics this check produced (unreachable match arms).
    pub fn warnings(&self) -> &[Diagnostic] {
        &self.warnings
    }

    /// This module's name.
    pub fn module_name(&self) -> StrId {
        self.module_name
    }

    /// The name importers write for this checker's file: its module's, unless
    /// [`Checker::set_unit_name`] says it is one part of a module.
    pub fn unit_name(&self) -> StrId {
        self.unit_name.unwrap_or(self.module_name)
    }

    pub fn set_unit_name(&mut self, unit: &str) {
        self.unit_name = Some(StrId::intern(unit));
    }
}

// ## Scope

impl<'a> Checker<'a> {
    /// The type store this checker built its types in, so a caller holding a
    /// `Type` can read it back.
    pub fn types(&self) -> &Types {
        &self.unifier.types
    }

    /// The closed form of declared type `name`'s universe, by its
    /// parameters' levels. See Note [Declaration levels].
    pub fn declared_level(&self, name: StrId) -> Option<&unify::levels::DeclLevel> {
        self.unifier.decl_levels.get(&name)
    }

    /// The sort a `&` field's written type `ty` is, read through the
    /// type-level globals at its head: `@Type`, `@Nat`, `@Row`, `@Effect` or
    /// `@Class`, or `None` for a field instance search or a proof solves.
    pub fn field_sort(&self, ty: Aol<Expr>) -> Option<&'static str> {
        self.sort_of_ast(ty)
    }

    /// The level of type variable `id`, zonked, when it carries one.
    pub fn var_level(&self, id: VarId) -> Option<Type> {
        self.unifier.var_level(id).map(|l| self.unifier.zonk(l))
    }

    /// Whether variable `id` is a size, of kind `@Nat`.
    pub fn is_size_var(&self, id: VarId) -> bool {
        self.unifier.is_nat_var(id)
    }

    /// `ty` with every solved variable replaced, its levels included.
    pub fn zonk(&self, ty: Type) -> Type {
        self.unifier.zonk(ty)
    }

    /// The level constraints of the schemes whose variables `vars` all
    /// covers, each `(lhs, rhs)` for `lhs <= rhs`, zonked.
    pub fn level_constraints_over(&self, vars: &HashSet<VarId>) -> Vec<(Type, Type)> {
        let map: HashMap<VarId, Type> = vars.iter().map(|v| (*v, self.unifier.types.var(*v))).collect();
        self.unifier.scheme_constraints_over(&map).into_iter().map(|(l, r, _)| (self.unifier.zonk(l), self.unifier.zonk(r))).collect()
    }

    /// Every value name visible at the top level of this module (its own and
    /// the imported ones), with its type as a user reads it.
    pub fn visible_values(&self) -> Vec<(&'static str, String)> {
        let mut out: Vec<(&'static str, String)> = self.scopes[0]
            .iter()
            .filter(|(n, _)| !n.as_str().starts_with('@'))
            .map(|(n, t)| (n.as_str(), self.show_decl(*n, *t)))
            .collect();
        out.sort_unstable();
        out
    }

    /// Where the names this module reaches bare are defined, and how it
    /// qualifies each module it reaches. The code a quotation written here spells
    /// resolves through these wherever it is spliced.
    pub fn homes(&self) -> Homes {
        let mut values: HashMap<StrId, StrId> = self.value_module.clone();
        values.extend(self.own_values.iter().map(|(n, _)| (*n, self.module_name)));
        values.retain(|n, _| !n.as_str().starts_with('@'));
        let types = self
            .type_home
            .iter()
            .filter(|(n, _)| !self.hidden_types.contains_key(*n) && !self.alias_types.contains_key(*n))
            .map(|(n, m)| (*n, *m))
            .collect();
        let mut effects = self.effect_home.clone();
        effects.extend(self.own_effects.iter().map(|e| (*e, self.module_name)));
        let mut modules: HashMap<StrId, StrId> = HashMap::from([(self.module_name, self.module_name)]);
        let mut qualifiers: HashMap<StrId, StrId> = HashMap::from([(self.module_name, self.module_name)]);
        for &scope in self.qualified.keys() {
            let module = self.alias_modules.get(&scope).copied().unwrap_or(scope);
            modules.insert(scope, module);
            if scope == module || !qualifiers.contains_key(&module) {
                qualifiers.insert(module, scope);
            }
        }
        let mut units = self.name_units.clone();
        units.extend(self.own_values.iter().map(|(n, _)| (*n, self.unit_name())));
        units.extend(self.own_type_names.iter().map(|n| (*n, self.unit_name())));
        Homes { values, types, effects, modules, qualifiers, units }
    }

    /// The members of a qualified module `name` in scope (`C`, an import), with
    /// their types.
    pub fn qualified_values(&self, module: &str) -> Vec<(String, String)> {
        let Some(members) = self.qualified.get(&StrId::intern(module)) else { return Vec::new() };
        let mut out: Vec<(String, String)> = members
            .iter()
            .filter_map(|(n, ts)| ts.first().map(|t| (n.to_string(), self.show(*t))))
            .collect();
        out.sort_unstable();
        out
    }

    /// The type inferred for expression `e`, as a user reads it, when types were
    /// recorded and `e` was checked.
    /// Where the local that reference `e` names was bound, when its binder
    /// has a span. Recorded only for tools, alongside [`Self::expr_type`].
    pub fn local_definition(&self, e: Aol<Expr>) -> Option<Span> {
        self.local_refs.get(&e).copied()
    }

    /// Remember the binder of local `name` that reference `site` names: the
    /// innermost scope binding it decides, as [`Self::lookup`] does.
    fn note_local_ref(&mut self, name: StrId, site: Aol<Expr>) {
        if self.expr_types.is_none() {
            return;
        }
        let Some(depth) = self.scopes.iter().rposition(|s| s.contains_key(&name)) else {
            return;
        };
        if depth == 0 {
            return;
        }
        if let Some(span) = self.local_sites[depth].get(&name).copied() {
            self.local_refs.insert(site, span);
        }
    }

    /// The type inferred for expression `e`, zonked, when types were recorded
    /// and `e` was checked.
    pub fn expr_ty(&self, e: Aol<Expr>) -> Option<Type> {
        let t = *self.expr_types.as_ref()?.get(&e)?;
        Some(self.unifier.zonk(t))
    }

    /// The type use `site` requires of its instance fields, zonked: the
    /// class applied to the use's types, or a tuple of them for several.
    pub fn ctx_req(&self, site: Aol<Expr>) -> Option<Type> {
        Some(self.unifier.zonk(*self.ctx_reqs.get(&site)?))
    }

    /// The scrutinee type of literal, range, record or sequence pattern
    /// piece `p`, or the record type the `..rest` `p` binds, zonked.
    pub fn literal_pattern_ty(&self, p: Aol<Pattern>) -> Option<Type> {
        Some(self.unifier.zonk(*self.literal_pattern_tys.get(&p)?))
    }

    /// The union a constructor pattern written without its type matches.
    pub fn variant_pattern_union(&self, p: Aol<Pattern>) -> Option<StrId> {
        self.variant_pattern_unions.get(&p).copied()
    }

    /// What handler `e` handles, its instances zonked, when types were
    /// recorded and `e` was checked.
    pub fn handled(&self, e: Aol<Expr>) -> Option<Handled> {
        let h = self.handlers.get(&e)?;
        let effects = h.effects.iter().map(|(n, args)| (*n, self.unifier.zonk(*args))).collect();
        let ops = h.ops.iter().map(|t| t.map(|t| self.unifier.zonk(t))).collect();
        Some(Handled { effects, clauses: h.clauses.clone(), ops })
    }

    pub fn expr_type(&self, e: Aol<Expr>) -> Option<String> {
        let t = *self.expr_types.as_ref()?.get(&e)?;
        Some(self.show(self.unifier.zonk(t)))
    }

    pub fn show(&self, ty: Type) -> String {
        self.unifier.show(ty)
    }

    /// The locals in scope at each expression splice, by the splice's span, each
    /// with its type as source. One site's types share their variable names.
    pub fn splice_locals(&self) -> Vec<(Span, Vec<(String, String)>)> {
        self.splice_locals
            .iter()
            .map(|(span, locals)| {
                let tys: Vec<Type> = locals.iter().map(|(_, t)| *t).collect();
                let shown = self.unifier.show_all(&tys);
                let locals = locals.iter().zip(shown).map(|((n, _), t)| (n.to_string(), t)).collect();
                (*span, locals)
            })
            .collect()
    }

    /// The locals in scope here, innermost first, without the synthetic ones.
    fn locals_in_scope(&self) -> Vec<(StrId, Type)> {
        let mut out: Vec<(StrId, Type)> = Vec::new();
        for scope in self.scopes[1..].iter().rev() {
            let mut names: Vec<(StrId, Type)> = scope.iter().map(|(n, t)| (*n, *t)).collect();
            names.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
            for (name, ty) in names {
                let synthetic = name.as_str().starts_with(['#', '@', '%']);
                if !synthetic && !out.iter().any(|(n, _)| *n == name) {
                    out.push((name, ty));
                }
            }
        }
        out
    }

    /// The declared type of a global `name` in scope, as a user reads it (with any
    /// instance fields). Inferring the name as an expression instead would have to
    /// pick a type for its context, which is exactly what the declaration leaves
    /// open.
    pub(crate) fn show_name(&mut self, name: StrId) -> Option<String> {
        if let Some(sig) = self.global_ctx.get(&name).copied() {
            let (exposed, ctx) = self.scheme_and_ctx(sig);
            if let Some(ctx) = ctx {
                let (fields, exposed) = self.show_with_uses(name, ctx, exposed);
                return Some(format!("&{{{}}} -> {exposed}", fields.join(", ")));
            }
        }
        self.lookup(name).map(|ty| self.show(ty))
    }

    /// How a definition's type reads to a user: its exposed arrow, prefixed with its
    /// `&` fields when it declares some. A printed type never hides the context
    /// a call site has to satisfy, which is the whole point of #213.
    pub fn show_decl(&self, name: StrId, ty: Type) -> String {
        let (mut fields, cond) = self.show_ctx_binder(name);
        let shown = match self.decl_ctx.get(&name) {
            Some(ctx) => {
                let (uses, shown) = self.show_with_uses(name, *ctx, ty);
                fields.extend(uses);
                shown
            }
            None => self.unifier.show_all_named(&[ty], self.sig_names(name)).pop().expect("one rendering"),
        };
        if fields.is_empty() {
            return shown;
        }
        format!("&{{{}{cond}}} -> {shown}", fields.join(", "))
    }

    /// A signature's `if` makes its levels exact: the body may fix none of
    /// them, and needs no constraint the `if` does not entail. The `if` then
    /// goes with the scheme, for each use to meet. See Note [Level parameters].
    fn check_level_if(&mut self, def: &Def, mark: usize) -> Result<()> {
        let Some(sig) = def.sig else { return Ok(()) };
        let Some(cond) = self.ast.level_constraints.get(sig).copied() else { return Ok(()) };
        let at = self.ast.expr_span(cond).or(def.name_span).unwrap_or(Span::at(0));
        let names: HashMap<StrId, Type> = self
            .var_names
            .get(&def.name)
            .into_iter()
            .flatten()
            .filter(|(t, _)| self.level_names.contains(t))
            .map(|(t, n)| (*n, *t))
            .collect();
        let mut hyps = Vec::new();
        self.level_hyps(cond, &names, &mut hyps)?;
        let mut seen: HashMap<VarId, StrId> = HashMap::new();
        let mut named = HashSet::new();
        for (&n, &t) in &names {
            let r = self.unifier.resolve(t);
            let fixed = match self.unifier.types.node(r) {
                TypeNode::Var(id) => seen.insert(id, n).map(|other| format!("equal to `{other}`")),
                _ => Some(format!("at {}", self.unifier.show(r))),
            };
            if let Some(how) = fixed {
                return Err(diag!(
                    Code::TypeMismatch, def.name_span.unwrap_or(at), 0,
                    "the body of `{}` needs the level `{n}` {how}, which its `if` does not allow", def.name;
                    note: "with an `if`, a signature's levels are exactly as general as it states";
                    help: "state it in the `if`, or leave the `if` out to have the levels inferred"
                ));
            }
            self.unifier.vars_with_levels(r, &mut named);
        }
        let nfs: Vec<(crate::typing::unify::levels::LevelNf, crate::typing::unify::levels::LevelNf)> =
            hyps.iter().map(|(l, r)| (self.unifier.normalize_level(*l), self.unifier.normalize_level(*r))).collect();
        let Some(closed) = crate::typing::unify::levels::LevelHyps::new(&nfs) else {
            return Err(diag!(Code::TypeMismatch, at, 0, "the constraints of this `if` cannot all hold"));
        };
        let names_shown = self.sig_names(def.name);
        for c in self.unifier.pending_levels(mark) {
            let mut vars = HashSet::new();
            self.unifier.vars_with_levels(c.lhs, &mut vars);
            self.unifier.vars_with_levels(c.rhs, &mut vars);
            if vars.is_disjoint(&named) {
                continue;
            }
            let (l, r) = (self.unifier.normalize_level(c.lhs), self.unifier.normalize_level(c.rhs));
            if !closed.entails(&l, &r) {
                let shown = self.unifier.show_all_named(&[c.lhs, c.rhs], names_shown);
                return Err(diag!(
                    Code::TypeMismatch, c.span.unwrap_or(at), 0,
                    "the body of `{}` needs `{} <= {}`, which its `if` does not entail", def.name, shown[0], shown[1];
                    note: "with an `if`, a signature's levels are exactly as general as it states";
                    help: "add it to the `if`, or leave the `if` out to have the constraints inferred"
                ));
            }
        }
        for (l, r) in hyps {
            self.unifier.constrain_level(l, r, Some(at));
        }
        Ok(())
    }

    /// The constraints an `if` states, each `(lhs, rhs)` for `lhs <= rhs`:
    /// comparisons of levels joined by `&&`.
    fn level_hyps(&mut self, e: Aol<Expr>, names: &HashMap<StrId, Type>, out: &mut Vec<(Type, Type)>) -> Result<()> {
        let span = self.ast.expr_span(e).unwrap_or(Span::at(0));
        match *self.node(e) {
            Expr::If { cond, then, alt } if matches!(self.node(alt), Expr::Bool(false)) => {
                self.level_hyps(cond, names, out)?;
                self.level_hyps(then, names, out)
            }
            Expr::BinOp { op, lhs, rhs } if matches!(op.as_str(), "<" | "<=" | ">" | ">=" | "==") => {
                if op.as_str() == ">=" && matches!(self.node(rhs), Expr::Int(0)) {
                    return Err(dependent_only(Some(span), "a level that may be 0 (a universe of propositions)"));
                }
                let (a, b) = (self.level_of_ast(lhs, names)?, self.level_of_ast(rhs, names)?);
                let one_more = |c: &mut Self, t: Type| c.unifier.types.add(TypeNode::LevelAdd(t, 1));
                match op.as_str() {
                    "<" => out.push((one_more(self, a), b)),
                    "<=" => out.push((a, b)),
                    ">" => out.push((one_more(self, b), a)),
                    ">=" => out.push((b, a)),
                    _ => {
                        out.push((a, b));
                        out.push((b, a));
                    }
                }
                Ok(())
            }
            _ => Err(diag!(
                Code::TypeMismatch, span, 0,
                "a level constraint compares levels with `<`, `<=`, `>`, `>=` or `==`, joined by `&&`"
            )),
        }
    }

    /// The names `name`'s signature gives its variables.
    pub fn sig_names(&self, name: StrId) -> HashMap<VarId, String> {
        let mut out = HashMap::new();
        for (t, n) in self.var_names.get(&name).into_iter().flatten() {
            if let TypeNode::Var(id) = self.unifier.types.node(self.unifier.resolve(*t)) {
                out.insert(id, n.to_string());
            }
        }
        out
    }

    /// The fields `u: @l, t: @Type u, ...` of `name`'s `&` that unification
    /// solves, as its signature writes them, its levels first, and the ` if ...`
    /// that constrains the levels, if any.
    fn show_ctx_binder(&self, name: StrId) -> (Vec<String>, String) {
        let Some(&sig) = self.ctx_sigs.get(&name) else { return (Vec::new(), String::new()) };
        let levels = self.ast.level_params.get(sig).map_or(&[][..], |fs| self.ast.slice(*fs));
        let shown: Vec<String> = levels
            .iter()
            .copied()
            .chain(self.sort_fields(sig))
            .map(|f| format!("{}: {}", f.name, self.ast.ty_source(f.ty).unwrap_or_default()))
            .collect();
        let cond = self.ast.level_constraints.get(sig).and_then(|e| self.ast.level_constraint_source(*e, 0));
        (shown, cond.map_or(String::new(), |c| format!(" if {c}")))
    }

    /// `d: IOrd a, s: ISub a` and `a -> a`: the context `ctx` split into the
    /// instance fields `name`'s signature declares, and `exposed`.
    fn show_with_uses(&self, name: StrId, ctx: Type, exposed: Type) -> (Vec<String>, String) {
        let sig = self.global_ctx.get(&name).copied();
        let fields: Vec<StrId> = sig.map(|s| self.use_fields(s).iter().map(|f| f.name).collect()).unwrap_or_default();
        let z = self.unifier.zonk(ctx);
        let mut parts: Vec<Type> = match self.unifier.types.node(z) {
            TypeNode::Tuple(items) if fields.len() > 1 => self.unifier.types.items(items).to_vec(),
            _ => vec![z],
        };
        let n = parts.len();
        parts.push(exposed);
        let shown = self.unifier.show_all_named(&parts, self.sig_names(name));
        let named: Vec<String> = (0..n)
            .map(|i| match fields.get(i) {
                Some(f) => format!("{f}: {}", shown[i]),
                None => format!("d{i}: {}", shown[i]),
            })
            .collect();
        (named, shown[n].clone())
    }

    fn bind(&mut self, name: StrId, ty: Type) {
        self.scopes
            .last_mut()
            .expect("a scope is always open")
            .insert(name, ty);
    }

    /// Bind a local (lambda, `let`, pattern, or handler binder). A module's own
    /// globals cannot be shadowed, so `\c => c` inside a module that defines `c`
    /// is an error rather than a silent rebinding. Imported names may still be
    /// shadowed: a library adding a name must not break its importers.
    fn bind_local(&mut self, name: StrId, ty: Type) -> Result<()> {
        self.bind_local_at(name, ty, None)
    }

    /// Bind a local, remembering where its binder stands so a reference can
    /// lead back to it (the editor's go-to-definition).
    fn bind_local_at(&mut self, name: StrId, ty: Type, site: Option<Span>) -> Result<()> {
        let sites = self.local_sites.last_mut().expect("the global scope");
        match site {
            Some(span) => sites.insert(name, span),
            None => sites.remove(&name),
        };
        debug_assert!(self.scopes.len() > 1, "a local binder outside any local scope");
        if self.local_defs.contains(&name) {
            return Err(diag!(
                Code::ShadowedGlobal, Span::at(0), 0,
                "`{name}` shadows the global `{name}` of module `{}`", self.module_name;
                note: "a module's globals cannot be rebound locally";
                help: "rename the local `{name}`"
            ));
        }
        self.bind(name, ty);
        Ok(())
    }

    /// `(a -> a -> a) -> (a -> a -> a) -> a -> x -> rest`: a tensor kernel's
    /// `add`, `mul`, `zero`, then its first tensor operand.
    fn kernel_type(&self, a: Type, x: Type, rest: Type) -> Type {
        let types = &self.unifier.types;
        let op = types.arrow(a, types.arrow(a, a));
        types.arrow(op, types.arrow(op, types.arrow(a, types.arrow(x, rest))))
    }

    fn lookup(&self, name: StrId) -> Option<Type> {
        self.scopes.iter().rev().find_map(|s| s.get(&name).cloned())
    }

    fn enter_scope(&mut self) {
        self.scopes.push(HashMap::new());
        self.local_sites.push(HashMap::new());
    }

    fn leave_scope(&mut self) {
        self.scopes.pop();
        self.local_sites.pop();
        debug_assert!(!self.scopes.is_empty(), "popped the global scope");
    }
}

// ## Built-in types

impl<'a> Checker<'a> {
    fn install_builtins(&mut self) {
        // Most builtins are declared in CORE with `@extern "ares"`. These stay here
        // because their types have no surface syntax.
        let int = self.unifier.types.con(ty::INT);

        // The sized-tensor PRIMITIVES. `@`-sigil marks them as compiler intrinsics
        // (like `@Int64`), the minimal set the runtime provides; every nice name
        // (`index`, `length`, `dot`, `matmul`, `transpose`, `concat`) is a `library/LA`
        // function built from these plus instance fields, not a builtin.
        //
        // The sized-tensor primitives. `@Tensor n T` and `Vec T` share the runtime vector
        // rep but are DISTINCT types, so these carry their own tensor-typed
        // signatures (a `@vec_*` binding is typed for `Vec`, not `@Tensor n a`).
        //
        // `@tensor_index : @Tensor n a -> Int -> a` (modular read). `.[..]` desugars to the
        // `@IIndex` interface (its tensor instance in `library/LA` calls
        // `@tensor_index`); a custom container provides its own instance.
        {
            let a = self.unifier.fresh_generic();
            let n = self.unifier.fresh_generic_nat();
            let vn = tensor_type(&self.unifier.types, n, a);
            let t = self.unifier.types.arrow(vn, self.unifier.types.arrow(int, a));
        self.bind(StrId::intern("@tensor_index"), t);
        }
        // `@tensor_length : @Tensor n a -> Int` (runtime size, untied to `n`: no dependent values).
        {
            let a = self.unifier.fresh_generic();
            let n = self.unifier.fresh_generic_nat();
            let vn = tensor_type(&self.unifier.types, n, a);
            let t = self.unifier.types.arrow(vn, int);
        self.bind(StrId::intern("@tensor_length"), t);
        }
        // `@tensor_create : @Tensor n x -> (Int -> a) -> @Tensor n a`: build a tensor the SAME SIZE as a
        // template from an index function (sound: result size = template size). The
        // constructing primitive that lets `transpose`/`matmul` be library code.
        {
            let x = self.unifier.fresh_generic();
            let a = self.unifier.fresh_generic();
            let n = self.unifier.fresh_generic_nat();
            let template = tensor_type(&self.unifier.types, n, x);
            let idx_fn = self.unifier.types.arrow(int, a);
            let result = tensor_type(&self.unifier.types, n, a);
            self.bind(StrId::intern("@tensor_create"),
                self.unifier.types.arrow(template, self.unifier.types.arrow(idx_fn, result)),
            );
        }
        // `@tensor_concat : @Tensor n a -> @Tensor m a -> @Tensor (n + m) a`: the size-CHANGING join (which `@tensor_create`,
        // being size-preserving, cannot express), so it is a primitive.
        {
            let a = self.unifier.fresh_generic();
            let n = self.unifier.fresh_generic_nat();
            let m = self.unifier.fresh_generic_nat();
            let tn = tensor_type(&self.unifier.types, n, a);
            let tm = tensor_type(&self.unifier.types, m, a);
            let tnm = tensor_type(&self.unifier.types, self.unifier.types.add(TypeNode::NatAdd(n, m)), a);
            let t = self.unifier.types.arrow(tn, self.unifier.types.arrow(tm, tnm));
        self.bind(StrId::intern("@tensor_concat"), t);
        }
        // `@tensor_transpose : @Tensor m (@Tensor n a) -> @Tensor n (@Tensor m a)`: an O(1) VIEW (swap axes/strides),
        // so `LA.transpose` copies nothing.
        {
            let a = self.unifier.fresh_generic();
            let m = self.unifier.fresh_generic_nat();
            let n = self.unifier.fresh_generic_nat();
            let mn = tensor_type(&self.unifier.types, m, tensor_type(&self.unifier.types, n, a));
            let nm = tensor_type(&self.unifier.types, n, tensor_type(&self.unifier.types, m, a));
            let t = self.unifier.types.arrow(mn, nm);
        self.bind(StrId::intern("@tensor_transpose"), t);
        }
        // `@tensor_slice : @Tensor n a -> Int -> Int -> @Tensor k a`: an O(1) VIEW over `[lo, hi)` of
        // the leading axis. The result size `k` is a runtime value, so it is a fresh
        // nat (not `hi - lo`, which are runtime Ints); indexing it is modular/total, so
        // an unknown static size is consistent with the rest of the tensor design.
        {
            let a = self.unifier.fresh_generic();
            let n = self.unifier.fresh_generic_nat();
            let k = self.unifier.fresh_generic_nat();
            let src = tensor_type(&self.unifier.types, n, a);
            let out = tensor_type(&self.unifier.types, k, a);
            self.bind(StrId::intern("@tensor_slice"),
                self.unifier.types.arrow(src, self.unifier.types.arrow(int, self.unifier.types.arrow(int, out))),
            );
        }
        // The coarse kernels `LA.dot`/`LA.matmul` call, with the element arithmetic
        // passed as plain functions (the instance methods):
        // `@tensor_dot : (a -> a -> a) -> (a -> a -> a) -> a -> @Tensor n a -> @Tensor n a -> a` and
        // `@tensor_matmul : (a -> a -> a) -> (a -> a -> a) -> a -> @Tensor m (@Tensor k a) -> @Tensor k (@Tensor n a) -> @Tensor m (@Tensor n a)`.
        {
            let a = self.unifier.fresh_generic();
            let n = self.unifier.fresh_generic_nat();
            let x = tensor_type(&self.unifier.types, n, a);
            let y = tensor_type(&self.unifier.types, n, a);
            let t = self.kernel_type(a, x, self.unifier.types.arrow(y, a));
            self.bind(StrId::intern("@tensor_dot"), t);
        }
        {
            let a = self.unifier.fresh_generic();
            let (m, k, n) = (
                self.unifier.fresh_generic_nat(),
                self.unifier.fresh_generic_nat(),
                self.unifier.fresh_generic_nat(),
            );
            let types = &self.unifier.types;
            let x = tensor_type(types, m, tensor_type(types, k, a));
            let y = tensor_type(types, k, tensor_type(types, n, a));
            let out = tensor_type(types, m, tensor_type(types, n, a));
            let t = self.kernel_type(a, x, self.unifier.types.arrow(y, out));
            self.bind(StrId::intern("@tensor_matmul"), t);
        }
    }
}

// ## Dependency analysis

/// A module names `name` twice. Types and values share one namespace, so a
/// type and a value (`across`) collide like two values do.
fn defined_twice(name: StrId, module: StrId, at: Span, first: Option<Span>, across: bool) -> Diagnostic {
    let mut d = diag!(
        Code::DuplicateSymbol, at, 0,
        "`{name}` is defined twice in module `{module}`";
        help: "rename one of them"
    );
    if across {
        d = d.with_note("types and values share one namespace: a type is a global of type `@Type`");
    }
    match first {
        Some(first) => d.with_label(first, "also defined here"),
        None => d,
    }
}

struct Def {
    name: StrId,
    name_span: Option<Span>,
    sig: Option<Aol<Expr>>,
    /// Whether the signature declares an instance field, so the definition
    /// takes a context parameter (see `ctx_fields`).
    ctx: bool,
    body: Aol<Expr>,
}

/// Build the reference graph over globals: `graph[i]` lists the definitions that
/// definition `i` refers to.
fn dependency_graph(
    ast: &Ast,
    defs: &[Def],
    index: &HashMap<StrId, usize>,
) -> Vec<Vec<usize>> {
    defs.iter()
        .map(|def| {
            let mut out = Vec::new();
            let mut bound = Vec::new();
            free_globals(ast, def.body, index, &mut bound, &mut out);
            out.sort_unstable();
            out.dedup();
            out
        })
        .collect()
}

/// Collect the indices of global definitions referenced by `e`, skipping any
/// reference that a local binder in `bound` shadows.
fn free_globals(
    ast: &Ast,
    e: Aol<Expr>,
    globals: &HashMap<StrId, usize>,
    bound: &mut Vec<StrId>,
    out: &mut Vec<usize>,
) {
    match ast.expr(e) {
        Expr::Var { module: None, name } => {
            if !bound.contains(name) {
                if let Some(&idx) = globals.get(name) {
                    out.push(idx);
                }
            }
        }
        Expr::Int(_)
        | Expr::Real(_)
        | Expr::Str(_)
        | Expr::Bool(_)
        | Expr::Unit
        | Expr::Var { .. }
        | Expr::Extern { .. }
        | Expr::Builtin => {}

        Expr::App(f, x) => {
            free_globals(ast, *f, globals, bound, out);
            free_globals(ast, *x, globals, bound, out);
        }
        Expr::BinOp { lhs, rhs, .. } => {
            free_globals(ast, *lhs, globals, bound, out);
            free_globals(ast, *rhs, globals, bound, out);
        }
        Expr::Interp { default, target, .. } => {
            free_globals(ast, *default, globals, bound, out);
            free_globals(ast, *target, globals, bound, out);
        }
        Expr::UnOp { operand, .. } | Expr::Splice(operand) => free_globals(ast, *operand, globals, bound, out),
        Expr::Tuple(items) | Expr::List(items) => ast
            .slice(*items)
            .iter()
            .for_each(|e| free_globals(ast, *e, globals, bound, out)),
        Expr::Range { lo, hi } => {
            free_globals(ast, *lo, globals, bound, out);
            if let Some(hi) = hi {
                free_globals(ast, *hi, globals, bound, out);
            }
        }
        Expr::Array { size } => free_globals(ast, *size, globals, bound, out),
        Expr::Slice { recv, slots } => {
            free_globals(ast, *recv, globals, bound, out);
            for s in ast.slice(*slots).iter() {
                match s {
                    SliceSlot::Index(x) => free_globals(ast, *x, globals, bound, out),
                    SliceSlot::Range(lo, hi) => {
                        free_globals(ast, *lo, globals, bound, out);
                        free_globals(ast, *hi, globals, bound, out);
                    }
                    SliceSlot::Full => {}
                }
            }
        }
        Expr::Field { record, .. } => free_globals(ast, *record, globals, bound, out),
        Expr::StructLit { fields, spread, .. } => {
            free_globals_field_inits(ast, ast.slice(*fields), globals, bound, out);
            if let Some(s) = spread {
                free_globals(ast, *s, globals, bound, out);
            }
        }
        Expr::Record {
            fields,
            extend,
            update,
        } => {
            free_globals_field_inits(ast, ast.slice(*fields), globals, bound, out);
            for base in extend.iter().chain(update.iter()) {
                free_globals(ast, *base, globals, bound, out);
            }
        }
        Expr::Variant { fields, .. } => free_globals_field_inits(ast, ast.slice(*fields), globals, bound, out),

        Expr::Let { binding, body } => {
            let mark = bound.len();
            let mut metas = Vec::new();
            collect_pattern_binders(ast, binding.pat, bound, &mut metas);
            free_globals_meta_patterns(ast, metas, globals, out);
            free_globals(ast, binding.value, globals, bound, out);
            free_globals(ast, *body, globals, bound, out);
            bound.truncate(mark);
        }
        Expr::If { cond, then, alt } => {
            free_globals(ast, *cond, globals, bound, out);
            free_globals(ast, *then, globals, bound, out);
            free_globals(ast, *alt, globals, bound, out);
        }
        Expr::Match { scrut, arms, .. } => {
            free_globals(ast, *scrut, globals, bound, out);
            for arm in ast.slice(*arms).iter() {
                let mark = bound.len();
                let mut metas = Vec::new();
                for pat in ast.slice(arm.patterns).iter() {
                    collect_pattern_binders(ast, *pat, bound, &mut metas);
                }
                free_globals_meta_patterns(ast, metas, globals, out);
                if let Some(g) = arm.guard {
                    free_globals(ast, g, globals, bound, out);
                }
                free_globals(ast, arm.body, globals, bound, out);
                bound.truncate(mark);
            }
        }
        Expr::Lambda { params, body } => {
            let mark = bound.len();
            let mut metas = Vec::new();
            for p in ast.slice(*params).iter() {
                collect_pattern_binders(ast, p.pat, bound, &mut metas);
            }
            free_globals_meta_patterns(ast, metas, globals, out);
            free_globals(ast, *body, globals, bound, out);
            bound.truncate(mark);
        }
        Expr::Handle { body, handler } => {
            free_globals(ast, *body, globals, bound, out);
            if let Some(h) = handler {
                for clause in ast.slice(h.clauses).iter() {
                    let mark = bound.len();
                    bound.push(clause.arg);
                    bound.push(h.continuation);
                    free_globals(ast, clause.body, globals, bound, out);
                    bound.truncate(mark);
                }
                if let Some((name, value_body)) = &h.value {
                    let mark = bound.len();
                    bound.push(*name);
                    free_globals(ast, *value_body, globals, bound, out);
                    bound.truncate(mark);
                }
            }
        }
        Expr::CtxArg(inits) => {
            for init in ast.slice(*inits) {
                let (FieldInit::Named { value, .. } | FieldInit::Positional(value)) = init;
                free_globals(ast, *value, globals, bound, out);
            }
        }
        Expr::Ascribe { expr, .. } => free_globals(ast, *expr, globals, bound, out),
        Expr::Arrow { .. } | Expr::RecordType { .. } => {}
    }
}

fn free_globals_field_inits(
    ast: &Ast,
    fields: &[FieldInit],
    globals: &HashMap<StrId, usize>,
    bound: &mut Vec<StrId>,
    out: &mut Vec<usize>,
) {
    for f in fields {
        match f {
            FieldInit::Named { value, .. } => free_globals(ast, *value, globals, bound, out),
            FieldInit::Positional(v) => free_globals(ast, *v, globals, bound, out),
        }
    }
}

/// The globals the `!X` patterns' operands use. An operand runs at compile
/// time, so it sees globals only, never a local in scope where it is written.
fn free_globals_meta_patterns(
    ast: &Ast,
    metas: Vec<Aol<Expr>>,
    globals: &HashMap<StrId, usize>,
    out: &mut Vec<usize>,
) {
    for e in metas {
        free_globals(ast, e, globals, &mut Vec::new(), out);
    }
}

/// Push every name a pattern binds onto `bound`, and the operand of every
/// `!X` in it onto `metas`.
fn collect_pattern_binders(ast: &Ast, pat: Aol<Pattern>, bound: &mut Vec<StrId>, metas: &mut Vec<Aol<Expr>>) {
    match ast.pat(pat) {
        Pattern::MetaE(e) => metas.push(*e),
        Pattern::Var(name) => bound.push(*name),
        Pattern::List(elems) => ast
            .slice(*elems)
            .iter()
            .for_each(|p| collect_pattern_binders(ast, *p, bound, metas)),
        Pattern::Concat { pre, mid, suf } => {
            ast.slice(*pre)
                .iter()
                .chain(mid.iter())
                .chain(ast.slice(*suf).iter())
                .for_each(|p| collect_pattern_binders(ast, *p, bound, metas));
        }
        Pattern::Tuple(pats) => ast
            .slice(*pats)
            .iter()
            .for_each(|p| collect_pattern_binders(ast, *p, bound, metas)),
        Pattern::Struct { fields, .. } | Pattern::Variant { fields, .. } => {
            for f in ast.slice(*fields).iter() {
                match f {
                    FieldPat::Named { pat, .. } => collect_pattern_binders(ast, *pat, bound, metas),
                    FieldPat::Positional(pat) => collect_pattern_binders(ast, *pat, bound, metas),
                    FieldPat::Shorthand(name) => bound.push(*name),
                }
            }
        }
        Pattern::Record { fields, rest } => {
            for f in ast.slice(*fields).iter() {
                match f {
                    FieldPat::Named { pat, .. } => collect_pattern_binders(ast, *pat, bound, metas),
                    FieldPat::Positional(pat) => collect_pattern_binders(ast, *pat, bound, metas),
                    FieldPat::Shorthand(name) => bound.push(*name),
                }
            }
            if let Some(r) = rest {
                collect_pattern_binders(ast, *r, bound, metas);
            }
        }
        Pattern::Range { .. }
        | Pattern::Wild
        | Pattern::Int(_)
        | Pattern::Real(_)
        | Pattern::Str(_) => {}
    }
}

/// The most hole fits listed (and offered as fixes).
const MAX_HOLE_FITS: usize = 6;

/// Whether a diagnostic is a consequence of an earlier failure: it talks about a
/// value whose type is the error type, which only a recovered error introduces.
fn mentions_error_type(d: &Diagnostic) -> bool {
    let e = crate::typing::types::ERROR_CON;
    d.frames().iter().any(|f| f.msg.contains(e))
        || d.labels().iter().any(|l| l.msg.contains(e))
        || d.notes().iter().any(|n| n.contains(e))
}

/// A level constraint that cannot hold: a type too large for the universe
/// it stands in.
fn universe_error(span: Span, lhs: &str, rhs: &str) -> Diagnostic {
    diag!(
        Code::TypeMismatch, span, 0,
        "universe inconsistency: a type at level {lhs} stands where level {rhs} is expected";
        note: "`@Type n` is a type at level `n + 1`, and a universe holds only the types below it"
    )
}
