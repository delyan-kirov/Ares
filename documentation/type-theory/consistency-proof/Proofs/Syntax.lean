/-!
# Syntax

The kernel's terms (`crates/kernel/src/term.rs`), with de Bruijn indices.

Differences from the Rust, all because the rules here are declarative:

* Levels are closed numbers. The kernel's level expressions, with `max`,
  `imax` and parameters, are `Proofs/Levels.lean`: a level-polymorphic
  derivation stands for its closed instances (see `consistent_poly`).
* A lambda carries its domain. The kernel's `Lam` omits it because a lambda is
  only ever checked against a known Pi type, whose domain this is.
* A class `@qin a` carries its quotient's carrier and relation, as Lean's
  `Quot.mk` does; the kernel's is checked against a known quotient type.
* A global of an inductive declaration is used applied to all its arguments:
  the kernel's partial application is a lambda (`inductive::curry`), so it is
  the eta-expansion of a full one.
* A declaration is a mutual block (Rule [Data-Mutual]): the signature's
  entry `k` is the block, and a global names its member, where the kernel
  numbers each member's type former and records the block in its `DataDecl`.
  A recursor carries its motives' levels, one per member (`Glob.elim k i ms`),
  where the kernel's are level parameters instantiated at the use.
* A recursive field is `(b₁: B₁) -> ... -> (bₙ: Bₙ) -> D params ys`, a whole
  field when `n = 0` (Rule [Positivity-Branching]), as the kernel's
  `recursive_field` reads it. Its induction hypothesis into a proposition,
  when `n > 0`, is `irr` in Data-Iota where the kernel builds a lambda; the
  two are convertible by Proof-Irrelevance.
* A nested occurrence `I Ds` is a member of its block (Rule [Data-Nested]),
  keyed by `I` and `Ds` (`Decl.nest`), with `I`'s constructors at `Ds`, and a
  recursive field of it carries that key, so that its type is `I Ds`. The
  model asks more of it than the kernel (`NestWith`): `I` is at the block's
  universe; the members `Ds` mention are declared, without indices, at their
  own uniform parameters; each field's type is `I`'s with `Ds` substituted as
  written, where the kernel normalises it; and Data-Eq-Projection is not read
  at a field whose type is a nested occurrence, since the label of a type
  in the set model cannot record `I`'s code at `Ds`.
* A constructor's later fields and its result do not mention a recursive
  field (`Ctor.recursiveUnused`), which every declaration here must satisfy.
  The kernel does not require it, nor does Lean: the model covers fewer
  declarations than the kernel accepts, a gap in coverage and not in
  soundness.

Proofs follow the kernel: every term checked against a proposition elaborates
to `irr`, the kernel's `Irrelevant` (see Rule [Proof-Witness]).
-/

/-- A global an inductive declaration introduces; `k` numbers the declaration
in the signature, a mutual block, and `i` the member of the block. -/
inductive Glob where
  /-- The type former of member `i`. -/
  | data (k i : Nat)
  /-- Constructor `c` of member `i`. -/
  | ctor (k i c : Nat)
  /-- The recursor of member `i`, with member `j`'s motive in
  `@Type (ms.getD j 0)`. -/
  | elim (k i : Nat) (ms : List Nat)
  deriving DecidableEq

/-- The declaration a global belongs to. -/
def Glob.decl : Glob → Nat
  | data k _ => k
  | ctor k _ _ => k
  | elim k _ _ => k

inductive Tm where
  | var (i : Nat)
  /-- `@Type l`; `@Type 0` is the propositions. -/
  | sort (l : Nat)
  /-- `(x : A) -> B`, with `A : @Type l` and `B : @Type l'`. -/
  | pi (l l' : Nat) (A B : Tm)
  | lam (A t : Tm)
  | app (f a : Tm)
  /-- `let x : A = v in t`. -/
  | letIn (A v t : Tm)
  /-- `(x : A) * B`, with `A : @Type l` and `B : @Type l'`. -/
  | sigma (l l' : Nat) (A B : Tm)
  | pair (a b : Tm)
  | fst (p : Tm)
  | snd (p : Tm)
  | top
  | tt
  | bot
  /-- `@absurd A p`, with `p : @Bottom`. -/
  | absurd (A p : Tm)
  /-- `a ~ b` at type `A`, where `A : @Type l`. -/
  | eq (l : Nat) (A a b : Tm)
  /-- `@cast A B e t`. -/
  | cast (A B e t : Tm)
  /-- A proof, whose value is irrelevant. -/
  | irr
  /-- A global, applied to its arguments with `app`. -/
  | glob (g : Glob)
  /-- `@Quot A R`, with `A : @Type l`. -/
  | quot (l : Nat) (A R : Tm)
  /-- `@qin a`, the class of `a` in `@Quot A R`. -/
  | qin (A R a : Tm)
  /-- `@qelim P f q`, with the motive `P` into `@Type m`; the proof that `f`
  respects the relation is erased, as in the kernel. -/
  | qelim (m : Nat) (P f q : Tm)
  deriving Inhabited

namespace Tm

/-- A renaming, lifted under a binder. -/
def up (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

def rename (ξ : Nat → Nat) : Tm → Tm
  | var i => var (ξ i)
  | sort l => sort l
  | pi l l' A B => pi l l' (rename ξ A) (rename (up ξ) B)
  | lam A t => lam (rename ξ A) (rename (up ξ) t)
  | app f a => app (rename ξ f) (rename ξ a)
  | letIn A v t => letIn (rename ξ A) (rename ξ v) (rename (up ξ) t)
  | sigma l l' A B => sigma l l' (rename ξ A) (rename (up ξ) B)
  | pair a b => pair (rename ξ a) (rename ξ b)
  | fst p => fst (rename ξ p)
  | snd p => snd (rename ξ p)
  | top => top
  | tt => tt
  | bot => bot
  | absurd A p => absurd (rename ξ A) (rename ξ p)
  | eq l A a b => eq l (rename ξ A) (rename ξ a) (rename ξ b)
  | cast A B e t => cast (rename ξ A) (rename ξ B) (rename ξ e) (rename ξ t)
  | irr => irr
  | glob g => glob g
  | quot l A R => quot l (rename ξ A) (rename ξ R)
  | qin A R a => qin (rename ξ A) (rename ξ R) (rename ξ a)
  | qelim m P f q => qelim m (rename ξ P) (rename ξ f) (rename ξ q)

/-- A term in one more variable. -/
def shift (t : Tm) : Tm := rename Nat.succ t

/-- A substitution, lifted under a binder. -/
def upS (σ : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | n + 1 => shift (σ n)

def subst (σ : Nat → Tm) : Tm → Tm
  | var i => σ i
  | sort l => sort l
  | pi l l' A B => pi l l' (subst σ A) (subst (upS σ) B)
  | lam A t => lam (subst σ A) (subst (upS σ) t)
  | app f a => app (subst σ f) (subst σ a)
  | letIn A v t => letIn (subst σ A) (subst σ v) (subst (upS σ) t)
  | sigma l l' A B => sigma l l' (subst σ A) (subst (upS σ) B)
  | pair a b => pair (subst σ a) (subst σ b)
  | fst p => fst (subst σ p)
  | snd p => snd (subst σ p)
  | top => top
  | tt => tt
  | bot => bot
  | absurd A p => absurd (subst σ A) (subst σ p)
  | eq l A a b => eq l (subst σ A) (subst σ a) (subst σ b)
  | cast A B e t => cast (subst σ A) (subst σ B) (subst σ e) (subst σ t)
  | irr => irr
  | glob g => glob g
  | quot l A R => quot l (subst σ A) (subst σ R)
  | qin A R a => qin (subst σ A) (subst σ R) (subst σ a)
  | qelim m P f q => qelim m (subst σ P) (subst σ f) (subst σ q)

/-- `a` for variable 0, the rest moved down. -/
def single (a : Tm) : Nat → Tm
  | 0 => a
  | n + 1 => var n

/-- `B[x := a]`. -/
def inst (B a : Tm) : Tm := subst (single a) B

/-- Variable 0 replaced by `t`, whose own variables are those of the binder's
scope: `B[x := t]` without leaving the binder. -/
def under (t : Tm) : Nat → Tm
  | 0 => t
  | n + 1 => var (n + 1)

/-- `P -> Q` for propositions. -/
def imp (P Q : Tm) : Tm := pi 0 0 P (shift Q)

/-- `P * Q` for propositions. -/
def and (P Q : Tm) : Tm := sigma 0 0 P (shift Q)

/-- The sort of `(x : A) -> B`. -/
def imax (l l' : Nat) : Nat := if l' = 0 then 0 else max l l'

/-- What Eq-Univ-Neq compares: the former of a type and its levels. -/
inductive Head where
  | sort (l : Nat)
  | pi (l l' : Nat)
  | sigma (l l' : Nat)
  | quot (l : Nat)
  deriving DecidableEq

/-- The head of a relevant type, when it has one. -/
def head : Tm → Option Head
  | sort l => some (.sort l)
  | pi l l' _ _ => if l' = 0 then none else some (.pi l l')
  | sigma l l' _ _ => if l = 0 ∧ l' = 0 then none else some (.sigma l l')
  | quot l _ _ => some (.quot l)
  | _ => none

/-! ## Applications, telescopes and scope -/

/-- `f` applied to each argument in turn. -/
def apps (f : Tm) (ts : List Tm) : Tm := ts.foldl app f

/-- A telescope entry, written over the terms before it (outermost first),
instantiated with them; a variable past them is a proof. -/
def substL (ts : List Tm) (A : Tm) : Tm := subst (fun i => ts.reverse[i]?.getD irr) A

/-- `c` more variables inserted at index `c'`: `B` moved under `c` new
binders that sit outside its first `c'` variables. -/
def liftAt (c' c : Nat) (n : Nat) : Nat := if n < c' then n else n + c

def lift (c' c : Nat) (t : Tm) : Tm := rename (liftAt c' c) t

/-- Variable `i` occurs in `t`. -/
def occurs : Nat → Tm → Bool
  | i, var j => i == j
  | _, sort _ => false
  | i, pi _ _ A B => occurs i A || occurs (i + 1) B
  | i, lam A t => occurs i A || occurs (i + 1) t
  | i, app f a => occurs i f || occurs i a
  | i, letIn A v t => occurs i A || occurs i v || occurs (i + 1) t
  | i, sigma _ _ A B => occurs i A || occurs (i + 1) B
  | i, pair a b => occurs i a || occurs i b
  | i, fst p => occurs i p
  | i, snd p => occurs i p
  | _, top => false
  | _, tt => false
  | _, bot => false
  | i, absurd A p => occurs i A || occurs i p
  | i, eq _ A a b => occurs i A || occurs i a || occurs i b
  | i, cast A B e t => occurs i A || occurs i B || occurs i e || occurs i t
  | _, irr => false
  | _, glob _ => false
  | i, quot _ A R => occurs i A || occurs i R
  | i, qin A R a => occurs i A || occurs i R || occurs i a
  | i, qelim _ P f q => occurs i P || occurs i f || occurs i q

/-- Every global `t` names belongs to a declaration before `k`. -/
def globsBelow (k : Nat) : Tm → Prop
  | var _ => True
  | sort _ => True
  | pi _ _ A B => globsBelow k A ∧ globsBelow k B
  | lam A t => globsBelow k A ∧ globsBelow k t
  | app f a => globsBelow k f ∧ globsBelow k a
  | letIn A v t => globsBelow k A ∧ globsBelow k v ∧ globsBelow k t
  | sigma _ _ A B => globsBelow k A ∧ globsBelow k B
  | pair a b => globsBelow k a ∧ globsBelow k b
  | fst p => globsBelow k p
  | snd p => globsBelow k p
  | top => True
  | tt => True
  | bot => True
  | absurd A p => globsBelow k A ∧ globsBelow k p
  | eq _ A a b => globsBelow k A ∧ globsBelow k a ∧ globsBelow k b
  | cast A B e t => globsBelow k A ∧ globsBelow k B ∧ globsBelow k e ∧ globsBelow k t
  | irr => True
  | glob g => g.decl < k
  | quot _ A R => globsBelow k A ∧ globsBelow k R
  | qin A R a => globsBelow k A ∧ globsBelow k R ∧ globsBelow k a
  | qelim _ P f q => globsBelow k P ∧ globsBelow k f ∧ globsBelow k q

/-- The inductive type at the head of an application. -/
def dataHead : Tm → Option Nat
  | glob (.data k _) => some k
  | app f _ => dataHead f
  | _ => none

end Tm

/-! ## Telescopes -/

section Telescopes

open Tm
/-- The sort of `pis Δ B` when `B : @Type l`. -/
def pisSort : List (Tm × Nat) → Nat → Nat
  | [], l => l
  | (_, l) :: Δ, l' => imax l (pisSort Δ l')

/-- `(x₁ : A₁) -> ... -> B`, with `B : @Type l`. -/
def pis : List (Tm × Nat) → Tm → Nat → Tm
  | [], B, _ => B
  | (A, l) :: Δ, B, l' => pi l (pisSort Δ l') A (pis Δ B l')

/-- `(x₁ : A₁) => ... => t`. -/
def lams : List (Tm × Nat) → Tm → Tm
  | [], t => t
  | (A, _) :: Δ, t => lam A (lams Δ t)

/-- A renaming, lifted under `i` binders. -/
def upN : Nat → (Nat → Nat) → Nat → Nat
  | 0, ξ => ξ
  | i + 1, ξ => up (upN i ξ)

/-- A substitution, lifted under `i` binders. -/
def upSN : Nat → (Nat → Tm) → Nat → Tm
  | 0, σ => σ
  | i + 1, σ => upS (upSN i σ)

/-- A telescope from entry `i` on, each entry renamed under the entries
before it. -/
def renameTele (ξ : Nat → Nat) : Nat → List (Tm × Nat) → List (Tm × Nat)
  | _, [] => []
  | i, (A, l) :: Δ => (rename (upN i ξ) A, l) :: renameTele ξ (i + 1) Δ

/-- `substL` under `i` more binders. -/
def substLUnder (i : Nat) (ts : List Tm) (A : Tm) : Tm :=
  subst (upSN i fun n => ts.reverse[n]?.getD irr) A

/-- A telescope from entry `i` on, each entry substituted by `substLUnder`. -/
def substTele (ts : List Tm) : Nat → List (Tm × Nat) → List (Tm × Nat)
  | _, [] => []
  | i, (A, l) :: Δ => (substLUnder i ts A, l) :: substTele ts (i + 1) Δ

/-- `t` under `n` more binders. -/
def shiftN : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => shift (shiftN n t)

theorem renameTele_length (ξ : Nat → Nat) : (i : Nat) → (Δ : List (Tm × Nat)) →
    (renameTele ξ i Δ).length = Δ.length
  | _, [] => rfl
  | i, _ :: Δ => congrArg (· + 1) (renameTele_length ξ (i + 1) Δ)

theorem substTele_length (ts : List Tm) : (i : Nat) → (Δ : List (Tm × Nat)) →
    (substTele ts i Δ).length = Δ.length
  | _, [] => rfl
  | i, _ :: Δ => congrArg (· + 1) (substTele_length ts (i + 1) Δ)

theorem pisSort_renameTele (ξ : Nat → Nat) (l : Nat) : (i : Nat) → (Δ : List (Tm × Nat)) →
    pisSort (renameTele ξ i Δ) l = pisSort Δ l
  | _, [] => rfl
  | i, (_, _) :: Δ => by simp only [renameTele, pisSort, pisSort_renameTele ξ l (i + 1) Δ]

end Telescopes

/-! ## Inductive declarations

As the kernel stores them (`crates/kernel/src/signature.rs`): an indexed
family is forded, its indices are parameters after the uniform ones, and each
constructor states the indices of its result (see Note [Indexed families are
forded]). A declaration is a mutual block of members, which share their
uniform parameters and universe (Rule [Data-Mutual], Note [Mutual inductive
types]); a type declared alone is a block of one. -/

/-- A constructor field, over the uniform parameters and the fields before it. -/
inductive Field where
  /-- A field of type `A : @Type l`. -/
  | plain (A : Tm) (l : Nat)
  /-- `(b₁ : B₁) -> ... -> (bₙ : Bₙ) -> D_i params ys`: member `i` of the
  block being declared, at its own uniform parameters and indices `ys`, after
  the branching binders `Δ`, each over the ones before it, with `ys` over all
  of them. A whole recursive field when `Δ` is empty. When member `i` is a
  nested occurrence `I Ds`, member `iI` of declaration `kI` with `Ds` over
  the uniform parameters, `hd` is `(kI, iI, Ds)`, the field's type is
  `(b₁ : B₁) -> ... -> I Ds` and `ys` is empty (Rule [Data-Nested]). -/
  | recur (i : Nat) (Δ : List (Tm × Nat)) (ys : List Tm) (hd : Option (Nat × Nat × List Tm))

structure Ctor where
  fields : List Field
  /-- The indices of the result, over the uniform parameters and the fields. -/
  result : List Tm

-- Rule [Data-Ford]: the indices are parameters after the uniform ones, and each
-- constructor states the indices of its result
/-- A nested occurrence `I Ds` (Rule [Data-Nested], Note [Nested
occurrences]): member `member` of declaration `data`, a type without
indices, at the arguments `args`, which are over the block's uniform
parameters and mention the block's own types. -/
structure Nest where
  data : Nat
  member : Nat
  args : List Tm

/-- A member of a block: a declared type, or a nested occurrence, whose
constructors are its type's at its arguments. -/
structure Decl where
  /-- The uniform parameters, then the indices, each with its sort, each over
  the ones before it. -/
  params : List (Tm × Nat)
  uniform : Nat
  /-- The type's sort, `@Type level`. -/
  level : Nat
  ctors : List Ctor
  /-- The nested occurrence this member is, if it is one. -/
  nest : Option Nest

/-- A declaration: the members of a mutual block, in order. -/
abbrev Block := List Decl

/-- The signature, oldest declaration first; declaration `k` is entry `k`. -/
abbrev Sig := List Block

open Tm

/-- The variables for the `u` uniform parameters, under `j` binders. -/
def paramVars (u j : Nat) : List Tm := (List.range u).map fun i => var (j + (u - 1 - i))

/-- The type of member `i` of declaration `k` at indices `ys`, under `n`
binders after the `u` uniform parameters: the member's type former at its
parameters, or for a nested occurrence `(kI, iI, Ds)`, `I Ds`. -/
@[simp] def recHead (k u i : Nat) : Option (Nat × Nat × List Tm) → Nat → List Tm → Tm
  | none, n, ys => apps (glob (.data k i)) (paramVars u n ++ ys)
  | some (kI, iI, Ds), n, ys => apps (glob (.data kI iI)) (Ds.map (lift 0 n) ++ ys)

/-- A field's type, under the `j` fields before it, in declaration `k` of
sort `lv`. -/
def Field.ty (k u lv j : Nat) : Field → Tm
  | .plain A _ => A
  | .recur i Δ ys hd => pis Δ (recHead k u i hd (j + Δ.length) ys) lv

/-- The field is a recursive field of a nested member. -/
def Field.nested : Field → Bool
  | .recur _ _ _ (some _) => true
  | _ => false

def Field.isRec : Field → Bool
  | .recur _ _ _ _ => true
  | .plain _ _ => false

def Field.level (level : Nat) : Field → Nat
  | .plain _ l => l
  | .recur _ Δ _ _ => pisSort Δ level

/-- Fields from number `j` on as a telescope. -/
def fieldsTele (k : Nat) (d : Decl) : Nat → List Field → List (Tm × Nat)
  | _, [] => []
  | j, F :: Fs => (F.ty k d.uniform d.level j, F.level d.level) :: fieldsTele k d (j + 1) Fs

theorem fieldsTele_length (k : Nat) (d : Decl) :
    (j : Nat) → (Fs : List Field) → (fieldsTele k d j Fs).length = Fs.length
  | _, [] => rfl
  | j, _ :: Fs => congrArg (· + 1) (fieldsTele_length k d (j + 1) Fs)

theorem fieldsTele_take (k : Nat) (d : Decl) :
    (i j : Nat) → (Fs : List Field) → (fieldsTele k d i Fs).take j = fieldsTele k d i (Fs.take j)
  | _, _, [] => by simp [fieldsTele]
  | _, 0, _ :: _ => by simp [fieldsTele]
  | i, j + 1, _ :: Fs => by simp [fieldsTele, fieldsTele_take k d (i + 1) j Fs]

/-- The constructor's fields as a telescope. -/
def Ctor.tele (k : Nat) (d : Decl) (C : Ctor) : List (Tm × Nat) := fieldsTele k d 0 C.fields

/-- The constructors of the members `B`, the first of them member number `i`,
each with its member's number and its own. -/
def Block.ctorsFrom : Nat → Block → List (Nat × Nat × Ctor)
  | _, [] => []
  | i, d :: B => d.ctors.mapIdx (fun c C => (i, c, C)) ++ ctorsFrom (i + 1) B

/-- The constructors of a block, member by member: the order of the
recursor's methods. -/
def Block.ctors (B : Block) : List (Nat × Nat × Ctor) := Block.ctorsFrom 0 B

/-- How many constructors the members before member `i` have: where member
`i`'s first method is. -/
def Block.offset : Block → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | d :: B, i + 1 => d.ctors.length + Block.offset B i

theorem Block.ctorsFrom_get {C : Ctor} : (B : Block) → (i₀ i c : Nat) → (d : Decl) → B[i]? = some d →
    d.ctors[c]? = some C → (Block.ctorsFrom i₀ B)[Block.offset B i + c]? = some (i₀ + i, c, C)
  | [], _, _, _, _, h, _ => by simp at h
  | d' :: B, i₀, 0, c, d, h, hc => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have hl : c < d'.ctors.length := (List.getElem?_eq_some_iff.1 hc).1
    simp only [Block.ctorsFrom, Block.offset, Nat.zero_add, Nat.add_zero]
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_mapIdx, hc]
    rfl
  | d' :: B, i₀, i + 1, c, d, h, hc => by
    simp only [List.getElem?_cons_succ] at h
    simp only [Block.ctorsFrom, Block.offset]
    rw [Nat.add_assoc, List.getElem?_append_right (by simp), List.length_mapIdx,
      Nat.add_sub_cancel_left, Block.ctorsFrom_get B (i₀ + 1) i c d h hc]
    congr 2; omega

theorem Block.ctors_get {B : Block} {i c : Nat} {d : Decl} {C : Ctor} (h : B[i]? = some d)
    (hc : d.ctors[c]? = some C) : B.ctors[B.offset i + c]? = some (i, c, C) := by
  have := Block.ctorsFrom_get B 0 i c d h hc
  rwa [Nat.zero_add] at this

theorem Block.ctorsFrom_get_inv : (B : Block) → (i₀ q j c : Nat) → (C : Ctor) →
    (Block.ctorsFrom i₀ B)[q]? = some (j, c, C) →
    ∃ i d, j = i₀ + i ∧ B[i]? = some d ∧ d.ctors[c]? = some C ∧ q = Block.offset B i + c
  | [], _, _, _, _, _, h => by simp [Block.ctorsFrom] at h
  | d :: B, i₀, q, j, c, C, h => by
    simp only [Block.ctorsFrom] at h
    by_cases hq : q < d.ctors.length
    · rw [List.getElem?_append_left (by simpa using hq), List.getElem?_mapIdx] at h
      cases hd : d.ctors[q]? with
      | none => rw [hd] at h; cases h
      | some C' =>
        rw [hd] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨0, d, rfl, rfl, hd, by simp [Block.offset]⟩
    · rw [List.getElem?_append_right (by simp; omega), List.length_mapIdx] at h
      obtain ⟨i, d', hj, hi, hc, hq'⟩ := Block.ctorsFrom_get_inv B (i₀ + 1) _ j c C h
      exact ⟨i + 1, d', by omega, by simpa using hi, hc, by simp only [Block.offset]; omega⟩

theorem Block.ctors_get_inv {B : Block} {q j c : Nat} {C : Ctor} (h : B.ctors[q]? = some (j, c, C)) :
    ∃ d, B[j]? = some d ∧ d.ctors[c]? = some C ∧ q = B.offset j + c := by
  obtain ⟨i, d, rfl, hi, hc, hq⟩ := Block.ctorsFrom_get_inv B 0 q j c C h
  exact ⟨d, by simpa using hi, hc, by simpa using hq⟩

/-! ## The recursor's telescope

`inductive.rs` builds the recursor's type; here it is the telescope of its
arguments, each entry over the ones before it: the uniform parameters, one
motive per member, one method per constructor of every member, the indices,
and the value. -/

namespace Decl

/-- A telescope from entry `j` on, under `o` more binders outside it. -/
def liftTele (o : Nat) : Nat → List (Tm × Nat) → List (Tm × Nat)
  | _, [] => []
  | j, (A, l) :: Δ => (lift j o A, l) :: liftTele o (j + 1) Δ

theorem liftTele_length (o : Nat) : (j : Nat) → (Δ : List (Tm × Nat)) → (liftTele o j Δ).length = Δ.length
  | _, [] => rfl
  | j, _ :: Δ => congrArg (· + 1) (liftTele_length o (j + 1) Δ)

variable (k : Nat) (d : Decl)

def indices : List (Tm × Nat) := d.params.drop d.uniform

/-- The key of member `d` as a recursive field's target. -/
def key : Option (Nat × Nat × List Tm) := d.nest.map fun N => (N.data, N.member, N.args)

/-- Member `j`, `d`, at indices `ys`, under `n` binders after the uniform
parameters. -/
def former (j n : Nat) (ys : List Tm) : Tm := recHead k d.uniform j d.key n ys

/-- Constructor `c` of member `j`, `d`, at its uniform parameters (under `n`
binders after them) and the fields `fs`: for a nested occurrence `I Ds`,
`I`'s constructor at `Ds`. -/
def ctorApp (j c n : Nat) (fs : List Tm) : Tm :=
  match d.nest with
  | none => apps (glob (.ctor k j c)) (paramVars d.uniform n ++ fs)
  | some N => apps (glob (.ctor N.data N.member c)) (N.args.map (lift 0 n) ++ fs)

theorem former_of_none {d : Decl} (h : d.nest = none) (j n : Nat) (ys : List Tm) :
    d.former k j n ys = apps (glob (.data k j)) (paramVars d.uniform n ++ ys) := by
  simp [former, key, h]

theorem ctorApp_of_none {d : Decl} (h : d.nest = none) (j c n : Nat) (fs : List Tm) :
    d.ctorApp k j c n fs = apps (glob (.ctor k j c)) (paramVars d.uniform n ++ fs) := by
  simp [ctorApp, h]

/-- Member `j`'s motive, `(indices) -> D_j params indices -> @Type m`, over
the parameters and the `j` motives before it; `d` is member `j`. -/
def motive (j m : Nat) : Tm :=
  let ni := d.indices.length
  pis (liftTele j 0 d.indices)
    (pi d.level (m + 1) (d.former k j (ni + j) (paramVars ni 0)) (sort m))
    (imax d.level (m + 1))

def motiveSort (m : Nat) : Nat := pisSort d.indices (imax d.level (m + 1))

/-- Where a term over the parameters and the fields before number `f` goes
in a method, under `o` binders (the motives and the methods before it), its
`nf` fields and the `h` induction hypotheses before. -/
def ihRen (o nf f h : Nat) (n : Nat) : Nat := liftAt f o n + (h + nf - f)

variable (ms : List Nat)

/-- The induction hypotheses' binders for the fields from number `f` on,
`h` of them already bound, in a method under `o` binders: for a recursive
field `x` of member `p` with binders `Δ`, `(Δ) -> P_p ys (x Δ)`, with
member `p`'s motive into `@Type (ms.getD p 0)`. -/
def ihTele (o nf : Nat) : List Field → Nat → Nat → List (Tm × Nat)
  | [], _, _ => []
  | .plain _ _ :: Fs, f, h => ihTele o nf Fs (f + 1) h
  | .recur p Δ ys _ :: Fs, f, h =>
    (pis (renameTele (ihRen o nf f h) 0 Δ)
        (apps (var (h + nf + o - 1 - p + Δ.length))
          (ys.map (rename (upN Δ.length (ihRen o nf f h))) ++
            [apps (var (h + nf - 1 - f + Δ.length)) (paramVars Δ.length 0)])) (ms.getD p 0),
      pisSort Δ (ms.getD p 0)) :: ihTele o nf Fs (f + 1) (h + 1)

/-- The fields' binders in a method under `o` binders. -/
def fieldTele (o : Nat) (C : Ctor) : List (Tm × Nat) := liftTele o 0 (C.tele k d)

/-- How many fields of `C` are recursive. -/
def Ctor.recCount (C : Ctor) : Nat := (C.fields.filter Field.isRec).length

/-- The method for constructor `c` of member `j`, `d`, over the parameters
and the `o` motives and methods before it: `(fields) -> (P_p ys f for each
recursive field f of member p) -> P_j indices (c params fields)`. -/
def methodTele (o : Nat) (C : Ctor) : List (Tm × Nat) :=
  fieldTele k d o C ++ ihTele ms o C.fields.length C.fields 0 0

def methodResult (o j c : Nat) (C : Ctor) : Tm :=
  let (nf, nr) := (C.fields.length, Ctor.recCount C)
  apps (var (nr + nf + o - 1 - j))
    (C.result.map (fun y => rename (fun n => liftAt nf o n + nr) y) ++
      [d.ctorApp k j c (nr + nf + o) (paramVars nf nr)])

def method (o j c : Nat) (C : Ctor) : Tm × Nat :=
  (pis (methodTele k d ms o C) (methodResult k d o j c C) (ms.getD j 0),
    pisSort (methodTele k d ms o C) (ms.getD j 0))

end Decl

/-- A constructor's telescope reads only its declaration's uniform parameter
count and universe, which the members of a block share. -/
theorem fieldsTele_congr {k : Nat} {d d' : Decl} (hu : d.uniform = d'.uniform) (hl : d.level = d'.level) :
    (j : Nat) → (Fs : List Field) → fieldsTele k d j Fs = fieldsTele k d' j Fs
  | _, [] => rfl
  | j, F :: Fs => by simp only [fieldsTele, hu, hl, fieldsTele_congr hu hl (j + 1) Fs]

/-- The arguments of member `i`'s recursor, member `i` being `d`, with member
`j`'s motive into `@Type (ms.getD j 0)`, as a telescope. Each method is
read with its own member's declaration, whose constructors it is for. -/
def Block.elimTele (k : Nat) (B : Block) (i : Nat) (d : Decl) (ms : List Nat) : List (Tm × Nat) :=
  let (u, ni, n, nc) := (d.uniform, d.indices.length, B.length, B.ctors.length)
  d.params.take u ++ B.mapIdx (fun j dj => (Decl.motive k dj j (ms.getD j 0), Decl.motiveSort dj (ms.getD j 0))) ++
    B.ctors.mapIdx (fun q e => Decl.method k (B[e.1]?.getD d) ms (n + q) e.1 e.2.1 e.2.2) ++
    d.indices.mapIdx (fun ii A => (lift ii (n + nc) A.1, A.2)) ++
    [(d.former k i (ni + nc + n) (paramVars ni 0), d.level)]

/-! ## Terms the computation rules build -/

namespace Decl

variable (k : Nat) (d : Decl) (ms : List Nat)

/-- The recursor's results on the recursive fields among `Fs`, the first of
them field number `j`: Data-Iota's induction hypotheses, with the motives
`Ps` and the methods `Ms`. For a field `x` of member `p` with binders `Δ` it
is `\Δ => elim_p (x Δ)`, and `irr` when that is a proof. -/
def ihArgs (ps Ps Ms fs : List Tm) : List Field → Nat → List Tm
  | [], _ => []
  | .plain _ _ :: Fs, j => ihArgs ps Ps Ms fs Fs (j + 1)
  | .recur p Δ ys _ :: Fs, j =>
    (if Δ = [] ∨ ms.getD p 0 ≠ 0 then
      lams (substTele (ps ++ fs.take j) 0 Δ)
        (apps (glob (.elim k p ms)) ((ps ++ Ps ++ Ms).map (shiftN Δ.length) ++
          ys.map (substLUnder Δ.length (ps ++ fs.take j)) ++
          [apps (shiftN Δ.length (fs.getD j irr)) (paramVars Δ.length 0)]))
    else irr) :: ihArgs ps Ps Ms fs Fs (j + 1)

/-- Fields `fs` at parameters `ps`, each cast to its type at parameters `ps'`
after the fields already cast (`done`): Cast-Ctor's fields. -/
def castFields (ps ps' : List Tm) : List Tm → List Field → Nat → List Tm → List Tm
  | _, [], _, done => done
  | fs, F :: Fs, j, done =>
    let A := F.ty k d.uniform d.level j
    castFields ps ps' fs Fs (j + 1)
      (done ++ [cast (substL (ps ++ fs.take j) A) (substL (ps' ++ done) A) irr (fs.getD j irr)])

/-- The equalities of the fields that are not proofs: Eq-Ctor. -/
def eqFields (ps fs fs' : List Tm) : List Field → Nat → List Tm
  | [], _ => []
  | F :: Fs, j =>
    let A := F.ty k d.uniform d.level j
    let rest := eqFields ps fs fs' Fs (j + 1)
    if F.level d.level = 0 then rest
    else eq (F.level d.level) (substL (ps ++ fs'.take j) A)
      (cast (substL (ps ++ fs.take j) A) (substL (ps ++ fs'.take j) A) irr (fs.getD j irr))
      (fs'.getD j irr) :: rest

end Decl

/-- `P₁ * (P₂ * ... Pₙ)`, or `@Top`. -/
def andAll : List Tm → Tm
  | [] => .top
  | [P] => P
  | P :: Ps => Tm.and P (andAll Ps)

/-- The context of a constructor's fields, after `Γ`: a recursive field is
bound as `@Top`, since nothing after it may use it. -/
def fieldCtx : List Tm → List Field → List Tm
  | Γ, [] => Γ
  | Γ, .plain A _ :: Fs => fieldCtx (A :: Γ) Fs
  | Γ, .recur _ _ _ _ :: Fs => fieldCtx (.top :: Γ) Fs

/-- The terms at field position `j` (a field's type, or its binders and
indices), each with the number of binders it is under there, or the result's
indices at the end. -/
def Ctor.termsAt (C : Ctor) (j : Nat) : List (Nat × Tm) :=
  match C.fields[j]? with
  | some (.plain A _) => [(0, A)]
  | some (.recur _ Δ ys _) => (Δ.mapIdx fun i p => (i, p.1)) ++ ys.map ((Δ.length, ·))
  | none => C.result.map ((0, ·))

/-- No term after a recursive field mentions it. -/
def Ctor.recursiveUnused (C : Ctor) : Prop :=
  ∀ j p Δ ys hd, C.fields[j]? = some (.recur p Δ ys hd) → ∀ j', j < j' → j' ≤ C.fields.length →
    ∀ q ∈ C.termsAt j', q.2.occurs (q.1 + (j' - 1 - j)) = false

/-- What the atoms stand for in a nested occurrence's arguments: variable
`t` is member `ats[t]` of declaration `k` at its `u` uniform parameters,
which are the variables after the atoms. -/
def atomSub (k u : Nat) (ats : List Nat) (n : Nat) : Tm :=
  if h : n < ats.length then apps (glob (.data k ats[n])) (paramVars u 0) else var (n - ats.length)

/-- Every term the declaration stores names only globals before `k`. -/
def Decl.scoped (k : Nat) (d : Decl) : Prop :=
  (∀ p ∈ d.params, p.1.globsBelow k) ∧
  ∀ C ∈ d.ctors, (∀ t ∈ C.result, t.globsBelow k) ∧
    ∀ F ∈ C.fields, match F with
      | .plain A _ => A.globsBelow k
      | .recur _ Δ ys _ => (∀ p ∈ Δ, p.1.globsBelow k) ∧ ∀ y ∈ ys, y.globsBelow k

/-! ## Quotients

The types the kernel checks a quotient's arguments against
(`check.rs`, `infer_quotient` and `respect_type`). -/

namespace Quot

open Tm

/-- `t` under `n` more binders. -/
def shiftN : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => shift (shiftN n t)

/-- `R x y`, with `R` under `n` binders and `x`, `y` variables. -/
def rel (n : Nat) (R : Tm) (x y : Nat) : Tm := app (app (shiftN n R) (var x)) (var y)

/-- `A -> A -> @Type 0`. -/
def relTy (l : Nat) (A : Tm) : Tm := pi l l A (pi l 1 (shift A) (sort 0))

/-- `(x: A) -> R x x`. -/
def reflTy (l : Nat) (A R : Tm) : Tm := pi l 0 A (rel 1 R 0 0)

/-- `(x y: A) -> R x y -> R y x`. -/
def symTy (l : Nat) (A R : Tm) : Tm :=
  pi l 0 A (pi l 0 (shift A) (pi 0 0 (rel 2 R 1 0) (rel 3 R 1 2)))

/-- `(x y z: A) -> R x y -> R y z -> R x z`. -/
def transTy (l : Nat) (A R : Tm) : Tm :=
  pi l 0 A (pi l 0 (shift A) (pi l 0 (shiftN 2 A)
    (pi 0 0 (rel 3 R 2 1) (pi 0 0 (rel 4 R 2 1) (rel 5 R 4 2)))))

/-- `(x y: A) -> R x y -> @cast (P (@qin x)) (P (@qin y)) _ (f x) ~ f y`. -/
def respTy (l m : Nat) (A R P f : Tm) : Tm :=
  let (A₃, R₃, P₃, f₃) := (shiftN 3 A, shiftN 3 R, shiftN 3 P, shiftN 3 f)
  pi l 0 A (pi l 0 (shift A) (pi 0 0 (rel 2 R 1 0)
    (eq m (app P₃ (qin A₃ R₃ (var 1)))
      (cast (app P₃ (qin A₃ R₃ (var 2))) (app P₃ (qin A₃ R₃ (var 1))) irr (app f₃ (var 2)))
      (app f₃ (var 1)))))

end Quot
