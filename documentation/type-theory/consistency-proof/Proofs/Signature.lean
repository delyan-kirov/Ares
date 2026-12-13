import Proofs.Model

/-!
# The signature in the model

What each global means (#496). Declaration `k`, a mutual block, is
interpreted with the meanings of the declarations before it (`semSig`), which
is well founded because its terms name only earlier globals (`Decl.scoped`).

* The block is one family of `Proofs/Families.lean`, whose indices start with
  the member's number (Rule [Data-Mutual]): its constructors are every
  member's, in the order of `Block.ctors`, and a recursive field of member `p`
  is the family at `nat p` and the field's indices.
* Member `i`'s type former, applied to parameters `a` and indices `xs`, is the
  code `Family.dataCode` of the family at `a` and `nat i :: xs`.
* A constructor, applied to the parameters and fields `fs`, is the value
  `Family.val c fs`, `c` its number in its member: the parameters are not
  stored, as Cast-Ctor needs.
* Each member's recursor is `Family.recV`, with the methods of every member.
* A nested member `I Ds` (Rule [Data-Nested]) is one more member of the
  family, its constructors `I`'s, tagged as `I`'s are, so that `I`'s
  constructors' values are its values (`nestedSound` in
  `Proofs/Soundness.lean`).

Each is a curried function whose arguments come from `top`, the largest
universe, which holds every value of every type.

A field's terms are read in the environment where each recursive field
before it is `∅` (`zeroRec`): they do not mention it (`Ctor.recursiveUnused`),
so they mean the same there as with its value (`interp_unused`).
-/

universe u

namespace Model

open ZFSet Family

variable {N : Nat} (H : Hierarchy.{u} N)

/-- The largest universe. -/
def top : ZFSet.{u} := H.G (N - 1)

theorem mem_top {c x : ZFSet.{u}} {l : Nat} (hc : c ∈ₛ H.U l) (hx : x ∈ₛ El c) : x ∈ₛ top H := by
  have hN : N - 1 < N := by have := H.pos; omega
  unfold Hierarchy.U at hc
  split at hc
  · rw [Hierarchy.El_of_mem_props hc hx]; exact (H.isUniverse _ hN).empty_mem
  · have hi := H.indexLt l
    have hG := H.isUniverse _ hi
    exact H.mono (by unfold Hierarchy.index; omega) hN (hG.trans _ _ (hG.snd_mem hc) hx)

variable (S : Glob → ZFSet.{u})

/-! ## Declarations in sets -/

/-- A telescope's types, each a function of the binders before it (newest
first) and the environment. -/
noncomputable def semTele (Δ : List (Tm × Nat)) : List (List ZFSet.{u} → ZFSet.{u}) :=
  Δ.map fun p env => interp H S p.1 (envOf env)

theorem semTele_eq_nil {Δ : List (Tm × Nat)} : semTele H S Δ = [] ↔ Δ = [] := List.map_eq_nil_iff

noncomputable def sField : Field → SField.{u}
  | .plain A l => .plain (fun env => interp H S A (envOf env)) l
  | .recur p Δ ys _ => .recur p (semTele H S Δ) fun env => ys.map (interp H S · (envOf env))

/-- Constructor `C` of member `j`, whose values carry the tag `t`. -/
noncomputable def sCtor (j t : Nat) (C : Ctor) : SCtor.{u} :=
  ⟨j, t, C.fields.map (sField H S), fun env => C.result.map (interp H S · (envOf env))⟩

/-- A block's constructors, each tagged with its number in its member. -/
noncomputable def semCtors (B : Block) : List SCtor.{u} :=
  B.ctors.map fun e => sCtor H S e.1 e.2.1 e.2.2

/-- The globals of declaration `k`, given the meanings `S` of the earlier ones. -/
noncomputable def meaning (k : Nat) (B : Block) : Glob → ZFSet.{u}
  | .data _ i => match B[i]? with
    | some d => curry (top H) d.params.length fun as =>
        dataCode (semCtors H S B) (as.take d.uniform) k i (nat i :: as.drop d.uniform)
    | none => empty
  | .ctor _ i c => match B[i]? with
    | some d => curry (top H) (d.uniform + ((d.ctors[c]?.map fun C => C.fields.length).getD 0))
        fun as => val c (as.drop d.uniform)
    | none => empty
  | .elim _ i ms => match B[i]? with
    | some d => curry (top H) (d.uniform + B.length + B.ctors.length + d.indices.length + 1) fun as =>
        recV (semCtors H S B) (as.take d.uniform) ((as.drop (d.uniform + B.length)).take B.ctors.length)
          (fun p => ms.getD p 0) i (as.getLastD empty)
    | none => empty

/-- Every global of the signature. -/
noncomputable def semSig (sig : Sig) (g : Glob) : ZFSet.{u} :=
  if h : g.decl < sig.length then meaning H (semSig (sig.take g.decl)) g.decl sig[g.decl] g
  else empty
termination_by sig.length
decreasing_by simp only [List.length_take]; omega

theorem semSig_at {sig : Sig} {g : Glob} {B : Block} (h : sig[g.decl]? = some B) :
    semSig H sig g = meaning H (semSig H (sig.take g.decl)) g.decl B g := by
  have hlt : g.decl < sig.length := (List.getElem?_eq_some_iff.1 h).1
  have hd : sig[g.decl] = B := (List.getElem?_eq_some_iff.1 h).2
  rw [semSig]; simp only [hlt, ↓reduceDIte, hd]

theorem semSig_append {sig : Sig} (more : Sig) {g : Glob} (hg : g.decl < sig.length) :
    semSig H (sig ++ more) g = semSig H sig g := by
  have hd : (sig ++ more)[g.decl]? = some sig[g.decl] := by
    rw [List.getElem?_append_left hg, List.getElem?_eq_getElem hg]
  rw [semSig_at H hd, semSig_at H (List.getElem?_eq_getElem hg),
    List.take_append_of_le_length (Nat.le_of_lt hg)]

/-- A declaration's earlier globals mean the same in the whole signature. -/
theorem semSig_take {sig : Sig} {k : Nat} (hk : k ≤ sig.length) {g : Glob} (hg : g.decl < k) :
    semSig H sig g = semSig H (sig.take k) g := by
  conv => lhs; rw [← List.take_append_drop k sig]
  exact semSig_append H _ (by simp only [List.length_take]; omega)

/-! ## What judgments mean -/

/-- Values `vs` fit the telescope `Δ` after the values `pre`; each type is
in its universe. -/
def ArgsOk (pre : List ZFSet.{u}) : List ZFSet.{u} → List (Tm × Nat) → Prop
  | [], [] => True
  | v :: vs, (A, l) :: Δ => interp H S A (envOf pre.reverse) ∈ₛ H.U l ∧
      v ∈ₛ El (interp H S A (envOf pre.reverse)) ∧ ArgsOk (pre ++ [v]) vs Δ
  | _, _ => False

/-- What a judgment means in the model. -/
def Valid : Jdg → Prop
  | .wf _ => True
  | .ty Γ t A => ∀ ρ, EnvOk H S Γ ρ → interp H S t ρ ∈ₛ El (interp H S A ρ)
  | .conv Γ t u _ => ∀ ρ, EnvOk H S Γ ρ → interp H S t ρ = interp H S u ρ
  | .args Γ pre ts Δ => ∀ ρ, EnvOk H S Γ ρ →
      ArgsOk H S (pre.map (interp H S · ρ)) (ts.map (interp H S · ρ)) Δ

/-- Every declaration's premises hold, with the meanings of the ones before. -/
def Good (sig : Sig) : Prop :=
  ∀ k B, sig[k]? = some B → BlockWith (Valid H (semSig H (sig.take k))) (sig.take k) k B

/-- Values for the binders of a telescope, each in its type after the ones
before it, starting from the environment `L`. -/
def TeleFit : List ZFSet.{u} → List (Tm × Nat) → List ZFSet.{u} → Prop
  | _, [], [] => True
  | L, (A, _) :: Δ, v :: vs => v ∈ₛ El (interp H S A (envOf L)) ∧ TeleFit (v :: L) Δ vs
  | _, _, _ => False

/-- Values for a telescope's binders, as an argument list, fit it as an
iterated Pi type's arguments. -/
theorem ArgsOk.teleFit : {pre vs : List ZFSet.{u}} → {Δ : List (Tm × Nat)} → ArgsOk H S pre vs Δ →
    TeleFit H S pre.reverse Δ vs
  | _, [], [], _ => trivial
  | pre, v :: vs, (A, l) :: Δ, ⟨_, hv, h⟩ => ⟨hv, by have := h.teleFit; simpa using this⟩

/-! ## Telescopes of values -/

variable {H S}

theorem ArgsOk.length : {pre vs : List ZFSet.{u}} → {Δ : List (Tm × Nat)} →
    ArgsOk H S pre vs Δ → vs.length = Δ.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, _, h⟩ => congrArg (· + 1) h.length

theorem ArgsOk.top : {pre vs : List ZFSet.{u}} → {Δ : List (Tm × Nat)} →
    ArgsOk H S pre vs Δ → ∀ v ∈ vs, v ∈ₛ top H
  | _, [], [], _ => fun _ h => absurd h List.not_mem_nil
  | _, _ :: _, _ :: _, ⟨hA, hv, h⟩ => fun w hw => by
    rcases List.mem_cons.1 hw with e | hw
    · exact e ▸ mem_top H hA hv
    · exact h.top w hw

theorem ArgsOk.append : {pre vs ws : List ZFSet.{u}} → {Δ Δ' : List (Tm × Nat)} →
    vs.length = Δ.length → (ArgsOk H S pre (vs ++ ws) (Δ ++ Δ') ↔
      ArgsOk H S pre vs Δ ∧ ArgsOk H S (pre ++ vs) ws Δ')
  | _, [], _, [], _, _ => by simp [ArgsOk]
  | pre, v :: vs, ws, (A, l) :: Δ, Δ', h => by
    simp only [List.cons_append, ArgsOk]
    rw [ArgsOk.append (by simpa using h)]
    simp only [List.append_assoc, List.singleton_append, and_assoc]

/-- Telescope entries that mean the same under two signatures. -/
theorem ArgsOk.congr {S' : Glob → ZFSet.{u}} :
    {pre vs : List ZFSet.{u}} → {Δ : List (Tm × Nat)} →
    (∀ p ∈ Δ, ∀ ρ, interp H S p.1 ρ = interp H S' p.1 ρ) →
    (ArgsOk H S pre vs Δ ↔ ArgsOk H S' pre vs Δ)
  | _, [], [], _ => Iff.rfl
  | _, [], _ :: _, _ => Iff.rfl
  | _, _ :: _, [], _ => Iff.rfl
  | _, _ :: _, (A, l) :: Δ, h => by
    simp only [ArgsOk, h (A, l) List.mem_cons_self]
    rw [ArgsOk.congr fun p hp => h p (List.mem_cons_of_mem _ hp)]

/-- Values fitting a telescope extend an environment of its context. -/
theorem envOk_of_args : {Γ : List Tm} → {pre vs : List ZFSet.{u}} → {Δ : List (Tm × Nat)} →
    EnvOk H S Γ (envOf pre.reverse) → ArgsOk H S pre vs Δ →
    EnvOk H S ((Δ.map Prod.fst).reverse ++ Γ) (envOf (pre ++ vs).reverse)
  | _, _, [], [], hΓ, _ => by simpa using hΓ
  | Γ, pre, v :: vs, (A, l) :: Δ, hΓ, ⟨_, hv, h⟩ => by
    have hA : EnvOk H S (A :: Γ) (envOf (pre ++ [v]).reverse) := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, ← cons_envOf]
      exact ⟨hΓ, hv⟩
    have := envOk_of_args hA h
    simpa using this

/-! ## Environments -/

theorem envOf_append_lt {X Y : List ZFSet.{u}} {i : Nat} (h : i < X.length) :
    envOf (X ++ Y) i = envOf X i := by
  unfold envOf; rw [List.getElem?_append_left h]

theorem envOf_append_ge {X Y : List ZFSet.{u}} {i : Nat} (h : X.length ≤ i) :
    envOf (X ++ Y) i = envOf Y (i - X.length) := by
  unfold envOf; rw [List.getElem?_append_right h]

theorem envOf_reverse {X : List ZFSet.{u}} {i : Nat} (h : i < X.length) :
    envOf X.reverse i = envOf X (X.length - 1 - i) := by
  unfold envOf; rw [List.getElem?_reverse h]

theorem paramVars_interp {L a : List ZFSet.{u}} (hL : L.length = j) (ha : a.length = u) :
    (paramVars u j).map (interp H S · (envOf (L ++ a.reverse))) = a := by
  apply List.ext_getElem
  · simp [paramVars, ha]
  · intro i h₁ h₂
    simp only [paramVars, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    show envOf (L ++ a.reverse) (j + (u - 1 - i)) = a[i]
    unfold envOf
    rw [List.getElem?_append_right (by omega), List.getElem?_reverse (by simp at h₁ h₂; omega)]
    simp only [hL, ha]
    have e : u - 1 - (j + (u - 1 - i) - j) = i := by simp at h₁ h₂; omega
    rw [e, List.getElem?_eq_getElem h₂]; rfl

theorem paramVars_interp' {L a R : List ZFSet.{u}} (hL : L.length = j) (ha : a.length = u) :
    (paramVars u j).map (interp H S · (envOf (L ++ a.reverse ++ R))) = a := by
  apply List.ext_getElem
  · simp [paramVars, ha]
  · intro i h₁ h₂
    simp only [paramVars, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    show envOf (L ++ a.reverse ++ R) (j + (u - 1 - i)) = a[i]
    unfold envOf
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      List.getElem?_append_left (by simp at h₁ h₂ ⊢; omega), List.getElem?_reverse (by simp at h₁ h₂; omega)]
    simp only [hL, ha]
    have e : u - 1 - (j + (u - 1 - i) - j) = i := by simp at h₁ h₂; omega
    rw [e, List.getElem?_eq_getElem h₂]; rfl

/-- Parameter variables past a prefix read past it. -/
theorem paramVars_skip {X Y Z : List ZFSet.{u}} {u j : Nat} (h : X.length = Y.length) (hj : X.length ≤ j) :
    (paramVars u j).map (interp H S · (envOf (X ++ Z))) = (paramVars u j).map (interp H S · (envOf (Y ++ Z))) := by
  apply List.map_congr_left
  intro t ht
  simp only [paramVars, List.mem_map, List.mem_range] at ht
  obtain ⟨i, _, rfl⟩ := ht
  show envOf (X ++ Z) _ = envOf (Y ++ Z) _
  rw [envOf_append_ge (by omega), envOf_append_ge (by omega), h]

/-- The renaming that moves the indices of a recursive field (over the
parameters and the fields before number `f`) under the method's binders. -/
theorem envOf_ihRename {R₁ fs M a : List ZFSet.{u}} {f : Nat} (hf : f ≤ fs.length) (n : Nat) :
    envOf (R₁ ++ fs.reverse ++ M ++ a.reverse)
        (Tm.liftAt f M.length n + (R₁.length + fs.length - f)) =
      envOf ((fs.take f).reverse ++ a.reverse) n := by
  simp only [List.append_assoc]
  have hlt : (fs.take f).length = f := by simp; omega
  unfold Tm.liftAt
  split
  next h =>
    have h1 : R₁.length ≤ n + (R₁.length + fs.length - f) := by omega
    have h2 : n + (R₁.length + fs.length - f) - R₁.length < fs.reverse.length := by simp; omega
    have h3 : n < (fs.take f).reverse.length := by simp; omega
    conv => lhs; rw [envOf_append_ge h1, envOf_append_lt h2, envOf_reverse (by simpa using h2)]
    conv => rhs; rw [envOf_append_lt h3, envOf_reverse (by simpa using h3)]
    unfold envOf
    rw [List.getElem?_take]
    split
    · congr 2; omega
    · next h' => exact (h' (by omega)).elim
  next h =>
    have h1 : R₁.length ≤ n + M.length + (R₁.length + fs.length - f) := by omega
    have h2 : fs.reverse.length ≤ n + M.length + (R₁.length + fs.length - f) - R₁.length := by
      simp; omega
    have h3 : M.length ≤ n + M.length + (R₁.length + fs.length - f) - R₁.length - fs.reverse.length := by
      simp; omega
    have h4 : (fs.take f).reverse.length ≤ n := by simp; omega
    conv => lhs; rw [envOf_append_ge h1, envOf_append_ge h2, envOf_append_ge h3]
    conv => rhs; rw [envOf_append_ge h4]
    simp only [List.length_reverse, hlt]
    congr 1; omega

theorem upN_eq (ξ : Nat → Nat) : (i n : Nat) → upN i ξ n = if n < i then n else ξ (n - i) + i
  | 0, n => by simp [upN]
  | i + 1, 0 => by simp [upN, Tm.up]
  | i + 1, n + 1 => by
    simp only [upN, Tm.up]
    rw [upN_eq ξ i n]
    by_cases h : n < i
    · simp [h, show n + 1 < i + 1 by omega]
    · simp only [h, ↓reduceIte, show ¬ (n + 1 < i + 1) by omega, Nat.add_sub_add_right]; omega

/-- A renaming that moves one environment to another, under binders. -/
theorem envOf_upN {ξ : Nat → Nat} {X Y : List ZFSet.{u}} (h : ∀ n, envOf X (ξ n) = envOf Y n)
    (bs : List ZFSet.{u}) (n : Nat) : envOf (bs ++ X) (upN bs.length ξ n) = envOf (bs ++ Y) n := by
  rw [upN_eq]
  split
  · rw [envOf_append_lt (X := bs) (by omega), envOf_append_lt (X := bs) (by omega)]
  · rw [envOf_append_ge (X := bs) (by omega), envOf_append_ge (X := bs) (by omega), Nat.add_sub_cancel, h]

/-! ## Iterated Pi types -/

theorem pisSort_zero : (Δ : List (Tm × Nat)) → pisSort Δ 0 = 0
  | [] => rfl
  | (_, _) :: Δ => by simp [pisSort, pisSort_zero Δ, Tm.imax]

theorem pisSort_ne_zero {l : Nat} (hl : l ≠ 0) : (Δ : List (Tm × Nat)) → pisSort Δ l ≠ 0
  | [] => hl
  | (_, _) :: Δ => by
    have := pisSort_ne_zero hl Δ
    simp only [pisSort, Tm.imax, this, ↓reduceIte]; omega

/-- The elements of an iterated Pi type: functions of its binders. -/
theorem mem_El_pis : {Δ : List (Tm × Nat)} → {B : Tm} → {lv : Nat} → (Δ = [] ∨ lv ≠ 0) →
    {E : List ZFSet.{u}} → {x : ZFSet.{u}} →
    (x ∈ₛ El (interp H S (pis Δ B lv) (envOf E)) ↔
      Fun (semTele H S Δ) E (fun E' y => y ∈ₛ El (interp H S B (envOf E'))) x)
  | [], _, _, _, _, _ => Iff.rfl
  | (A, l) :: Δ, B, lv, h, E, x => by
    have hlv : lv ≠ 0 := h.resolve_left (by simp)
    show x ∈ₛ El (interp H S (.pi l (pisSort Δ lv) A (pis Δ B lv)) (envOf E)) ↔ _
    rw [El_pi H S (pisSort_ne_zero hlv Δ), mem_piSet]
    show _ ↔ x = lam (El (interp H S A (envOf E))) (app x) ∧ ∀ b, b ∈ₛ El (interp H S A (envOf E)) →
      Fun (semTele H S Δ) (b :: E) _ (app x b)
    constructor
    · rintro ⟨F, hF, rfl⟩
      refine ⟨lam_congr fun b hb => (app_lam hb).symm, fun b hb => ?_⟩
      rw [app_lam hb]
      have := hF b hb
      rw [cons_envOf] at this
      exact (mem_El_pis (Or.inr hlv)).1 this
    · rintro ⟨e, hx⟩
      refine ⟨app x, fun b hb => ?_, e⟩
      rw [cons_envOf]
      exact (mem_El_pis (Or.inr hlv)).2 (hx b hb)

/-- An iterated Pi type into a proposition holds when its body holds at
every fitting binders. -/
theorem holds_pis_zero : {Δ : List (Tm × Nat)} → {B : Tm} → {E : List ZFSet.{u}} →
    (∀ bs, BranchFit (semTele H S Δ) E bs → empty ∈ₛ El (interp H S B (envOf (bs.reverse ++ E)))) →
    empty ∈ₛ El (interp H S (pis Δ B 0) (envOf E))
  | [], _, _, h => h [] trivial
  | (A, l) :: Δ, B, E, h => by
    show empty ∈ₛ El (interp H S (.pi l (pisSort Δ 0) A (pis Δ B 0)) (envOf E))
    rw [pisSort_zero, interp_pi_zero, El_propCode]
    refine mem_ofProp_iff.2 fun b hb => ?_
    show empty ∈ₛ El _
    rw [cons_envOf]
    exact holds_pis_zero fun bs hbs => by simpa using h (b :: bs) ⟨hb, hbs⟩

/-- Iterated Pi types whose binders and body mean the same along every
prefix of binders mean the same. -/
theorem interp_pis_congr {X₁ X₂ : List ZFSet.{u}} {B : Tm} {lv : Nat} :
    (Δ : List (Tm × Nat)) → (n : Nat) →
    (∀ i (hi : i < Δ.length) (bs : List ZFSet.{u}), bs.length = n + i →
      interp H S Δ[i].1 (envOf (bs ++ X₁)) = interp H S Δ[i].1 (envOf (bs ++ X₂))) →
    (∀ bs : List ZFSet.{u}, bs.length = n + Δ.length →
      interp H S B (envOf (bs ++ X₁)) = interp H S B (envOf (bs ++ X₂))) →
    ∀ pre : List ZFSet.{u}, pre.length = n →
      interp H S (pis Δ B lv) (envOf (pre ++ X₁)) = interp H S (pis Δ B lv) (envOf (pre ++ X₂))
  | [], n, _, hB, pre, hp => hB pre (by simpa using hp)
  | (A, l) :: Δ, n, hΔ, hB, pre, hp => by
    show interp H S (.pi l (pisSort Δ lv) A (pis Δ B lv)) _ = interp H S (.pi l (pisSort Δ lv) A (pis Δ B lv)) _
    have hA : interp H S A (envOf (pre ++ X₁)) = interp H S A (envOf (pre ++ X₂)) :=
      hΔ 0 (by simp) pre (by simpa using hp)
    have hrest : ∀ x, interp H S (pis Δ B lv) (cons x (envOf (pre ++ X₁))) =
        interp H S (pis Δ B lv) (cons x (envOf (pre ++ X₂))) := fun x => by
      rw [cons_envOf, cons_envOf]
      exact interp_pis_congr Δ (n + 1)
        (fun i hi bs hbs => hΔ (i + 1) (by simpa using hi) bs (by omega))
        (fun bs hbs => hB bs (by simp; omega)) (x :: pre) (by simp [hp])
    simp only [interp, hA, hrest]

/-- A term moved past `M` is read past it. -/
theorem interp_lift0 {t : Tm} {n : Nat} {M R : List ZFSet.{u}} (h : M.length = n) :
    interp H S (Tm.lift 0 n t) (envOf (M ++ R)) = interp H S t (envOf R) := by
  subst h
  simpa using interp_lift H S (t := t) (L := []) (M := M) (R := R)

/-! ## Recursive fields are unused -/

/-- The fields with each recursive one's value replaced by `∅`: what the
context of a declaration's premises, which binds a recursive field as
`@Top`, sees. -/
def zeroRec : List Field → List ZFSet.{u} → List ZFSet.{u}
  | .plain _ _ :: Fs, x :: xs => x :: zeroRec Fs xs
  | .recur _ _ _ _ :: Fs, _ :: xs => empty :: zeroRec Fs xs
  | _, xs => xs

theorem zeroRec_length : (Fs : List Field) → (fs : List ZFSet.{u}) → (zeroRec Fs fs).length = fs.length
  | .plain _ _ :: Fs, _ :: xs => congrArg (· + 1) (zeroRec_length Fs xs)
  | .recur _ _ _ _ :: Fs, _ :: xs => congrArg (· + 1) (zeroRec_length Fs xs)
  | [], _ => rfl
  | _ :: _, [] => by cases ‹Field› <;> rfl

theorem zeroRec_plain : {Fs : List Field} → {fs : List ZFSet.{u}} → {n : Nat} → {A : Tm} → {l : Nat} →
    Fs[n]? = some (.plain A l) → (zeroRec Fs fs)[n]? = fs[n]?
  | .plain _ _ :: _, _ :: _, 0, _, _, _ => rfl
  | .plain _ _ :: _, _ :: _, _ + 1, _, _, h => by
    simp only [zeroRec, List.getElem?_cons_succ]; exact zeroRec_plain (by simpa using h)
  | .recur _ _ _ _ :: _, _ :: _, 0, _, _, h => by simp at h
  | .recur _ _ _ _ :: _, _ :: _, _ + 1, _, _, h => by
    simp only [zeroRec, List.getElem?_cons_succ]; exact zeroRec_plain (by simpa using h)
  | [], _, _, _, _, h => by simp at h
  | .plain _ _ :: _, [], _, _, _, _ => rfl
  | .recur _ _ _ _ :: _, [], _, _, _, _ => rfl

/-- What `zeroRec` keeps of a field's value. -/
def fieldVal : Field → ZFSet.{u} → ZFSet.{u}
  | .plain _ _, x => x
  | .recur _ _ _ _, _ => empty

theorem zeroRec_nil : (Fs : List Field) → zeroRec Fs ([] : List ZFSet.{u}) = []
  | [] => rfl
  | .plain _ _ :: _ => rfl
  | .recur _ _ _ _ :: _ => rfl

theorem zeroRec_snoc {x : ZFSet.{u}} : {Fs : List Field} → {done : List ZFSet.{u}} → {F : Field} →
    Fs[done.length]? = some F → zeroRec Fs (done ++ [x]) = zeroRec Fs done ++ [fieldVal F x]
  | F' :: Fs, [], F, h => by
    simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    cases F' <;> simp only [List.nil_append, zeroRec, zeroRec_nil, fieldVal]
  | F' :: Fs, y :: done, F, h => by
    simp only [List.length_cons, List.getElem?_cons_succ] at h
    cases F' <;> simp only [List.cons_append, zeroRec, zeroRec_snoc h]
  | [], _, _, h => by simp at h

theorem zeroRec_take : {Fs : List Field} → {fs : List ZFSet.{u}} → {j : Nat} → fs.length ≤ j →
    zeroRec (Fs.take j) fs = zeroRec Fs fs
  | [], _, _, _ => by simp [zeroRec]
  | _ :: _, [], _, _ => by rw [zeroRec_nil, zeroRec_nil]
  | _ :: _, _ :: _, 0, h => by simp at h
  | .plain _ _ :: _, _ :: _, _ + 1, h => by
    simp only [List.take_succ_cons, zeroRec]; rw [zeroRec_take (by simp at h; omega)]
  | .recur _ _ _ _ :: _, _ :: _, _ + 1, h => by
    simp only [List.take_succ_cons, zeroRec]; rw [zeroRec_take (by simp at h; omega)]

theorem zeroed_sField : {Fs : List Field} → {fs : List ZFSet.{u}} →
    zeroed (Fs.map (sField H S)) fs = zeroRec Fs fs
  | .plain _ _ :: _, _ :: _ => by simp only [List.map_cons, sField, zeroed, zeroRec, zeroed_sField]
  | .recur _ _ _ _ :: _, _ :: _ => by simp only [List.map_cons, sField, zeroed, zeroRec, zeroed_sField]
  | [], _ => rfl
  | .plain _ _ :: _, [] => rfl
  | .recur _ _ _ _ :: _, [] => rfl

/-- A term at field position `j`, under `e` binders there, does not see the
recursive fields before it. -/
theorem interp_unused {C : Ctor} (hu : C.recursiveUnused) {j : Nat} (hj : j ≤ C.fields.length)
    {e : Nat} {t : Tm} (ht : (e, t) ∈ C.termsAt j) {fs : List ZFSet.{u}} (hl : fs.length = j)
    (bs R : List ZFSet.{u}) (hb : bs.length = e) :
    interp H S t (envOf (bs ++ fs.reverse ++ R)) =
      interp H S t (envOf (bs ++ (zeroRec C.fields fs).reverse ++ R)) := by
  have hz := zeroRec_length C.fields fs
  apply interp_occurs
  intro i hi
  simp only [List.append_assoc]
  by_cases hie : i < e
  · rw [envOf_append_lt (X := bs) (by omega), envOf_append_lt (X := bs) (by omega)]
  · rw [envOf_append_ge (X := bs) (by omega), envOf_append_ge (X := bs) (by omega)]
    have hi' : t.occurs (e + (i - bs.length)) = true := by rwa [hb, show e + (i - e) = i by omega]
    generalize i - bs.length = i' at hi' ⊢
    unfold envOf
    by_cases hij : i' < j
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp [hz]; omega),
        List.getElem?_reverse (by omega), List.getElem?_reverse (by omega)]
      simp only [hz]
      cases hF : C.fields[fs.length - 1 - i']? with
      | none => simp at hF; omega
      | some F =>
        cases F with
        | plain A l => rw [zeroRec_plain hF]
        | recur p Δ ys hh =>
          have := hu _ _ Δ ys hh hF j (by omega) hj _ ht
          have e' : e + (j - 1 - (fs.length - 1 - i')) = e + i' := by omega
          simp only at this
          rw [e', hi'] at this
          cases this
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp [hz]; omega)]
      simp only [List.length_reverse, hz]

theorem interp_unused₀ {C : Ctor} (hu : C.recursiveUnused) {j : Nat} (hj : j ≤ C.fields.length)
    {t : Tm} (ht : (0, t) ∈ C.termsAt j) {fs : List ZFSet.{u}} (hl : fs.length = j) (R : List ZFSet.{u}) :
    interp H S t (envOf (fs.reverse ++ R)) = interp H S t (envOf ((zeroRec C.fields fs).reverse ++ R)) := by
  simpa using interp_unused hu hj ht hl [] R rfl

theorem mem_termsAt_branch {C : Ctor} {j p : Nat} {Δ : List (Tm × Nat)} {ys : List Tm}
    (hF : C.fields[j]? = some (.recur p Δ ys hh)) {i : Nat} (hi : i < Δ.length) : (i, Δ[i].1) ∈ C.termsAt j := by
  simp only [Ctor.termsAt, hF]
  refine List.mem_append_left _ ?_
  have : (Δ.mapIdx fun i p => (i, p.1))[i]'(by simpa using hi) = (i, Δ[i].1) := by simp
  rw [← this]
  exact List.getElem_mem _

theorem mem_termsAt_index {C : Ctor} {j p : Nat} {Δ : List (Tm × Nat)} {ys : List Tm}
    (hF : C.fields[j]? = some (.recur p Δ ys hh)) {y : Tm} (hy : y ∈ ys) : (Δ.length, y) ∈ C.termsAt j := by
  simp only [Ctor.termsAt, hF]
  exact List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩)

/-- A field's type does not see the recursive fields before it. -/
theorem interp_fieldTy_unused {C : Ctor} (hu : C.recursiveUnused) {j : Nat} (hj : j < C.fields.length)
    {F : Field} (hF : C.fields[j]? = some F) {fs : List ZFSet.{u}} (hl : fs.length = j) (R : List ZFSet.{u})
    (k u lv : Nat) :
    interp H S (F.ty k u lv j) (envOf (fs.reverse ++ R)) =
      interp H S (F.ty k u lv j) (envOf ((zeroRec C.fields fs).reverse ++ R)) := by
  cases F with
  | plain A l =>
    have ht : (0, A) ∈ C.termsAt j := by simp [Ctor.termsAt, hF]
    simpa [Field.ty] using interp_unused₀ (H := H) (S := S) hu (Nat.le_of_lt hj) ht hl R
  | recur p Δ ys hh =>
    have hz := zeroRec_length C.fields fs
    have := interp_pis_congr (H := H) (S := S) (X₁ := fs.reverse ++ R) (X₂ := (zeroRec C.fields fs).reverse ++ R)
      (B := recHead k u p hh (j + Δ.length) ys) (lv := lv) Δ 0
      (fun i hi bs hbs => by
        have := interp_unused (H := H) (S := S) hu (Nat.le_of_lt hj) (mem_termsAt_branch hF hi) hl bs R
          (by omega)
        simpa only [List.append_assoc] using this)
      (fun bs hbs => by
        have e2 : ys.map (interp H S · (envOf (bs ++ (fs.reverse ++ R)))) =
            ys.map (interp H S · (envOf (bs ++ ((zeroRec C.fields fs).reverse ++ R)))) :=
          List.map_congr_left fun y hy => by
            have := interp_unused (H := H) (S := S) hu (Nat.le_of_lt hj) (mem_termsAt_index hF hy) hl bs R
              (by omega)
            simpa only [List.append_assoc] using this
        cases hh with
        | none =>
          simp only [recHead]
          rw [interp_apps, interp_apps, List.map_append, List.map_append]
          have e1 := paramVars_skip (H := H) (S := S) (X := bs ++ fs.reverse)
            (Y := bs ++ (zeroRec C.fields fs).reverse) (Z := R) (u := u) (j := j + Δ.length)
            (by simp [hz]) (by simp [hbs, hl]; omega)
          simp only [List.append_assoc] at e1
          rw [e1, e2]; rfl
        | some key =>
          obtain ⟨kI, iI, Ds⟩ := key
          simp only [recHead]
          rw [interp_apps, interp_apps, List.map_append, List.map_append, e2]
          congr 1; congr 1
          simp only [List.map_map]
          refine List.map_congr_left fun D _ => ?_
          simp only [Function.comp]
          rw [← List.append_assoc, ← List.append_assoc,
            interp_lift0 (M := bs ++ fs.reverse) (by simp [hbs, hl]; omega),
            interp_lift0 (M := bs ++ (zeroRec C.fields fs).reverse) (by simp [hbs, hz, hl]; omega)])
      [] rfl
    simpa [Field.ty] using this

section Decl

variable {S Sk : Glob → ZFSet.{u}} {sk : Sig} {k : Nat} {B : Block} {d : Decl}

/-- The parameters' values extend an environment of their context. -/
theorem envOk_params {a : List ZFSet.{u}} (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) :
    EnvOk H Sk d.paramCtx (envOf a.reverse) := by
  have := envOk_of_args (Γ := []) (pre := []) (S := Sk) (H := H) trivial ha
  simpa [Decl.paramCtx] using this

theorem args_iff_of_block {J : Jdg → Prop} (BW : BlockWith J sk k B) {d d' : Decl} (hd : d ∈ B) (hd' : d' ∈ B)
    {S' : Glob → ZFSet.{u}} {a : List ZFSet.{u}} :
    ArgsOk H S' [] a (d'.params.take d'.uniform) ↔ ArgsOk H S' [] a (d.params.take d.uniform) := by
  rw [BW.params_eq hd hd']

/-- A recursive field's indices fit, at every binders that fit. -/
theorem branch_args {a : List ZFSet.{u}} (ha : a.length = d.uniform) {ys : List Tm} :
    {Δ : List (Tm × Nat)} → {Γ : List Tm} → {j : Nat} → {L : List ZFSet.{u}} →
    BranchTyped (Valid H Sk) d Γ j Δ ys → EnvOk H Sk Γ (envOf (L ++ a.reverse)) → L.length = j →
    ∀ bs, BranchFit (semTele H Sk Δ) (L ++ a.reverse) bs →
      ArgsOk H Sk a (ys.map (interp H Sk · (envOf (bs.reverse ++ L ++ a.reverse)))) d.indices
  | [], Γ, j, L, hb, hΓ, hL, [], _ => by
    have hv := hb _ hΓ
    rw [paramVars_interp (H := H) (S := Sk) hL ha] at hv
    simpa using hv
  | (A, l) :: Δ, Γ, j, L, ⟨_, _, hb⟩, hΓ, hL, b :: bs, ⟨hbA, hbs⟩ => by
    have hΓ' : EnvOk H Sk (A :: Γ) (envOf ((b :: L) ++ a.reverse)) := by
      rw [List.cons_append, ← cons_envOf]; exact ⟨hΓ, hbA⟩
    have := branch_args ha hb hΓ' (by simp [hL]) bs hbs
    simpa using this

/-- A recursive field's binders' types are in the type's universe. -/
theorem branch_small {a : List ZFSet.{u}} {ys : List Tm} :
    {Δ : List (Tm × Nat)} → {Γ : List Tm} → {j : Nat} → {L : List ZFSet.{u}} →
    BranchTyped (Valid H Sk) d Γ j Δ ys → EnvOk H Sk Γ (envOf (L ++ a.reverse)) →
    SmallΔ (H.G (Hierarchy.index N d.level)) (semTele H Sk Δ) (L ++ a.reverse)
  | [], _, _, _, _, _ => trivial
  | (A, l) :: Δ, Γ, j, L, ⟨hA, hl, hbt⟩, hΓ => by
    have hAU : interp H Sk A (envOf (L ++ a.reverse)) ∈ₛ H.U l := by
      have := hA _ hΓ
      rwa [show interp H Sk (.sort l) _ = univCode l (H.U l) from rfl, El_univCode] at this
    refine ⟨H.U_sub hl hAU, fun b hb => ?_⟩
    have hΓ' : EnvOk H Sk (A :: Γ) (envOf ((b :: L) ++ a.reverse)) := by
      rw [List.cons_append, ← cons_envOf]; exact ⟨hΓ, hb⟩
    exact branch_small hbt hΓ'

/-- Walking a constructor's premises along fitting fields: the context stays
satisfied (with the recursive fields as `∅`), and each recursive field's
indices fit its member's, at every binders that fit. -/
theorem walk (hu : ∀ d' ∈ B, d'.uniform = d.uniform) {C : Ctor} {a : List ZFSet.{u}}
    {R : List ZFSet.{u} → ZFSet.{u} → Prop} {Rest : List Field} :
    {Fs P : List Field} → {Γ : List Tm} → {done fs : List ZFSet.{u}} →
    FieldsTyped (Valid H Sk) B d Γ P.length Fs → C.fields = P ++ Fs ++ Rest → done.length = P.length →
    EnvOk H Sk Γ (envOf ((zeroRec C.fields done).reverse ++ a.reverse)) → a.length = d.uniform →
    FieldsOk a R (Fs.map (sField H Sk)) (zeroRec C.fields done).reverse fs →
    EnvOk H Sk (fieldCtx Γ Fs) (envOf ((zeroRec C.fields (done ++ fs)).reverse ++ a.reverse)) ∧
    ∀ (i p : Nat) (Δ : List (Tm × Nat)) (ys : List Tm) hh, Fs[i]? = some (Field.recur p Δ ys hh) →
      ∃ dp, B[p]? = some dp ∧ ∀ bs,
      BranchFit (semTele H Sk Δ) ((zeroRec C.fields (done ++ fs.take i)).reverse ++ a.reverse) bs →
      ArgsOk H Sk a (ys.map (interp H Sk · (envOf (bs.reverse ++
        (zeroRec C.fields (done ++ fs.take i)).reverse ++ a.reverse)))) dp.indices
  | [], _, _, _, [], _, _, _, hΓ, _, _ => ⟨by simpa [fieldCtx] using hΓ, fun _ _ _ _ _ h => by simp at h⟩
  | .plain A l :: Fs, P, Γ, done, x :: fs, ⟨_, _, hFs⟩, hP, hd, hΓ, ha, ⟨hx, hfs⟩ => by
    have hget : C.fields[done.length]? = some (.plain A l) := by
      rw [hP, hd, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hΓ' : EnvOk H Sk (A :: Γ) (envOf ((zeroRec C.fields (done ++ [x])).reverse ++ a.reverse)) := by
      rw [zeroRec_snoc hget]
      simp only [fieldVal, List.reverse_append, List.reverse_singleton, List.cons_append,
        ← cons_envOf]
      exact ⟨hΓ, hx⟩
    have ih := walk hu (Rest := Rest) (P := P ++ [.plain A l]) (done := done ++ [x])
      (by simpa using hFs) (by simp [hP]) (by simp [hd]) hΓ' ha
      (by rw [zeroRec_snoc hget]; simpa [fieldVal] using hfs)
    refine ⟨by simpa [fieldCtx] using ih.1, fun i p Δ ys hh h => ?_⟩
    cases i with
    | zero => simp at h
    | succ i =>
      obtain ⟨dp, hp, h'⟩ := ih.2 i p Δ ys hh (by simpa using h)
      exact ⟨dp, hp, by simpa using h'⟩
  | .recur p Δ ys hh :: Fs, P, Γ, done, x :: fs, ⟨⟨dp, hp, _, hys⟩, hFs⟩, hP, hd, hΓ, ha, ⟨_, hfs⟩ => by
    have hget : C.fields[done.length]? = some (.recur p Δ ys hh) := by
      rw [hP, hd, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hΓ' : EnvOk H Sk (.top :: Γ) (envOf ((zeroRec C.fields (done ++ [x])).reverse ++ a.reverse)) := by
      rw [zeroRec_snoc hget]
      simp only [fieldVal, List.reverse_append, List.reverse_singleton, List.cons_append,
        ← cons_envOf]
      exact ⟨hΓ, (holds_propCode (p := True)).2 trivial⟩
    have ih := walk hu (Rest := Rest) (P := P ++ [.recur p Δ ys hh]) (done := done ++ [x])
      (by simpa using hFs) (by simp [hP]) (by simp [hd]) hΓ' ha
      (by rw [zeroRec_snoc hget]; simpa [fieldVal] using hfs)
    refine ⟨by simpa [fieldCtx] using ih.1, fun i p' Δ' ys' hh' h => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Field.recur.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨dp, hp, fun bs hbs => ?_⟩
      have hadp : a.length = dp.uniform := by rw [ha, hu dp (List.mem_of_getElem? hp)]
      have := branch_args hadp hys hΓ (by rw [List.length_reverse, zeroRec_length, hd]) bs
        (by simpa using hbs)
      simpa using this
    | succ i =>
      obtain ⟨dq, hq, h'⟩ := ih.2 i p' Δ' ys' hh' (by simpa using h)
      exact ⟨dq, hq, fun bs hbs => by simpa using h' bs (by simpa using hbs)⟩
  | .plain _ _ :: _, _, _, _, [], _, _, _, _, _, h => h.elim
  | .recur _ _ _ _ :: _, _, _, _, [], _, _, _, _, _, h => h.elim
  | [], _, _, _, _ :: _, _, _, _, _, _, h => h.elim

/-- Every plain field's type and every binder's type is in the type's universe. -/
theorem small_of (hl : ∀ d' ∈ B, d'.level = d.level) {C : Ctor} {a : List ZFSet.{u}} :
    {Fs P : List Field} → {Γ : List Tm} → {done : List ZFSet.{u}} →
    FieldsTyped (Valid H Sk) B d Γ P.length Fs → C.fields = P ++ Fs → done.length = P.length →
    EnvOk H Sk Γ (envOf ((zeroRec C.fields done).reverse ++ a.reverse)) →
    Small a (H.G (Hierarchy.index N d.level)) (Fs.map (sField H Sk)) (zeroRec C.fields done).reverse
  | [], _, _, _, _, _, _, _ => trivial
  | .plain A l :: Fs, P, Γ, done, ⟨hA, hl', hFs⟩, hP, hd, hΓ => by
    have hget : C.fields[done.length]? = some (.plain A l) := by
      rw [hP, hd, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hAU : interp H Sk A (envOf ((zeroRec C.fields done).reverse ++ a.reverse)) ∈ₛ H.U l := by
      have := hA _ hΓ
      rwa [show interp H Sk (.sort l) _ = univCode l (H.U l) from rfl, El_univCode] at this
    refine ⟨H.U_sub hl' hAU, fun x hx => ?_⟩
    have hΓ' : EnvOk H Sk (A :: Γ) (envOf ((zeroRec C.fields (done ++ [x])).reverse ++ a.reverse)) := by
      rw [zeroRec_snoc hget]
      simp only [fieldVal, List.reverse_append, List.reverse_singleton, List.cons_append,
        ← cons_envOf]
      exact ⟨hΓ, hx⟩
    have := small_of hl (P := P ++ [.plain A l]) (done := done ++ [x])
      (by simpa using hFs) (by simp [hP]) (by simp [hd]) hΓ'
    rw [zeroRec_snoc hget] at this
    simpa [fieldVal] using this
  | .recur p Δ ys hh :: Fs, P, Γ, done, ⟨⟨dp, hp, _, hys⟩, hFs⟩, hP, hd, hΓ => by
    have hget : C.fields[done.length]? = some (.recur p Δ ys hh) := by
      rw [hP, hd, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hsm := branch_small hys hΓ
    rw [hl dp (List.mem_of_getElem? hp)] at hsm
    refine ⟨hsm, ?_⟩
    have hΓ' : EnvOk H Sk (.top :: Γ) (envOf ((zeroRec C.fields (done ++ [empty])).reverse ++ a.reverse)) := by
      rw [zeroRec_snoc hget]
      simp only [fieldVal, List.reverse_append, List.reverse_singleton, List.cons_append,
        ← cons_envOf]
      exact ⟨hΓ, (holds_propCode (p := True)).2 trivial⟩
    have := small_of hl (P := P ++ [.recur p Δ ys hh]) (done := done ++ [empty])
      (by simpa using hFs) (by simp [hP]) (by simp [hd]) hΓ'
    rw [zeroRec_snoc hget] at this
    simpa [fieldVal] using this

theorem semCtors_get {S : Glob → ZFSet.{u}} {q : Nat} {C' : SCtor.{u}}
    (h : (semCtors H S B)[q]? = some C') :
    ∃ j c C dj, B[j]? = some dj ∧ dj.ctors[c]? = some C ∧ q = B.offset j + c ∧
      C' = sCtor H S j c C := by
  simp only [semCtors, List.getElem?_map] at h
  cases hq : B.ctors[q]? with
  | none => simp [hq] at h
  | some e =>
    obtain ⟨j, c, C⟩ := e
    simp only [hq, Option.map_some, Option.some.injEq] at h
    obtain ⟨dj, hj, hc, hq'⟩ := Block.ctors_get_inv hq
    exact ⟨j, c, C, dj, hj, hc, hq', h.symm⟩

/-- A constructor of a block is found from its member and its number there. -/
theorem semCtors_tagged {S : Glob → ZFSet.{u}} : Tagged (semCtors H S B) := by
  intro q q' C C' h h' hm ht
  obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := semCtors_get h
  obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := semCtors_get h'
  simp only [sCtor] at hm ht
  rw [hm, ht]

theorem semCtors_at {S : Glob → ZFSet.{u}} {i c : Nat} {C : Ctor} (hi : B[i]? = some d)
    (hc : d.ctors[c]? = some C) :
    (semCtors H S B)[B.offset i + c]? = some (sCtor H S i c C) := by
  simp [semCtors, Block.ctors_get hi hc]

/-- At parameters that fit, every constructor's plain fields are small. -/
theorem smalls (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {a : List ZFSet.{u}}
    (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) :
    ∀ (q : Nat) (C : SCtor.{u}), (semCtors H Sk B)[q]? = some C →
      Small a (H.G (Hierarchy.index N d.level)) C.fields [] := by
  intro q C' h
  obtain ⟨j, c, C, dj, hj, hc, -, rfl⟩ := semCtors_get h
  have hdj := List.mem_of_getElem? hj
  have hC := List.mem_of_getElem? hc
  have := small_of (d := dj) (fun d' hd' => BW.level_eq hdj hd') (C := C) (P := []) (done := [])
    ((BW.decls dj hdj).fields C hC) rfl rfl
    (by simpa [zeroRec_nil] using envOk_params ((args_iff_of_block BW hd hdj).2 ha))
  rw [BW.level_eq hd hdj] at this
  simpa [sCtor, zeroRec_nil] using this

/-- At parameters that fit, the family is a set. -/
theorem bounded (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {a : List ZFSet.{u}}
    (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) : Bounded (semCtors H Sk B) a :=
  bounded_of (H.isUniverse _ (H.indexLt d.level)) (smalls BW hd ha)

/-- Data-Form, in sets. -/
theorem dataCode_mem (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {a : List ZFSet.{u}}
    (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) (i : Nat) (xs : List ZFSet.{u}) :
    dataCode (semCtors H Sk B) a k i xs ∈ₛ H.U d.level := by
  have hU : H.U d.level = H.G (Hierarchy.index N d.level) := by
    unfold Hierarchy.U; simp [Nat.pos_iff_ne_zero.1 (BW.decls d hd).level_pos]
  rw [hU]
  have hG := H.isUniverse _ (H.indexLt d.level)
  have hs := smalls BW hd ha
  exact hG.pair_mem (hG.pair_mem (hG.nat_mem 4) (hG.pair_mem (hG.pair_mem (hG.nat_mem k) (hG.nat_mem i))
    (label_mem hG hs))) (famSet_mem hG hs xs)

/-- The type of member `p` of declaration `k` at parameters `a` and indices
`ys`, read with the meanings `S`: its type former's, or for a nested
occurrence `(kI, iI, Ds)`, `I` at `Ds` (Rule [Data-Nested]). -/
noncomputable def mset (H : Hierarchy.{u} N) (S : Glob → ZFSet.{u}) (k p : Nat) (a : List ZFSet.{u}) :
    Option (Nat × Nat × List Tm) → List ZFSet.{u} → ZFSet.{u}
  | none, ys => apps (S (.data k p)) (a ++ ys)
  | some (kI, iI, Ds), ys => apps (S (.data kI iI)) (Ds.map (interp H S · (envOf a.reverse)) ++ ys)

/-! ### The whole signature around a declaration -/

variable (hglob : ∀ g, g.decl = k → S g = meaning H Sk k B g)
  (hbelow : ∀ g, g.decl < k → S g = Sk g)
include hglob hbelow

omit hglob in
theorem interp_decl {t : Tm} (ht : t.globsBelow k) (ρ : Nat → ZFSet.{u}) :
    interp H S t ρ = interp H Sk t ρ :=
  interp_globs H S hbelow t ht ρ

omit hglob in
theorem semTele_decl {Δ : List (Tm × Nat)} (hΔ : ∀ p ∈ Δ, p.1.globsBelow k) :
    semTele H S Δ = semTele H Sk Δ :=
  List.map_congr_left fun p hp => funext fun _ => interp_decl hbelow (hΔ p hp) _

omit hbelow in
theorem apps_data {i : Nat} (hi : B[i]? = some d) {vs : List ZFSet.{u}} (htop : ∀ v ∈ vs, v ∈ₛ top H)
    (hl : vs.length = d.params.length) :
    apps (S (.data k i)) vs = dataCode (semCtors H Sk B) (vs.take d.uniform) k i (nat i :: vs.drop d.uniform) := by
  rw [hglob _ rfl]
  simp only [meaning, hi]
  rw [← hl, apps_curry _ vs htop]

omit hbelow in
theorem apps_ctor {i c : Nat} (hi : B[i]? = some d) {C : Ctor} (hc : d.ctors[c]? = some C) {ps fs : List ZFSet.{u}}
    (htop : ∀ v ∈ ps ++ fs, v ∈ₛ top H) (hps : ps.length = d.uniform)
    (hfs : fs.length = C.fields.length) : apps (S (.ctor k i c)) (ps ++ fs) = val c fs := by
  have hl : (ps ++ fs).length = d.uniform + ((d.ctors[c]?.map fun C => C.fields.length).getD 0) := by
    simp [hc, hps, hfs]
  rw [hglob _ rfl]
  simp only [meaning, hi]
  rw [← hl, apps_curry _ _ htop]
  congr 1
  rw [← hps, List.drop_left]

omit hglob in
/-- A member of the block at its own parameters, read in an environment past
them. -/
theorem interp_dataApp {p u : Nat} {ys : List Tm} (hys : ∀ y ∈ ys, y.globsBelow k) {a L : List ZFSet.{u}} {n : Nat}
    (hL : L.length = n) (ha : a.length = u) :
    interp H S (Tm.apps (.glob (.data k p)) (paramVars u n ++ ys)) (envOf (L ++ a.reverse)) =
      apps (S (.data k p)) (a ++ ys.map (interp H Sk · (envOf (L ++ a.reverse)))) := by
  rw [interp_apps, List.map_append, paramVars_interp (H := H) (S := S) hL ha,
    List.map_congr_left fun y hy => interp_decl hbelow (hys y hy) _]
  rfl

omit hglob in
/-- A recursive field's target type, read where the fields before it are
`L`, is its target's type at the parameters `a` (`mset`). -/
theorem interp_recHead {p u : Nat} {hh : Option (Nat × Nat × List Tm)} {ys : List Tm}
    (hys : ∀ y ∈ ys, y.globsBelow k) {a L : List ZFSet.{u}} {n : Nat} (hL : L.length = n) (ha : a.length = u) :
    interp H S (recHead k u p hh n ys) (envOf (L ++ a.reverse)) =
      mset H S k p a hh (ys.map (interp H Sk · (envOf (L ++ a.reverse)))) := by
  cases hh with
  | none => exact interp_dataApp hbelow hys hL ha
  | some key =>
    obtain ⟨kI, iI, Ds⟩ := key
    simp only [recHead]
    rw [mset, interp_apps, List.map_append, List.map_map,
      List.map_congr_left fun y hy => interp_decl hbelow (hys y hy) _]
    congr 2
    refine List.map_congr_left fun D _ => ?_
    exact interp_lift0 hL

omit hglob in
/-- Fields fitting a constructor's telescope fit its fields in sets, with `R`
holding of each recursive field's value, at binders that fit, that is in its
target's type at its indices. -/
theorem fieldsFit (DW : DeclWith (Valid H Sk) k B d) {C : Ctor} (hC : C ∈ d.ctors)
    {a : List ZFSet.{u}} (ha : a.length = d.uniform) {R : List ZFSet.{u} → ZFSet.{u} → Prop} {Rest : List Field} :
    {Fs P : List Field} → {done fs : List ZFSet.{u}} → C.fields = P ++ Fs ++ Rest → done.length = P.length →
    TeleFit H S (done.reverse ++ a.reverse) (fieldsTele k d P.length Fs) fs →
    (∀ (i p : Nat) (Δ : List (Tm × Nat)) (ys : List Tm) hh (bs : List ZFSet.{u}) (x : ZFSet.{u}),
      Fs[i]? = some (Field.recur p Δ ys hh) →
      BranchFit (semTele H Sk Δ) ((zeroRec C.fields (done ++ fs.take i)).reverse ++ a.reverse) bs →
      x ∈ₛ El (mset H S k p a hh (ys.map (interp H Sk · (envOf (bs.reverse ++
        (zeroRec C.fields (done ++ fs.take i)).reverse ++ a.reverse))))) →
      R (nat p :: ys.map (interp H Sk · (envOf (bs.reverse ++ (zeroRec C.fields (done ++ fs.take i)).reverse ++
        a.reverse)))) x) →
    FieldsOk a R (Fs.map (sField H Sk)) (zeroRec C.fields done).reverse fs
  | [], _, _, [], _, _, _, _ => trivial
  | .plain A l :: Fs, P, done, x :: fs, hP, hd, ⟨hx, h⟩, hR => by
    have hA : A.globsBelow k := (DW.inScope.2 C hC).2 (.plain A l) (by rw [hP]; simp)
    have hget : C.fields[done.length]? = some (.plain A l) := by
      rw [hP, hd, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hj : done.length ≤ C.fields.length := by rw [hP, hd]; simp
    refine ⟨?_, ?_⟩
    · show x ∈ₛ El (interp H Sk A (envOf ((zeroRec C.fields done).reverse ++ a.reverse)))
      rw [← interp_unused₀ (DW.unused C hC) hj (by simp [Ctor.termsAt, hget]) rfl, ← interp_decl hbelow hA]
      exact hx
    · have := fieldsFit DW hC ha (Rest := Rest) (Fs := Fs) (P := P ++ [.plain A l]) (done := done ++ [x])
        (by simp [hP]) (by simp [hd]) (by simpa [fieldsTele] using h) (fun i p Δ ys hh bs y hi hbs hy => by
          have := hR (i + 1) p Δ ys hh bs y (by simpa using hi) (by simpa using hbs) (by simpa using hy)
          simpa using this)
      rw [zeroRec_snoc hget] at this
      simpa [fieldVal] using this
  | .recur p Δ ys hh :: Fs, P, done, x :: fs, hP, hd, ⟨hx, h⟩, hR => by
    have hsc : (∀ q ∈ Δ, q.1.globsBelow k) ∧ ∀ y ∈ ys, y.globsBelow k :=
      (DW.inScope.2 C hC).2 (.recur p Δ ys hh) (by rw [hP]; simp)
    have hget : C.fields[P.length]? = some (.recur p Δ ys hh) := by
      rw [hP, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hj : P.length < C.fields.length := by rw [hP]; simp
    refine ⟨?_, ?_⟩
    · rw [interp_fieldTy_unused (DW.unused C hC) hj hget hd] at hx
      simp only [Field.ty] at hx
      rw [mem_El_pis (Or.inr (Nat.pos_iff_ne_zero.1 DW.level_pos)), semTele_decl hbelow hsc.1] at hx
      refine Fun.mono_fit (fun bs y hbs hy => ?_) hx
      rw [show bs.reverse ++ ((zeroRec C.fields done).reverse ++ a.reverse) =
          (bs.reverse ++ (zeroRec C.fields done).reverse) ++ a.reverse by simp,
        interp_recHead hbelow hsc.2 (n := P.length + Δ.length)
          (by simp [zeroRec_length, hbs.length, hd, semTele]; omega) ha] at hy
      have := hR 0 p Δ ys hh bs y rfl (by simpa using hbs) (by simpa using hy)
      simpa [idxs] using this
    · have := fieldsFit DW hC ha (Rest := Rest) (Fs := Fs) (P := P ++ [.recur p Δ ys hh]) (done := done ++ [x])
        (by simp [hP]) (by simp [hd]) (by simpa [fieldsTele] using h) (fun i p' Δ' ys' hh' bs y hi hbs hy => by
          have := hR (i + 1) p' Δ' ys' hh' bs y (by simpa using hi) (by simpa using hbs) (by simpa using hy)
          simpa using this)
      rw [zeroRec_snoc (by rw [hd]; exact hget)] at this
      simpa [fieldVal] using this
  | .plain _ _ :: _, _, _, [], _, _, h, _ => h.elim
  | .recur _ _ _ _ :: _, _, _, [], _, _, h, _ => h.elim
  | [], _, _, _ :: _, _, _, h, _ => h.elim

omit hglob in
theorem params_congr (DW : DeclWith (Valid H Sk) k B d) {pre a : List ZFSet.{u}} {n : Nat} :
    ArgsOk H S pre a (d.params.take n) ↔ ArgsOk H Sk pre a (d.params.take n) :=
  ArgsOk.congr fun p hp ρ => interp_decl hbelow (DW.inScope.1 p (List.mem_of_mem_take hp)) ρ

omit hglob in
theorem indices_congr (DW : DeclWith (Valid H Sk) k B d) {pre a : List ZFSet.{u}} :
    ArgsOk H S pre a d.indices ↔ ArgsOk H Sk pre a d.indices :=
  ArgsOk.congr fun p hp ρ => interp_decl hbelow (DW.inScope.1 p (List.mem_of_mem_drop hp)) ρ

omit hbelow in
/-- A value of member `i`'s type former at fitting indices is in the family at
`nat i` and those indices. -/
theorem member_of_El (BW : BlockWith (Valid H Sk) sk k B) {i : Nat} (hi : B[i]? = some d) {a ys : List ZFSet.{u}}
    {x : ZFSet.{u}} (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) (hys : ArgsOk H Sk a ys d.indices) :
    x ∈ₛ El (apps (S (.data k i)) (a ++ ys)) ↔ Member (semCtors H Sk B) a (nat i :: ys) x := by
  have hd := List.mem_of_getElem? hi
  have DW := BW.decls d hd
  have hal : a.length = d.uniform := by
    rw [ha.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
  have htop : ∀ v ∈ a ++ ys, v ∈ₛ top H := fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · exact ha.top v hv
    · exact hys.top v hv
  have hlen : (a ++ ys).length = d.params.length := by
    rw [List.length_append, hal, hys.length, Decl.indices, List.length_drop]
    have := DW.uniform_le; omega
  rw [apps_data hglob hi htop hlen, El_dataCode, List.take_left' hal, List.drop_left' hal]
  exact mem_famSet (bounded BW hd ha)

/-- At the parameters `a`, the values of each nested member of the block, in
its family, are its type's: the correspondence of Rule [Data-Nested]
(`Proofs/Nested.lean`). -/
def NestedSound (H : Hierarchy.{u} N) (S Sk : Glob → ZFSet.{u}) (k : Nat) (B : Block) (a : List ZFSet.{u}) : Prop :=
  ∀ p dp key, B[p]? = some dp → dp.key = some key → ∀ ys, ArgsOk H Sk a ys dp.indices → ∀ x,
    x ∈ₛ El (mset H S k p a (some key) ys) ↔ Member (semCtors H Sk B) a (nat p :: ys) x

omit hbelow in
/-- A value of member `p`'s type at fitting indices is in the family at
`nat p` and those indices. -/
theorem member_iff_mset (BW : BlockWith (Valid H Sk) sk k B) {a : List ZFSet.{u}} (hN : NestedSound H S Sk k B a)
    {p : Nat} {dp : Decl} (hp : B[p]? = some dp) {ys : List ZFSet.{u}} {x : ZFSet.{u}}
    (ha : ArgsOk H Sk [] a (dp.params.take dp.uniform)) (hys : ArgsOk H Sk a ys dp.indices) :
    x ∈ₛ El (mset H S k p a dp.key ys) ↔ Member (semCtors H Sk B) a (nat p :: ys) x := by
  cases hk : dp.key with
  | none => exact member_of_El hglob BW hp ha hys
  | some key => exact hN p dp key hp hk ys hys x

omit hglob hbelow in
/-- A nested member has no indices. -/
theorem nested_no_indices {J : Jdg → Prop} (BW : BlockWith J sk k B) (hd : d ∈ B)
    {key : Nat × Nat × List Tm} (hk : d.key = some key) : d.indices = [] := by
  cases hn : d.nest with
  | none => simp [Decl.key, hn] at hk
  | some M =>
    obtain ⟨BI, dI, hw⟩ := BW.nested d hd M hn
    simp [Decl.indices, hw.own_indices]

/-- Data-Ctor, in sets: fields fitting a constructor of member `i` are the
family's fields, and its result's indices fit. -/
theorem ctorFacts (BW : BlockWith (Valid H Sk) sk k B) {i : Nat} (hi : B[i]? = some d) {C : Ctor} (hC : C ∈ d.ctors)
    {a fs : List ZFSet.{u}} (hN : NestedSound H S Sk k B a) (ha : ArgsOk H S [] a (d.params.take d.uniform))
    (hfs : ArgsOk H S a fs (C.tele k d)) :
    FieldsOk a (Member (semCtors H Sk B) a) (C.fields.map (sField H Sk)) [] fs ∧
      ArgsOk H Sk a (C.result.map (interp H Sk · (envOf ((zeroRec C.fields fs).reverse ++ a.reverse))))
        d.indices := by
  have hd := List.mem_of_getElem? hi
  have DW := BW.decls d hd
  have hal : a.length = d.uniform := by
    rw [ha.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
  have ha' := (params_congr hbelow DW).1 ha
  have hfs' : TeleFit H S (([] : List ZFSet.{u}).reverse ++ a.reverse) (fieldsTele k d ([] : List Field).length C.fields) fs := by
    simpa [Ctor.tele] using hfs.teleFit
  have plain := fieldsFit hbelow DW hC hal (R := fun _ _ => True) (Rest := []) (P := []) (done := [])
    (by simp) rfl hfs' (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  have w := walk (fun d' hd' => BW.uniform_eq hd hd') (C := C) (P := []) (done := []) (R := fun _ _ => True)
    (Rest := []) (DW.fields C hC) (by simp) rfl (by simpa [zeroRec_nil] using envOk_params ha') hal
    (by simpa [zeroRec_nil] using plain)
  refine ⟨?_, ?_⟩
  · have := fieldsFit hbelow DW hC hal (R := Member (semCtors H Sk B) a) (Rest := []) (P := [])
      (done := []) (by simp) rfl hfs' (fun i' p Δ ys hh bs x hi' hbs hx => by
        obtain ⟨dp, hp, hfit⟩ := w.2 i' p Δ ys hh hi'
        obtain ⟨dp', hp', rfl⟩ := (DW.fields C hC).head_key p Δ ys hh (List.mem_of_getElem? hi')
        rw [hp] at hp'; cases hp'
        have hdp := List.mem_of_getElem? hp
        exact (member_iff_mset hglob BW hN hp ((args_iff_of_block BW hd hdp).2 ha') (hfit bs hbs)).1 hx)
    simpa [sCtor, zeroRec_nil] using this
  · have hres := DW.result C hC _ w.1
    rw [paramVars_interp (H := H) (S := Sk) (by simp [zeroRec_length, plain.length]) hal] at hres
    simpa using hres

omit hglob in
/-- Fields fitting a constructor's telescope fit its fields in sets, with `R`
holding of each recursive field's value that is in its target's type at
fitting indices. -/
theorem fieldsOk_of_fit (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {C : Ctor} (hC : C ∈ d.ctors)
    {a fs : List ZFSet.{u}} (ha : ArgsOk H Sk [] a (d.params.take d.uniform))
    (hfs : TeleFit H S a.reverse (C.tele k d) fs) {R : List ZFSet.{u} → ZFSet.{u} → Prop}
    (hR : ∀ p dp ys y, B[p]? = some dp → ArgsOk H Sk a ys dp.indices →
      y ∈ₛ El (mset H S k p a dp.key ys) → R (nat p :: ys) y) :
    FieldsOk a R (C.fields.map (sField H Sk)) [] fs := by
  have DW := BW.decls d hd
  have hal : a.length = d.uniform := by
    rw [ha.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
  have hfs' : TeleFit H S (([] : List ZFSet.{u}).reverse ++ a.reverse)
      (fieldsTele k d ([] : List Field).length C.fields) fs := by
    simpa [Ctor.tele] using hfs
  have plain := fieldsFit hbelow DW hC hal (R := fun _ _ => True) (Rest := []) (P := []) (done := [])
    (by simp) rfl hfs' (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  have w := walk (fun d' hd' => BW.uniform_eq hd hd') (C := C) (P := []) (done := []) (R := fun _ _ => True)
    (Rest := []) (DW.fields C hC) (by simp) rfl (by simpa [zeroRec_nil] using envOk_params ha) hal
    (by simpa [zeroRec_nil] using plain)
  have := fieldsFit hbelow DW hC hal (R := R) (Rest := []) (P := []) (done := []) (by simp) rfl hfs'
    (fun i' p Δ ys hh bs x hi' hbs hx => by
      obtain ⟨dp, hp, hfit⟩ := w.2 i' p Δ ys hh hi'
      obtain ⟨dp', hp', rfl⟩ := (DW.fields C hC).head_key p Δ ys hh (List.mem_of_getElem? hi')
      rw [hp] at hp'; cases hp'
      exact hR p dp _ x hp (hfit bs hbs) hx)
  simpa [zeroRec_nil] using this

omit hglob hbelow in
/-- Every field that fits lies in the largest universe. -/
theorem fields_top {G : ZFSet.{u}} (hGi : ∀ x, x ∈ₛ G → x ∈ₛ top H) (hG : IsUniverse G)
    {a : List ZFSet.{u}} {R : List ZFSet.{u} → ZFSet.{u} → Prop} (hR : ∀ ys x, R ys x → x ∈ₛ G) :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → Small a G Fs pre → FieldsOk a R Fs pre fs →
    ∀ v ∈ fs, v ∈ₛ top H
  | [], _, [], _, _ => fun _ h => absurd h List.not_mem_nil
  | .plain _ _ :: _, _, x :: _, ⟨hA, hs⟩, ⟨hx, hf⟩ => fun v hv => by
    rcases List.mem_cons.1 hv with e | hv
    · subst e; exact hGi _ (hG.trans _ _ (hG.snd_mem hA) hx)
    · exact fields_top hGi hG hR (hs x hx) hf v hv
  | .recur _ _ _ :: _, _, x :: _, ⟨hΔ, hs⟩, ⟨hx, hf⟩ => fun v hv => by
    rcases List.mem_cons.1 hv with e | hv
    · subst e; exact hGi _ (fun_mem hG hΔ (fun _ y h => hR _ _ h) hx)
    · exact fields_top hGi hG hR hs hf v hv

omit hglob hbelow in
theorem level_top {x : ZFSet.{u}}
    (hx : x ∈ₛ H.G (Hierarchy.index N d.level)) : x ∈ₛ top H := by
  have hN : N - 1 < N := by have := H.pos; omega
  exact H.mono (by unfold Hierarchy.index; omega) hN hx

omit hglob hbelow in
/-- The fields of a value of the family lie in the largest universe. -/
theorem member_fields_top (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {a fs : List ZFSet.{u}}
    (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) {c : Nat} {C : SCtor.{u}}
    (hc : (semCtors H Sk B)[c]? = some C) (hf : FieldsOk a (Member (semCtors H Sk B) a) C.fields [] fs) :
    ∀ v ∈ fs, v ∈ₛ top H := by
  have hG := H.isUniverse _ (H.indexLt d.level)
  have hs := smalls BW hd ha
  let ⟨X, hX, hXm⟩ := exists_bound hG hs
  exact fields_top (fun _ hx => level_top (d := d) hx) hG
    (fun ys x hx => hG.trans _ _ hX (hXm ys x hx)) (hs c C hc) hf

omit hglob hbelow in
/-- A value of the family lies in the largest universe. -/
theorem member_top (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {a : List ZFSet.{u}}
    (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) {ys : List ZFSet.{u}} {y : ZFSet.{u}}
    (h : Member (semCtors H Sk B) a ys y) : y ∈ₛ top H := by
  have hG := H.isUniverse _ (H.indexLt d.level)
  let ⟨X, hX, hXm⟩ := exists_bound hG (smalls BW hd ha)
  exact level_top (d := d) (hG.trans _ _ hX (hXm ys y h))

omit hglob in
/-- Fields that fit the first `j` of a constructor's: as the fields after
them see them, they are a shape, and a recursive field number `j`'s indices
fit its member's after them, at every binders that fit. -/
theorem prefixFacts (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {C : Ctor} (hC : C ∈ d.ctors) {j : Nat}
    (hj : j < C.fields.length) {a bs : List ZFSet.{u}}
    (ha : ArgsOk H S [] a (d.params.take d.uniform)) (hbs : ArgsOk H S a bs ((C.tele k d).take j)) :
    ShapeOk a ((C.fields.map (sField H Sk)).take j) [] (zeroRec C.fields bs) ∧
    ∀ p Δ ys hh, C.fields[j]? = some (Field.recur p Δ ys hh) → ∃ dp, B[p]? = some dp ∧ ∀ cs,
      BranchFit (semTele H Sk Δ) ((zeroRec C.fields bs).reverse ++ a.reverse) cs →
      ArgsOk H Sk a (ys.map (interp H Sk · (envOf (cs.reverse ++ (zeroRec C.fields bs).reverse ++
        a.reverse)))) dp.indices := by
  have DW := BW.decls d hd
  have hal : a.length = d.uniform := by
    rw [ha.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
  have ha' := (params_congr hbelow DW).1 ha
  have hbs' : TeleFit H S (([] : List ZFSet.{u}).reverse ++ a.reverse)
      (fieldsTele k d ([] : List Field).length (C.fields.take j)) bs := by
    rw [Ctor.tele, fieldsTele_take] at hbs; simpa using hbs.teleFit
  have hsplit : C.fields = [] ++ C.fields.take j ++ C.fields.drop j := by simp
  have plain := fieldsFit hbelow DW hC hal (R := fun _ _ => True) (Rest := C.fields.drop j) (P := [])
    (done := []) hsplit rfl hbs' (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  have FT := FieldsTyped.append (Fs := C.fields.take j) (R := C.fields.drop j)
    (by rw [List.take_append_drop]; exact DW.fields C hC)
  have w := walk (fun d' hd' => BW.uniform_eq hd hd') (C := C) (R := fun _ _ => True)
    (Rest := C.fields.drop j) (P := []) (done := []) FT.1
    hsplit rfl (by simpa [zeroRec_nil] using envOk_params ha') hal (by simpa [zeroRec_nil] using plain)
  have hbl : bs.length = j := by
    rw [hbs.length, List.length_take, Ctor.tele, fieldsTele_length]; omega
  refine ⟨?_, fun p Δ ys hh hF => ?_⟩
  · have := shapeOk_zeroed plain
    rw [zeroed_sField, zeroRec_take (by omega)] at this
    have e1 : (C.fields.map (sField H Sk)).take j = (C.fields.take j).map (sField H Sk) := by
      simp [List.map_take]
    rw [e1]
    simpa [zeroRec_nil] using this
  · have hdrop : C.fields.drop j = .recur p Δ ys hh :: C.fields.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hj]
      congr 1
      exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hF)
    have h2 := FT.2
    rw [hdrop] at h2
    simp only [List.length_take, Nat.zero_add, Nat.min_eq_left (Nat.le_of_lt hj)] at h2
    obtain ⟨⟨dp, hp, -, hys⟩, -⟩ := h2
    refine ⟨dp, hp, fun cs hcs => ?_⟩
    have hadp : a.length = dp.uniform := by rw [hal, BW.uniform_eq hd (List.mem_of_getElem? hp)]
    have := branch_args hadp hys w.1 (by simp [zeroRec_length, hbl]) cs (by simpa using hcs)
    simpa using this

omit hbelow in
/-- A recursive field's type, at two parameters with the same label, is the
same when the label's records of it agree. -/
theorem interp_recur_eq (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {p : Nat} {dp : Decl}
    (hp : B[p]? = some dp) {ys : List Tm} (hys : ∀ y ∈ ys, y.globsBelow k)
    (hbelow : ∀ g, g.decl < k → S g = Sk g) {lv : Nat} (hlv : lv ≠ 0)
    {a a' : List ZFSet.{u}} (ha : ArgsOk H Sk [] a (d.params.take d.uniform))
    (ha' : ArgsOk H Sk [] a' (d.params.take d.uniform))
    (hl : label (semCtors H Sk B) a = label (semCtors H Sk B) a') :
    (Δ : List (Tm × Nat)) → (∀ q ∈ Δ, q.1.globsBelow k) → (n : Nat) → (L L' : List ZFSet.{u}) →
    L.length = n → L'.length = n →
    (∀ bs, BranchFit (semTele H Sk Δ) (L ++ a.reverse) bs →
      ArgsOk H Sk a (ys.map (interp H Sk · (envOf (bs.reverse ++ L ++ a.reverse)))) dp.indices) →
    (∀ bs, BranchFit (semTele H Sk Δ) (L' ++ a'.reverse) bs →
      ArgsOk H Sk a' (ys.map (interp H Sk · (envOf (bs.reverse ++ L' ++ a'.reverse)))) dp.indices) →
    recCode (semCtors H Sk B) a (fun E => nat p :: ys.map (interp H Sk · (envOf E))) (semTele H Sk Δ)
        (L ++ a.reverse) =
      recCode (semCtors H Sk B) a' (fun E => nat p :: ys.map (interp H Sk · (envOf E))) (semTele H Sk Δ)
        (L' ++ a'.reverse) →
    interp H S (pis Δ (Tm.apps (.glob (.data k p)) (paramVars d.uniform (n + Δ.length) ++ ys)) lv)
        (envOf (L ++ a.reverse)) =
      interp H S (pis Δ (Tm.apps (.glob (.data k p)) (paramVars d.uniform (n + Δ.length) ++ ys)) lv)
        (envOf (L' ++ a'.reverse))
  | [], _, n, L, L', hL, hL', f, f', hr => by
    have hdp := List.mem_of_getElem? hp
    have DWp := BW.decls dp hdp
    have hal : a.length = d.uniform := by
      rw [ha.length, List.length_take]; exact Nat.min_eq_left (BW.decls d hd).uniform_le
    have hal' : a'.length = d.uniform := by
      rw [ha'.length, List.length_take]; exact Nat.min_eq_left (BW.decls d hd).uniform_le
    have hu : dp.uniform = d.uniform := BW.uniform_eq hd hdp
    have hf := f [] trivial
    have hf' := f' [] trivial
    simp only [List.reverse_nil, List.nil_append] at hf hf'
    simp only [pis, List.length_nil, Nat.add_zero]
    rw [interp_dataApp hbelow hys hL hal, interp_dataApp hbelow hys hL' hal']
    have hap : ∀ b, ArgsOk H Sk [] b (d.params.take d.uniform) → ArgsOk H Sk [] b (dp.params.take dp.uniform) :=
      fun b h => (args_iff_of_block BW hd hdp).2 h
    have htop : ∀ (b ys' : List ZFSet.{u}), ArgsOk H Sk [] b (d.params.take d.uniform) →
        ArgsOk H Sk b ys' dp.indices → ∀ v ∈ b ++ ys', v ∈ₛ top H := fun b ys' h1 h2 v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact h1.top v hv
      · exact h2.top v hv
    have hlen : ∀ (b ys' : List ZFSet.{u}), b.length = d.uniform → ArgsOk H Sk b ys' dp.indices →
        (b ++ ys').length = dp.params.length := fun b ys' h1 h2 => by
      rw [List.length_append, h1, h2.length, Decl.indices, List.length_drop, ← hu]
      have := DWp.uniform_le; omega
    rw [apps_data hglob hp (htop _ _ ha hf) (hlen _ _ hal hf), apps_data hglob hp (htop _ _ ha' hf') (hlen _ _ hal' hf'),
      hu, List.take_left' hal, List.drop_left' hal, List.take_left' hal', List.drop_left' hal']
    simp only [recCode, semTele, List.map_nil] at hr
    unfold dataCode
    rw [hl, hr]
  | (A, l) :: Δ, hΔ, n, L, L', hL, hL', f, f', hr => by
    obtain ⟨hA, hlam⟩ := pair_inj hr
    have hAg : A.globsBelow k := hΔ (A, l) List.mem_cons_self
    have hA' : interp H S A (envOf (L ++ a.reverse)) = interp H S A (envOf (L' ++ a'.reverse)) := by
      rw [interp_globs H S hbelow A hAg, interp_globs H S hbelow A hAg]; exact hA
    show interp H S (.pi l (pisSort Δ lv) A (pis Δ _ lv)) _ = interp H S (.pi l (pisSort Δ lv) A (pis Δ _ lv)) _
    have hl' := pisSort_ne_zero hlv Δ
    rw [interp_pi H S hl', interp_pi H S hl', hA']
    refine congrArg (piCode l (pisSort Δ lv) _) (lam_congr fun b hb => ?_)
    rw [cons_envOf, cons_envOf]
    have hbA : b ∈ₛ El (interp H Sk A (envOf (L ++ a.reverse))) := by
      rw [← interp_globs H S hbelow A hAg, hA']; exact hb
    have hbA' : b ∈ₛ El (interp H Sk A (envOf (L' ++ a'.reverse))) := by
      rw [← interp_globs H S hbelow A hAg]; exact hb
    have := interp_recur_eq BW hd hp hys hbelow hlv ha ha' hl Δ (fun q hq => hΔ q (List.mem_cons_of_mem _ hq)) (n + 1)
      (b :: L) (b :: L') (by simp [hL]) (by simp [hL'])
      (fun bs hbs => by simpa using f (b :: bs) ⟨hbA, hbs⟩)
      (fun bs hbs => by simpa using f' (b :: bs) ⟨hbA', hbs⟩)
      (lam_eq_app hlam hbA)
    rw [show n + ((A, l) :: Δ).length = n + 1 + Δ.length by simp; omega]
    exact this

end Decl

end Model
