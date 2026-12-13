import Proofs.Signature

/-!
# Soundness and consistency

Every derivable judgment holds in the model (#494): a typed term is
interpreted in its type's elements, and convertible terms are interpreted
equally. `@Bottom` is the proposition with no elements, so no closed term has
type `@Bottom`.
-/

universe u

namespace Model

open ZFSet Family

variable {N : Nat} (H : Hierarchy.{u} N) (S : Glob → ZFSet.{u})

/-! ## Facts the cases share -/

theorem El_sort (l : Nat) (ρ : Nat → ZFSet.{u}) : El (interp H S (.sort l) ρ) = H.U l :=
  El_univCode _ _

theorem propCode_mem_U0 (p : Prop) : propCode.{u} p ∈ₛ H.U 0 :=
  Hierarchy.propCode_mem_props p

/-- A proposition's only element is `∅`. -/
theorem eq_empty {c v : ZFSet.{u}} (hc : c ∈ₛ H.U 0) (hv : v ∈ₛ El c) : v = empty :=
  Hierarchy.El_of_mem_props hc hv

theorem holds_of {c v : ZFSet.{u}} (hc : c ∈ₛ H.U 0) (hv : v ∈ₛ El c) : holds c := by
  have e := eq_empty H hc hv
  subst e
  exact hv

/-- Propositions are equal exactly when they hold together. -/
theorem prop_eq_iff {c d : ZFSet.{u}} (hc : c ∈ₛ H.U 0) (hd : d ∈ₛ H.U 0) :
    c = d ↔ (holds c ↔ holds d) := by
  let ⟨p, ep⟩ := Hierarchy.mem_props hc
  let ⟨q, eq⟩ := Hierarchy.mem_props hd
  subst ep eq
  rw [holds_propCode, holds_propCode]
  exact ⟨fun h => propCode_inj h, propCode_congr⟩

theorem interp_and (A B : Tm) (ρ : Nat → ZFSet.{u}) :
    interp H S (.sigma 0 0 A B) ρ =
      propCode (holds (interp H S A ρ) ∧ holds (interp H S B (cons empty ρ))) := by
  simp only [interp, and_self, ↓reduceIte]

theorem mem_sigmaSet {a z : ZFSet.{u}} {B : ZFSet.{u} → ZFSet.{u}} :
    z ∈ₛ sigmaSet a B ↔ ∃ x, x ∈ₛ a ∧ ∃ y, y ∈ₛ B x ∧ z = pair x y := by
  rw [sigmaSet, mem_sep]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  let ⟨x, hx, y, hy, e⟩ := h
  exact mem_prod.2 ⟨x, hx, y, mem_sUnion.2 ⟨B x, mem_image.2 ⟨x, hx, rfl⟩, hy⟩, e⟩

theorem sigmaSet_congr {a : ZFSet.{u}} {B B' : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x, x ∈ₛ a → B x = B' x) : sigmaSet a B = sigmaSet a B' :=
  ext fun z => by
    rw [mem_sigmaSet, mem_sigmaSet]
    exact ⟨fun ⟨x, hx, y, hy, e⟩ => ⟨x, hx, y, h x hx ▸ hy, e⟩,
           fun ⟨x, hx, y, hy, e⟩ => ⟨x, hx, y, (h x hx).symm ▸ hy, e⟩⟩

theorem interp_sigma {l l' : Nat} (h : ¬(l = 0 ∧ l' = 0)) (A B : Tm) (ρ : Nat → ZFSet.{u}) :
    interp H S (.sigma l l' A B) ρ =
      sigmaCode l l' (interp H S A ρ) (lam (El (interp H S A ρ)) fun x => interp H S B (cons x ρ)) := by
  simp only [interp]
  split
  next h' => exact absurd h' h
  next => rfl

/-- The elements of a Sigma type that is not a proposition. -/
theorem El_sigma {l l' : Nat} (h : ¬(l = 0 ∧ l' = 0)) (A B : Tm) (ρ : Nat → ZFSet.{u}) :
    El (interp H S (.sigma l l' A B) ρ) =
      sigmaSet (El (interp H S A ρ)) fun x => El (interp H S B (cons x ρ)) := by
  rw [interp_sigma H S h, El_sigmaCode]
  exact sigmaSet_congr fun x hx => by rw [app_lam hx]

/-! ## Heads

Eq-Univ-Neq says types with different heads are unequal. A code's head is
read back from its label. -/

open Classical in
/-- The tag of a code and the levels in its label. -/
noncomputable def hd (c : ZFSet.{u}) : ZFSet.{u} :=
  pair (tag c) (if tag c = nat 1 then snd (fst c) else fst (snd (fst c)))

def enc : Tm.Head → ZFSet.{u}
  | .sort l => pair (nat 1) (nat l)
  | .pi l l' => pair (nat 2) (pair (nat l) (nat l'))
  | .sigma l l' => pair (nat 3) (pair (nat l) (nat l'))
  | .quot l => pair (nat 5) (nat l)

theorem enc_inj {a b : Tm.Head} (h : enc.{u} a = enc.{u} b) : a = b := by
  cases a <;> cases b <;> simp only [enc] at h <;>
    first
    | (have := nat_inj (pair_inj h).1; omega)
    | (have := nat_inj (pair_inj h).2; subst this; rfl)
    | (have := pair_inj (pair_inj h).2
       have h1 := nat_inj this.1
       have h2 := nat_inj this.2
       subst h1 h2; rfl)

theorem nat_ne {m n : Nat} (h : m ≠ n) : nat.{u} m ≠ nat.{u} n := fun e => h (nat_inj e)

theorem hd_interp {X : Tm} {h : Tm.Head} (hX : X.head = some h) (ρ : Nat → ZFSet.{u}) :
    hd (interp H S X ρ) = enc h := by
  cases X with
  | sort l =>
    simp only [Tm.head, Option.some.injEq] at hX
    subst hX
    show hd (univCode l (H.U l)) = _
    rw [hd, tag_univCode]
    split
    next => simp only [univCode, fst_pair, snd_pair, enc]
    next h => exact absurd rfl h
  | pi l l' A B =>
    by_cases hl' : l' = 0
    · simp [Tm.head, hl'] at hX
    · simp only [Tm.head, hl', ↓reduceIte, Option.some.injEq] at hX
      subst hX
      rw [interp_pi H S hl', hd, tag_piCode]
      split
      next h => exact absurd h (nat_ne (by omega))
      next => simp only [piCode, fst_pair, snd_pair, enc]
  | sigma l l' A B =>
    by_cases hl : l = 0 ∧ l' = 0
    · simp [Tm.head, hl] at hX
    · simp only [Tm.head, hl, ↓reduceIte, Option.some.injEq] at hX
      subst hX
      rw [interp_sigma H S hl, hd, tag_sigmaCode]
      split
      next h => exact absurd h (nat_ne (by omega))
      next => simp only [sigmaCode, fst_pair, snd_pair, enc]
  | quot l A R =>
    simp only [Tm.head, Option.some.injEq] at hX
    subst hX
    show hd (quotCode l _ _) = _
    rw [hd, tag_quotCode]
    split
    next h => exact absurd h (nat_ne (by omega))
    next => simp only [quotCode, fst_pair, snd_pair, enc]
  | _ => simp [Tm.head] at hX

/-! ## Declarations in the signature -/

theorem ArgsOk.split {pre vs : List ZFSet.{u}} {Δ : List (Tm × Nat)} (n : Nat)
    (h : ArgsOk H S pre vs Δ) :
    ArgsOk H S pre (vs.take n) (Δ.take n) ∧ ArgsOk H S (pre ++ vs.take n) (vs.drop n) (Δ.drop n) := by
  have hl := h.length
  rw [← List.take_append_drop n vs, ← List.take_append_drop n Δ] at h
  exact (ArgsOk.append (by simp [hl])).1 h

/-- What the soundness of a rule about declaration `k` may use. -/
theorem declAt {sig : Sig} (hG : Good H sig) {k : Nat} {d : Block} (hk : sig[k]? = some d) :
    BlockWith (Valid H (semSig H (sig.take k))) (sig.take k) k d ∧
    (∀ g, g.decl = k → semSig H sig g = meaning H (semSig H (sig.take k)) k d g) ∧
    (∀ g, g.decl < k → semSig H sig g = semSig H (sig.take k) g) := by
  have hlt : k < sig.length := (List.getElem?_eq_some_iff.1 hk).1
  refine ⟨hG k d hk, fun g hg => ?_, fun g hg => semSig_take H (Nat.le_of_lt hlt) hg⟩
  have h' : sig[g.decl]? = some d := hg ▸ hk
  rw [semSig_at H h', hg]

/-! ## Iterated Pi types -/

/-- Eliminating a Pi type, at any sorts. -/
theorem app_mem_pi {l l' : Nat} {A B : Tm} {ρ : Nat → ZFSet.{u}} {f a : ZFSet.{u}}
    (hf : f ∈ₛ El (interp H S (.pi l l' A B) ρ)) (ha : a ∈ₛ El (interp H S A ρ)) :
    ZFSet.app f a ∈ₛ El (interp H S B (cons a ρ)) := by
  by_cases hl' : l' = 0
  · subst hl'
    rw [interp_pi_zero, El_propCode] at hf
    obtain ⟨hall, hfe⟩ := mem_ofProp.1 hf
    rw [hfe, app_empty]; exact hall _ ha
  · rw [El_pi H S hl'] at hf; exact app_mem_piSet hf ha

theorem apps_mem_pis : {Δ : List (Tm × Nat)} → {B : Tm} → {l : Nat} → {L vs : List ZFSet.{u}} →
    {f : ZFSet.{u}} → f ∈ₛ El (interp H S (pis Δ B l) (envOf L)) → TeleFit H S L Δ vs →
    apps f vs ∈ₛ El (interp H S B (envOf (vs.reverse ++ L)))
  | [], _, _, _, [], _, hf, _ => by simpa [pis, apps_nil] using hf
  | (A, l₀) :: Δ, B, l, L, v :: vs, f, hf, ⟨hv, h⟩ => by
    have := app_mem_pi H S hf hv
    rw [cons_envOf] at this
    have := apps_mem_pis this h
    rw [apps_cons]; simpa using this

theorem TeleFit.append : {L vs ws : List ZFSet.{u}} → {Δ Δ' : List (Tm × Nat)} →
    vs.length = Δ.length → TeleFit H S L Δ vs → TeleFit H S (vs.reverse ++ L) Δ' ws →
    TeleFit H S L (Δ ++ Δ') (vs ++ ws)
  | _, [], _, [], _, _, _, h => by simpa using h
  | L, v :: vs, ws, (A, l) :: Δ, Δ', hl, ⟨hv, h⟩, h' => ⟨hv, TeleFit.append (by simpa using hl) h
      (by simpa using h')⟩

/-- One entry of a fitting telescope of arguments. -/
theorem ArgsOk.get : {pre vs : List ZFSet.{u}} → {Δ : List (Tm × Nat)} → ArgsOk H S pre vs Δ →
    (i : Nat) → (hi : i < vs.length) → (hΔ : i < Δ.length) →
    vs[i] ∈ₛ El (interp H S Δ[i].1 (envOf (pre ++ vs.take i).reverse))
  | _, _ :: _, (_, _) :: _, ⟨_, hv, _⟩, 0, _, _ => by simpa using hv
  | pre, v :: vs, (_, _) :: _, ⟨_, _, h⟩, i + 1, hi, hΔ => by
    have := h.get i (by simpa using hi) (by simpa using hΔ)
    simpa using this

/-! ## Quotients -/

theorem interp_shiftN (n : Nat) (t : Tm) (x : ZFSet.{u}) (ρ : Nat → ZFSet.{u}) :
    interp H S (Quot.shiftN (n + 1) t) (cons x ρ) = interp H S (Quot.shiftN n t) ρ :=
  interp_shift H S _ x ρ

theorem holds_pi_zero {l : Nat} {A B : Tm} {ρ : Nat → ZFSet.{u}} :
    holds (interp H S (.pi l 0 A B) ρ) ↔ ∀ x, x ∈ₛ El (interp H S A ρ) → holds (interp H S B (cons x ρ)) := by
  rw [interp_pi_zero, holds_propCode]

theorem El_shift {A : Tm} {x : ZFSet.{u}} {ρ : Nat → ZFSet.{u}} :
    El (interp H S A.shift (cons x ρ)) = El (interp H S A ρ) := by rw [interp_shift]

section QuotSem

variable {l : Nat} {A R : Tm} {ρ : Nat → ZFSet.{u}}

theorem refl_sem (h : holds (interp H S (Quot.reflTy l A R) ρ)) :
    ∀ x, x ∈ₛ El (interp H S A ρ) → holds (app (app (interp H S R ρ) x) x) := fun x hx => by
  have := (holds_pi_zero H S).1 h x hx
  change holds (app (app (interp H S (Quot.shiftN 1 R) (cons x ρ)) x) x) at this
  rwa [interp_shiftN] at this

theorem sym_sem (h : holds (interp H S (Quot.symTy l A R) ρ)) :
    ∀ x, x ∈ₛ El (interp H S A ρ) → ∀ y, y ∈ₛ El (interp H S A ρ) →
      holds (app (app (interp H S R ρ) x) y) → holds (app (app (interp H S R ρ) y) x) :=
  fun x hx y hy hxy => by
    have h1 := (holds_pi_zero H S).1 h x hx
    have h2 := (holds_pi_zero H S).1 h1 y (by rwa [El_shift])
    have h3 := (holds_pi_zero H S).1 h2 empty (by
      show holds (app (app (interp H S (Quot.shiftN 2 R) (cons y (cons x ρ))) x) y)
      rwa [interp_shiftN, interp_shiftN])
    change holds (app (app (interp H S (Quot.shiftN 3 R) (cons empty (cons y (cons x ρ)))) y) x) at h3
    rwa [interp_shiftN, interp_shiftN, interp_shiftN] at h3

theorem trans_sem (h : holds (interp H S (Quot.transTy l A R) ρ)) :
    ∀ x, x ∈ₛ El (interp H S A ρ) → ∀ y, y ∈ₛ El (interp H S A ρ) → ∀ z, z ∈ₛ El (interp H S A ρ) →
      holds (app (app (interp H S R ρ) x) y) → holds (app (app (interp H S R ρ) y) z) →
      holds (app (app (interp H S R ρ) x) z) :=
  fun x hx y hy z hz hxy hyz => by
    have h1 := (holds_pi_zero H S).1 h x hx
    have h2 := (holds_pi_zero H S).1 h1 y (by rwa [El_shift])
    have h3 := (holds_pi_zero H S).1 h2 z (by
      show z ∈ₛ El (interp H S (Quot.shiftN 2 A) (cons y (cons x ρ)))
      rwa [interp_shiftN, interp_shiftN])
    have h4 := (holds_pi_zero H S).1 h3 empty (by
      show holds (app (app (interp H S (Quot.shiftN 3 R) (cons z (cons y (cons x ρ)))) x) y)
      rwa [interp_shiftN, interp_shiftN, interp_shiftN])
    have h5 := (holds_pi_zero H S).1 h4 empty (by
      show holds (app (app (interp H S (Quot.shiftN 4 R) (cons empty (cons z (cons y (cons x ρ))))) y) z)
      rwa [interp_shiftN, interp_shiftN, interp_shiftN, interp_shiftN])
    change holds (app (app (interp H S (Quot.shiftN 5 R)
      (cons empty (cons empty (cons z (cons y (cons x ρ)))))) x) z) at h5
    rwa [interp_shiftN, interp_shiftN, interp_shiftN, interp_shiftN, interp_shiftN] at h5

theorem rel_sem (h : interp H S R ρ ∈ₛ El (interp H S (Quot.relTy l A) ρ)) :
    ∀ x, x ∈ₛ El (interp H S A ρ) → ∀ y, y ∈ₛ El (interp H S A ρ) →
      app (app (interp H S R ρ) x) y ∈ₛ H.U 0 := fun x hx y hy => by
  have h1 := app_mem_pi H S h hx
  have h2 := app_mem_pi H S h1 (by rwa [El_shift])
  rwa [El_sort] at h2

theorem resp_sem {m : Nat} {P f : Tm} (h : holds (interp H S (Quot.respTy l m A R P f) ρ)) :
    ∀ x, x ∈ₛ El (interp H S A ρ) → ∀ y, y ∈ₛ El (interp H S A ρ) →
      holds (app (app (interp H S R ρ) x) y) → app (interp H S f ρ) x = app (interp H S f ρ) y :=
  fun x hx y hy hxy => by
    simp only [Quot.respTy] at h
    have h1 := (holds_pi_zero H S).1 h x hx
    have h2 := (holds_pi_zero H S).1 h1 y (by rwa [El_shift])
    have h3 := (holds_pi_zero H S).1 h2 empty (by
      show holds (app (app (interp H S (Quot.shiftN 2 R) (cons y (cons x ρ))) x) y)
      rwa [interp_shiftN, interp_shiftN])
    change holds (propCode (app (interp H S (Quot.shiftN 3 f) (cons empty (cons y (cons x ρ)))) x =
      app (interp H S (Quot.shiftN 3 f) (cons empty (cons y (cons x ρ)))) y)) at h3
    rwa [holds_propCode, interp_shiftN, interp_shiftN, interp_shiftN] at h3

/-- With an equivalence, two elements have the same class exactly when related. -/
theorem cls_eq_iff {a r : ZFSet.{u}}
    (refl : ∀ x, x ∈ₛ El a → holds (app (app r x) x))
    (sym : ∀ x, x ∈ₛ El a → ∀ y, y ∈ₛ El a → holds (app (app r x) y) → holds (app (app r y) x))
    (trans : ∀ x, x ∈ₛ El a → ∀ y, y ∈ₛ El a → ∀ z, z ∈ₛ El a →
      holds (app (app r x) y) → holds (app (app r y) z) → holds (app (app r x) z))
    {x y : ZFSet.{u}} (hx : x ∈ₛ El a) (hy : y ∈ₛ El a) :
    cls a r x = cls a r y ↔ holds (app (app r x) y) := by
  constructor
  · intro e
    have : y ∈ₛ cls a r x := e ▸ mem_cls.2 ⟨hy, refl y hy⟩
    exact (mem_cls.1 this).2
  · intro hxy
    apply ext
    intro z
    rw [mem_cls, mem_cls]
    exact ⟨fun ⟨hz, h⟩ => ⟨hz, trans y hy x hx z hz (sym x hx y hy hxy) h⟩,
      fun ⟨hz, h⟩ => ⟨hz, trans x hx y hy z hz hxy h⟩⟩

end QuotSem

/-! ## Binders -/

/-- `ρ` extended by the binders `bs`, newest first. -/
def consL : List ZFSet.{u} → (Nat → ZFSet.{u}) → Nat → ZFSet.{u}
  | [], ρ => ρ
  | b :: bs, ρ => cons b (consL bs ρ)

theorem consL_lt : (bs : List ZFSet.{u}) → (ρ : Nat → ZFSet.{u}) → (n : Nat) → (h : n < bs.length) →
    consL bs ρ n = bs[n]
  | _ :: _, _, 0, _ => rfl
  | _ :: bs, ρ, n + 1, h => consL_lt bs ρ n (by simpa using h)

theorem consL_ge : (bs : List ZFSet.{u}) → (ρ : Nat → ZFSet.{u}) → (n : Nat) →
    consL bs ρ (n + bs.length) = ρ n
  | [], _, _ => rfl
  | _ :: bs, ρ, n => by
    show cons _ (consL bs ρ) (n + bs.length + 1) = ρ n
    exact consL_ge bs ρ n

theorem interp_shiftN_consL (t : Tm) : (bs : List ZFSet.{u}) → (ρ : Nat → ZFSet.{u}) →
    interp H S (shiftN bs.length t) (consL bs ρ) = interp H S t ρ
  | [], _ => rfl
  | b :: bs, ρ => by
    show interp H S (Tm.shift (shiftN bs.length t)) (cons b (consL bs ρ)) = _
    rw [interp_shift]
    exact interp_shiftN_consL t bs ρ

theorem upSN_eq (σ : Nat → Tm) : (i n : Nat) → upSN i σ n = if n < i then .var n else shiftN i (σ (n - i))
  | 0, n => by simp [upSN, shiftN]
  | i + 1, 0 => by simp [upSN, Tm.upS]
  | i + 1, n + 1 => by
    show Tm.shift (upSN i σ n) = _
    rw [upSN_eq σ i n]
    by_cases h : n < i
    · simp [h, show n + 1 < i + 1 by omega, Tm.shift, Tm.rename]
    · simp only [h, ↓reduceIte, show ¬ (n + 1 < i + 1) by omega, Nat.add_sub_add_right]; rfl

theorem interp_substLUnder (ts : List Tm) (A : Tm) (ρ : Nat → ZFSet.{u}) (bs : List ZFSet.{u}) :
    interp H S (substLUnder bs.length ts A) (consL bs ρ) =
      interp H S A (envOf (bs ++ (ts.map (interp H S · ρ)).reverse)) := by
  rw [substLUnder, interp_subst]
  congr 1
  funext n
  rw [upSN_eq]
  split
  · show consL bs ρ n = _
    rw [consL_lt bs ρ n (by omega), envOf_append_lt (by omega)]
    unfold envOf; rw [List.getElem?_eq_getElem (by omega)]; rfl
  · rw [interp_shiftN_consL, envOf_append_ge (by omega)]
    simp only [envOf, ← List.map_reverse, List.getElem?_map]
    cases ts.reverse[n - bs.length]? <;> rfl

theorem paramVars_consL (bs : List ZFSet.{u}) (ρ : Nat → ZFSet.{u}) :
    (paramVars bs.length 0).map (interp H S · (consL bs ρ)) = bs.reverse := by
  apply List.ext_getElem
  · simp [paramVars]
  · intro i h₁ h₂
    simp only [paramVars, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    show consL bs ρ (0 + (bs.length - 1 - i)) = _
    simp [paramVars] at h₁
    rw [consL_lt bs ρ _ (by omega), List.getElem_reverse]
    congr 1; omega

/-- A lambda over a telescope is the curried function of its body. -/
theorem interp_lams (t : Tm) (ρ : Nat → ZFSet.{u}) : (Δ : List (Tm × Nat)) → (E : List ZFSet.{u}) →
    interp H S (lams Δ t) (consL E ρ) =
      lamsS (Δ.map fun p env => interp H S p.1 (consL env ρ)) E fun bs => interp H S t (consL (bs.reverse ++ E) ρ)
  | [], E => by simp [lams, lamsS]
  | (A, l) :: Δ, E => by
    show lam _ (fun x => interp H S (lams Δ t) (cons x (consL E ρ))) = lam _ _
    refine lam_congr fun b _ => ?_
    have := interp_lams t ρ Δ (b :: E)
    simp only [consL] at this
    rw [this]
    congr 1
    funext bs
    simp

/-- A telescope moved under the method's binders means what it did. -/
theorem teleEq_rename {S₁ S₂ : Glob → ZFSet.{u}} {ξ : Nat → Nat} {X Y Z : List ZFSet.{u}}
    (hξ : ∀ n, envOf X (ξ n) = envOf Y n) :
    (Δ : List (Tm × Nat)) → (i : Nat) →
    (∀ j (hj : j < Δ.length) (bsR : List ZFSet.{u}), bsR.length = i + j →
      interp H S₁ Δ[j].1 (envOf (bsR ++ Y)) = interp H S₂ Δ[j].1 (envOf (bsR ++ Z))) →
    ∀ bsR : List ZFSet.{u}, bsR.length = i →
      TeleEq (semTele H S₁ (renameTele ξ i Δ)) (bsR ++ X) (semTele H S₂ Δ) (bsR ++ Z)
  | [], _, _, _, _ => trivial
  | (A, l) :: Δ, i, h, bsR, hb => by
    refine ⟨?_, fun b _ => ?_⟩
    · show interp H S₁ (Tm.rename (upN i ξ) A) (envOf (bsR ++ X)) = interp H S₂ A (envOf (bsR ++ Z))
      rw [interp_rename_env H S₁ (ρ' := envOf (bsR ++ Y)) (fun n => by rw [← hb]; exact envOf_upN hξ bsR n)]
      exact h 0 (by simp) bsR (by simpa using hb)
    · exact teleEq_rename hξ Δ (i + 1) (fun j hj bs hbs => h (j + 1) (by simpa using hj) bs (by omega))
        (b :: bsR) (by simp [hb])

/-- A telescope substituted under the recursor's lambdas means what it did. -/
theorem teleEq_subst {S₂ : Glob → ZFSet.{u}} {ts : List Tm} {ρ : Nat → ZFSet.{u}} {Z : List ZFSet.{u}} :
    (Δ : List (Tm × Nat)) → (i : Nat) →
    (∀ j (hj : j < Δ.length) (bsR : List ZFSet.{u}), bsR.length = i + j →
      interp H S Δ[j].1 (envOf (bsR ++ (ts.map (interp H S · ρ)).reverse)) =
        interp H S₂ Δ[j].1 (envOf (bsR ++ Z))) →
    ∀ bsR : List ZFSet.{u}, bsR.length = i →
      TeleEq ((substTele ts i Δ).map fun p env => interp H S p.1 (consL env ρ)) bsR (semTele H S₂ Δ) (bsR ++ Z)
  | [], _, _, _, _ => trivial
  | (A, l) :: Δ, i, h, bsR, hb => by
    refine ⟨?_, fun b _ => ?_⟩
    · show interp H S (substLUnder i ts A) (consL bsR ρ) = interp H S₂ A (envOf (bsR ++ Z))
      rw [← hb, interp_substLUnder]
      exact h 0 (by simp) bsR (by simpa using hb)
    · exact teleEq_subst Δ (i + 1) (fun j hj bs hbs => h (j + 1) (by simpa using hj) bs (by omega))
        (b :: bsR) (by simp [hb])

/-! ## Methods -/

/-- The motives' types: member `p`'s motive `Pof p` at indices `ys` and value
`v`, read off the family's index `nat p :: ys`. -/
noncomputable def motT (Pof : Nat → ZFSet.{u}) : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
  | y :: ys, v => apps (Pof (natOf y)) (ys ++ [v])
  | [], _ => empty

theorem motT_nat (Pof : Nat → ZFSet.{u}) (p : Nat) (ys : List ZFSet.{u}) (v : ZFSet.{u}) :
    motT Pof (nat p :: ys) v = apps (Pof p) (ys ++ [v]) := by
  simp only [motT, natOf_nat]

/-- A telescope moved under `M` more binders fits what it did. -/
theorem teleFit_liftTele {M R : List ZFSet.{u}} : {Δ : List (Tm × Nat)} → {X vs : List ZFSet.{u}} →
    (TeleFit H S (X ++ M ++ R) (Decl.liftTele M.length X.length Δ) vs ↔ TeleFit H S (X ++ R) Δ vs)
  | [], _, [] => Iff.rfl
  | [], _, _ :: _ => Iff.rfl
  | _ :: _, _, [] => Iff.rfl
  | (A, l) :: Δ, X, v :: vs => by
    simp only [Decl.liftTele, TeleFit]
    rw [interp_lift H S (L := X) (M := M) (R := R)]
    have := teleFit_liftTele (M := M) (R := R) (Δ := Δ) (X := v :: X) (vs := vs)
    simp only [List.length_cons, List.cons_append] at this
    rw [this]

section Method

variable {Sk : Glob → ZFSet.{u}} {sk : Sig} {k : Nat} {B : Block} {d : Decl}
  (hglob : ∀ g, g.decl = k → S g = meaning H Sk k B g)
  (hbelow : ∀ g, g.decl < k → S g = Sk g)
include hglob hbelow

omit hbelow in
/-- A value of the family is a value of its member's type. -/
theorem member_El (BW : BlockWith (Valid H Sk) sk k B) {i : Nat} (hi : B[i]? = some d) {a ys : List ZFSet.{u}}
    {x : ZFSet.{u}} (ha : ArgsOk H Sk [] a (d.params.take d.uniform)) (hys : ArgsOk H Sk a ys d.indices)
    (hm : Member (semCtors H Sk B) a (nat i :: ys) x) : x ∈ₛ El (apps (S (.data k i)) (a ++ ys)) :=
  (member_of_El hglob BW hi ha hys).2 hm

omit hglob in
/-- The method's field binders hold the fields. -/
theorem method_fields (DW : DeclWith (Valid H Sk) k B d) {C : Ctor} (hC : C ∈ d.ctors)
    {a M : List ZFSet.{u}} (hal : a.length = d.uniform) {R : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Fs P : List Field} → {done fs : List ZFSet.{u}} → C.fields = P ++ Fs → done.length = P.length →
    FieldsOk a R (Fs.map (sField H Sk)) (zeroRec C.fields done).reverse fs →
    (∀ (i p : Nat) (Δ : List (Tm × Nat)) (ys : List Tm) hh (bs : List ZFSet.{u}) (y : ZFSet.{u}),
      Fs[i]? = some (Field.recur p Δ ys hh) →
      BranchFit (semTele H Sk Δ) ((zeroRec C.fields (done ++ fs.take i)).reverse ++ a.reverse) bs →
      R (nat p :: ys.map (interp H Sk · (envOf (bs.reverse ++
        (zeroRec C.fields (done ++ fs.take i)).reverse ++ a.reverse)))) y →
      y ∈ₛ El (mset H S k p a hh (ys.map (interp H Sk · (envOf (bs.reverse ++
        (zeroRec C.fields (done ++ fs.take i)).reverse ++ a.reverse)))))) →
    TeleFit H S (done.reverse ++ M ++ a.reverse)
      (Decl.liftTele M.length P.length (fieldsTele k d P.length Fs)) fs
  | [], _, _, [], _, _, _, _ => trivial
  | .plain A l :: Fs, P, done, x :: fs, hP, hd, ⟨hx, hfs⟩, hR => by
    have hA : A.globsBelow k := (DW.inScope.2 C hC).2 (.plain A l) (by rw [hP]; simp)
    have hget : C.fields[done.length]? = some (.plain A l) := by
      rw [hP, hd, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hj : done.length ≤ C.fields.length := by rw [hP, hd]; simp
    have e := interp_lift H S (t := A) (L := done.reverse) (M := M) (R := a.reverse)
    rw [List.length_reverse, hd] at e
    refine ⟨?_, ?_⟩
    · show x ∈ₛ El (interp H S (Tm.lift P.length M.length A) (envOf (done.reverse ++ M ++ a.reverse)))
      rw [e, interp_decl hbelow hA, interp_unused₀ (DW.unused C hC) hj (by simp [Ctor.termsAt, hget]) rfl]
      exact hx
    · have := method_fields DW hC hal (M := M) (Fs := Fs) (P := P ++ [.plain A l]) (done := done ++ [x])
        (by simp [hP]) (by simp [hd]) (by rw [zeroRec_snoc hget]; simpa [fieldVal] using hfs)
        (fun i p Δ ys hh bs y hi hbs hy => by
          have := hR (i + 1) p Δ ys hh bs y (by simpa using hi) (by simpa using hbs) (by simpa using hy)
          simpa using this)
      simpa [fieldsTele, Decl.liftTele] using this
  | .recur p Δ ys hh :: Fs, P, done, x :: fs, hP, hd, ⟨hx, hfs⟩, hR => by
    have hsc : (∀ q ∈ Δ, q.1.globsBelow k) ∧ ∀ y ∈ ys, y.globsBelow k :=
      (DW.inScope.2 C hC).2 (.recur p Δ ys hh) (by rw [hP]; simp)
    have hget : C.fields[P.length]? = some (.recur p Δ ys hh) := by
      rw [hP, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hj : P.length < C.fields.length := by rw [hP]; simp
    have e := interp_lift H S (t := Field.ty k d.uniform d.level P.length (.recur p Δ ys hh)) (L := done.reverse)
      (M := M) (R := a.reverse)
    rw [List.length_reverse, hd] at e
    refine ⟨?_, ?_⟩
    · show x ∈ₛ El (interp H S (Tm.lift P.length M.length (Field.ty k d.uniform d.level P.length (.recur p Δ ys hh)))
        (envOf (done.reverse ++ M ++ a.reverse)))
      rw [e, interp_fieldTy_unused (DW.unused C hC) hj hget hd]
      simp only [Field.ty]
      rw [mem_El_pis (Or.inr (Nat.pos_iff_ne_zero.1 DW.level_pos)), semTele_decl hbelow hsc.1]
      refine Fun.mono_fit (fun bs y hbs hy => ?_) hx
      rw [show bs.reverse ++ ((zeroRec C.fields done).reverse ++ a.reverse) =
          (bs.reverse ++ (zeroRec C.fields done).reverse) ++ a.reverse by simp,
        interp_recHead hbelow hsc.2 (n := P.length + Δ.length)
          (by simp [zeroRec_length, hbs.length, hd, semTele]; omega) hal]
      have := hR 0 p Δ ys hh bs y rfl (by simpa using hbs) (by simpa using hy)
      simpa using this
    · have := method_fields DW hC hal (M := M) (Fs := Fs) (P := P ++ [.recur p Δ ys hh]) (done := done ++ [x])
        (by simp [hP]) (by simp [hd]) (by rw [zeroRec_snoc (by rw [hd]; exact hget)]; simpa [fieldVal] using hfs)
        (fun i p' Δ' ys' hh' bs y hi hbs hy => by
          have := hR (i + 1) p' Δ' ys' hh' bs y (by simpa using hi) (by simpa using hbs) (by simpa using hy)
          simpa using this)
      simpa [fieldsTele, Decl.liftTele] using this
  | .plain _ _ :: _, _, _, [], _, _, h, _ => h.elim
  | .recur _ _ _ _ :: _, _, _, [], _, _, h, _ => h.elim
  | [], _, _, _ :: _, _, _, h, _ => h.elim

omit hglob in
/-- A constructor's fields that fit it in sets fit its telescope, when `R`
puts each recursive field's value in its target's type. -/
theorem teleFit_of_fields (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {C : Ctor} (hC : C ∈ d.ctors)
    {a fs : List ZFSet.{u}} (ha : ArgsOk H Sk [] a (d.params.take d.uniform))
    {R : List ZFSet.{u} → ZFSet.{u} → Prop} (hfs : FieldsOk a R (C.fields.map (sField H Sk)) [] fs)
    (hR : ∀ p dp ys y, B[p]? = some dp → ArgsOk H Sk a ys dp.indices → R (nat p :: ys) y →
      y ∈ₛ El (mset H S k p a dp.key ys)) :
    TeleFit H S a.reverse (C.tele k d) fs := by
  have DW := BW.decls d hd
  have hal : a.length = d.uniform := by
    rw [ha.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
  have w := walk (fun d' hd' => BW.uniform_eq hd hd') (C := C) (P := []) (done := []) (R := R)
    (Rest := []) (DW.fields C hC) (by simp) rfl (by simpa [zeroRec_nil] using envOk_params ha) hal
    (by simpa [zeroRec_nil] using hfs)
  have := method_fields H S hbelow DW hC hal (M := []) (Fs := C.fields) (P := []) (done := []) (fs := fs)
    rfl rfl (by simpa [zeroRec_nil] using hfs)
    (fun i' p Δ ys hh bs y hi' hbs hy => by
      obtain ⟨dp, hp, hfit⟩ := w.2 i' p Δ ys hh hi'
      obtain ⟨dp', hp', rfl⟩ := (DW.fields C hC).head_key p Δ ys hh (List.mem_of_getElem? hi')
      rw [hp] at hp'; cases hp'
      exact hR p dp _ y hp (hfit bs hbs) hy)
  have e := teleFit_liftTele H S (M := []) (R := a.reverse) (Δ := C.tele k d) (X := []) (vs := fs)
  simp only [List.nil_append, List.length_nil] at e this
  exact e.1 (by simpa [Ctor.tele] using this)

omit hglob hbelow in
theorem ihsOk_nil {a pre xs rs : List ZFSet.{u}} {T : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {ml : Nat → Nat}
    (h : IhsOk a T ml [] pre xs rs) : rs = [] := by
  cases xs <;> cases rs <;> first | rfl | exact h.elim

omit hglob in
/-- The method's induction hypotheses' binders hold the recursor's results. -/
theorem method_ihs (DW : DeclWith (Valid H Sk) k B d) {C : Ctor} (hC : C ∈ d.ctors) (ms : List Nat)
    {a M fs : List ZFSet.{u}} {Pof : Nat → ZFSet.{u}}
    (hM : ∀ p, p < B.length → M[M.length - 1 - p]? = some (Pof p)) (hMn : B.length ≤ M.length)
    (hfl : fs.length = C.fields.length)
    (hP0 : ∀ p dp, B[p]? = some dp → ms.getD p 0 = 0 → ∀ ys y z, ArgsOk H Sk a ys dp.indices →
      Member (semCtors H Sk B) a (nat p :: ys) y → z ∈ₛ El (apps (Pof p) (ys ++ [y])) → z = empty)
    (hmem : FieldsOk a (Member (semCtors H Sk B) a) (C.fields.map (sField H Sk)) [] fs)
    (hfit : ∀ (i p : Nat) (Δ : List (Tm × Nat)) (ys : List Tm) hh, C.fields[i]? = some (Field.recur p Δ ys hh) →
      ∃ dp, B[p]? = some dp ∧ ∀ bs,
      BranchFit (semTele H Sk Δ) ((zeroRec C.fields (fs.take i)).reverse ++ a.reverse) bs →
      ArgsOk H Sk a (ys.map (interp H Sk · (envOf (bs.reverse ++
        (zeroRec C.fields (fs.take i)).reverse ++ a.reverse)))) dp.indices) :
    {Fs Q : List Field} → {rsDone rs : List ZFSet.{u}} → C.fields = Q ++ Fs →
    IhsOk a (motT Pof) (fun p => ms.getD p 0) (Fs.map (sField H Sk))
      (zeroRec C.fields (fs.take Q.length)).reverse (fs.drop Q.length) rs →
    TeleFit H S (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse)
      (Decl.ihTele ms M.length fs.length Fs Q.length rsDone.length) rs
  | [], _, _, rs, _, h => by rw [ihsOk_nil h]; trivial
  | F :: Fs, Q, rsDone, rs, hQ, h => by
    have hlt : Q.length < fs.length := by rw [hfl, hQ]; simp
    have hget : C.fields[Q.length]? = some F := by rw [hQ, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hdrop : fs.drop Q.length = fs[Q.length] :: fs.drop (Q.length + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    have htake : fs.take (Q.length + 1) = fs.take Q.length ++ [fs[Q.length]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp
    have hzt : (zeroRec C.fields (fs.take (Q.length + 1))).reverse =
        fieldVal F fs[Q.length] :: (zeroRec C.fields (fs.take Q.length)).reverse := by
      rw [htake, zeroRec_snoc (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]; exact hget)]
      simp
    rw [hdrop] at h
    cases F with
    | plain A l =>
      have h' : IhsOk a (motT Pof) (fun p => ms.getD p 0) (Fs.map (sField H Sk))
          (fs[Q.length] :: (zeroRec C.fields (fs.take Q.length)).reverse) (fs.drop (Q.length + 1)) rs := h
      rw [show fs[Q.length] = fieldVal (.plain A l) fs[Q.length] from rfl, ← hzt] at h'
      have := method_ihs DW hC ms hM hMn hfl hP0 hmem hfit (Fs := Fs) (Q := Q ++ [.plain A l]) (rsDone := rsDone)
        (by simp [hQ]) (by rw [List.length_append, List.length_singleton]; exact h')
      rw [List.length_append, List.length_singleton] at this
      exact this
    | recur p Δ ys hh =>
      obtain ⟨r, rs, rfl⟩ : ∃ r rs', rs = r :: rs' := by
        cases rs with
        | nil => exact h.elim
        | cons r rs => exact ⟨r, rs, rfl⟩
      obtain ⟨⟨g, hr, hleaf⟩, h⟩ := h
      have hsc : (∀ q ∈ Δ, q.1.globsBelow k) ∧ ∀ y ∈ ys, y.globsBelow k :=
        (DW.inScope.2 C hC).2 (.recur p Δ ys hh) (by rw [hQ]; simp)
      have hQl : (fs.take Q.length).length = Q.length := by simp; omega
      have hQc : Q.length ≤ C.fields.length := by rw [hQ]; simp
      obtain ⟨dp, hp, hfp⟩ := hfit Q.length p Δ ys hh hget
      have hpn : p < B.length := (List.getElem?_eq_some_iff.1 hp).1
      refine ⟨?_, ?_⟩
      · have hξ : ∀ n, envOf (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse)
            (Decl.ihRen M.length fs.length Q.length rsDone.length n) =
            envOf ((fs.take Q.length).reverse ++ a.reverse) n := fun n => by
          have := envOf_ihRename (R₁ := rsDone.reverse) (fs := fs) (M := M) (a := a) (Nat.le_of_lt hlt) n
          simpa [Decl.ihRen] using this
        have hTE := teleEq_rename H (S₁ := S) (S₂ := Sk) (X := rsDone.reverse ++ fs.reverse ++ M ++ a.reverse)
          (Y := (fs.take Q.length).reverse ++ a.reverse)
          (Z := (zeroRec C.fields (fs.take Q.length)).reverse ++ a.reverse) hξ Δ 0 (fun j hj bsR hbs => by
            rw [interp_decl hbelow (hsc.1 _ (List.getElem_mem hj))]
            have := interp_unused (H := H) (S := Sk) (DW.unused C hC) hQc (mem_termsAt_branch hget hj) hQl bsR
              a.reverse (by omega)
            simpa only [List.append_assoc] using this) [] rfl
        simp only [List.nil_append] at hTE
        have hbody : ∀ bs, BranchFit (semTele H Sk Δ) ((zeroRec C.fields (fs.take Q.length)).reverse ++ a.reverse) bs →
            interp H S (Tm.apps (.var (rsDone.length + fs.length + M.length - 1 - p + Δ.length))
              (ys.map (Tm.rename (upN Δ.length (Decl.ihRen M.length fs.length Q.length rsDone.length))) ++
                [Tm.apps (.var (rsDone.length + fs.length - 1 - Q.length + Δ.length)) (paramVars Δ.length 0)]))
              (envOf (bs.reverse ++ (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse))) =
            apps (Pof p) (ys.map (interp H Sk · (envOf (bs.reverse ++
              ((zeroRec C.fields (fs.take Q.length)).reverse ++ a.reverse)))) ++ [apps fs[Q.length] bs]) := by
          intro bs hbs
          have hbl : bs.length = Δ.length := by have := hbs.length; simpa [semTele] using this
          rw [interp_apps, List.map_append, List.map_cons, List.map_nil, interp_apps]
          have hP' : interp H S (.var (rsDone.length + fs.length + M.length - 1 - p + Δ.length))
              (envOf (bs.reverse ++ (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse))) = Pof p := by
            show envOf _ _ = Pof p
            simp only [List.append_assoc]
            rw [envOf_append_ge (X := bs.reverse) (by simp; omega), envOf_append_ge (by simp; omega),
              envOf_append_ge (by simp; omega), envOf_append_lt (by simp; omega)]
            unfold envOf
            have e : rsDone.length + fs.length + M.length - 1 - p + Δ.length - bs.reverse.length -
                rsDone.reverse.length - fs.reverse.length = M.length - 1 - p := by simp; omega
            rw [e, hM p hpn]; rfl
          have hx' : interp H S (.var (rsDone.length + fs.length - 1 - Q.length + Δ.length))
              (envOf (bs.reverse ++ (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse))) = fs[Q.length] := by
            show envOf _ _ = _
            simp only [List.append_assoc]
            rw [envOf_append_ge (X := bs.reverse) (by simp; omega), envOf_append_ge (by simp; omega),
              envOf_append_lt (by simp; omega), envOf_reverse (by simp; omega)]
            unfold envOf
            have e : fs.length - 1 - (rsDone.length + fs.length - 1 - Q.length + Δ.length - bs.reverse.length -
                rsDone.reverse.length) = Q.length := by simp; omega
            rw [e, List.getElem?_eq_getElem hlt]; rfl
          have hpv : (paramVars Δ.length 0).map
              (interp H S · (envOf (bs.reverse ++ (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse)))) = bs := by
            have := paramVars_interp' (H := H) (S := S) (L := []) (a := bs)
              (R := rsDone.reverse ++ fs.reverse ++ M ++ a.reverse) (j := 0) rfl hbl
            simpa using this
          have hys : (ys.map (Tm.rename (upN Δ.length (Decl.ihRen M.length fs.length Q.length rsDone.length)))).map
              (interp H S · (envOf (bs.reverse ++ (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse)))) =
              ys.map (interp H Sk · (envOf (bs.reverse ++
                ((zeroRec C.fields (fs.take Q.length)).reverse ++ a.reverse)))) := by
            rw [List.map_map]
            refine List.map_congr_left fun y hy => ?_
            simp only [Function.comp]
            rw [interp_rename_env H S (ρ' := envOf (bs.reverse ++ ((fs.take Q.length).reverse ++ a.reverse)))
              (fun n => by rw [← hbl, ← List.length_reverse]; exact envOf_upN hξ bs.reverse n),
              interp_decl hbelow (hsc.2 y hy)]
            have := interp_unused (H := H) (S := Sk) (DW.unused C hC) hQc (mem_termsAt_index hget hy) hQl
              bs.reverse a.reverse (by simp [hbl])
            simpa only [List.append_assoc] using this
          rw [hP', hx', hpv, hys]
        obtain ⟨x', hx'get, hxf⟩ := hmem.recAt Q.length p (semTele H Sk Δ)
          (fun env => ys.map (interp H Sk · (envOf env))) (by simp [hget, sField])
        rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx'get
        subst hx'get
        rw [zeroed_sField] at hxf
        simp only [List.append_nil] at hxf
        show r ∈ₛ El (interp H S (pis (renameTele (Decl.ihRen M.length fs.length Q.length rsDone.length) 0 Δ)
          (Tm.apps (.var (rsDone.length + fs.length + M.length - 1 - p + Δ.length))
            (ys.map (Tm.rename (upN Δ.length (Decl.ihRen M.length fs.length Q.length rsDone.length))) ++
              [Tm.apps (.var (rsDone.length + fs.length - 1 - Q.length + Δ.length)) (paramVars Δ.length 0)]))
            (ms.getD p 0))
          (envOf (rsDone.reverse ++ fs.reverse ++ M ++ a.reverse)))
        by_cases hm : Δ = [] ∨ ms.getD p 0 ≠ 0
        · have hm' : renameTele (Decl.ihRen M.length fs.length Q.length rsDone.length) 0 Δ = [] ∨
              ms.getD p 0 ≠ 0 := by
            rcases hm with hm | hm
            · left; subst hm; rfl
            · exact Or.inr hm
          rw [mem_El_pis hm', hr, ihVal, ite_eq_left (hm.imp_left (semTele_eq_nil (H := H) (S := Sk)).2),
            ← TeleEq.lamsS_eq hTE (fun _ _ => rfl)]
          refine fun_lamsS fun bs hbs => ?_
          have hbs' := hTE.fit.1 hbs
          rw [hbody bs hbs']
          have := hleaf bs hbs'
          rw [idxs_eq, motT_nat] at this
          exact this
        · have hm0 : ms.getD p 0 = 0 := Classical.byContradiction fun hne => hm (Or.inr hne)
          rw [hr, ihVal, ite_eq_right (fun h => hm (h.imp_left (semTele_eq_nil (H := H) (S := Sk)).1)), hm0]
          refine holds_pis_zero fun bs hbs => ?_
          have hbs' := hTE.fit.1 hbs
          rw [hbody bs hbs']
          have hf := hfp bs hbs'
          simp only [List.append_assoc] at hf
          have hl := hleaf bs hbs'
          rw [idxs_eq, motT_nat] at hl
          have hz := hP0 p dp hp hm0 _ _ _ hf (hxf.leaf hbs') hl
          rw [← hz]
          exact hl
      · rw [show empty = fieldVal (.recur p Δ ys hh) fs[Q.length] from rfl, ← hzt] at h
        have := method_ihs DW hC ms hM hMn hfl hP0 hmem hfit (Fs := Fs) (Q := Q ++ [.recur p Δ ys hh])
          (rsDone := rsDone ++ [r]) (by simp [hQ])
          (by rw [List.length_append, List.length_singleton]; exact h)
        rw [List.length_append, List.length_singleton, List.length_append, List.length_singleton]
          at this
        simpa using this

/-- The method's result is member `j`'s motive at the constructor's indices
and value. -/
theorem method_result (DW : DeclWith (Valid H Sk) k B d) {j c : Nat} {C : Ctor}
    (hc : d.ctors[c]? = some C) {a M fs rs : List ZFSet.{u}} {P : ZFSet.{u}} (hM : M[M.length - 1 - j]? = some P)
    (hjM : j < M.length) (hfl : fs.length = C.fields.length)
    (hrl : rs.length = Decl.Ctor.recCount C)
    (hhead : interp H S (d.ctorApp k j c (Decl.Ctor.recCount C + C.fields.length + M.length)
      (paramVars C.fields.length (Decl.Ctor.recCount C))) (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse)) =
        val c fs) :
    interp H S (Decl.methodResult k d M.length j c C) (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse)) =
      apps P (C.result.map (interp H Sk · (envOf ((zeroRec C.fields fs).reverse ++ a.reverse))) ++
        [val c fs]) := by
  have hC := List.mem_of_getElem? hc
  simp only [Decl.methodResult]
  rw [interp_apps, List.map_append, List.map_map]
  have hP : interp H S (.var (Decl.Ctor.recCount C + C.fields.length + M.length - 1 - j))
      (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse)) = P := by
    show envOf _ _ = P
    simp only [List.append_assoc]
    rw [envOf_append_ge (by simp; omega), envOf_append_ge (by simp; omega),
      envOf_append_lt (by simp; omega)]
    unfold envOf
    have e : Decl.Ctor.recCount C + C.fields.length + M.length - 1 - j - rs.reverse.length -
        fs.reverse.length = M.length - 1 - j := by simp; omega
    rw [e, hM]; rfl
  have hres : ∀ y ∈ C.result,
      ((fun x => interp H S x (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse))) ∘
        fun y => y.rename fun n => Tm.liftAt C.fields.length M.length n + Decl.Ctor.recCount C) y =
      interp H Sk y (envOf ((zeroRec C.fields fs).reverse ++ a.reverse)) := fun y hy => by
    simp only [Function.comp]
    rw [interp_rename_env H S (ρ' := envOf (fs.reverse ++ a.reverse)) fun n => by
      have := envOf_ihRename (R₁ := rs.reverse) (fs := fs) (M := M) (a := a) (Nat.le_refl _) n
      simp only [List.length_reverse, Nat.add_sub_cancel, List.take_length] at this
      rw [hfl, hrl] at this
      exact this]
    rw [interp_decl hbelow ((DW.inScope.2 C hC).1 y hy)]
    exact interp_unused₀ (DW.unused C hC) (Nat.le_refl _) (by simp [Ctor.termsAt, hy]) hfl _
  rw [hP, List.map_congr_left hres]
  congr 2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact hhead

omit hglob hbelow in
theorem ihsOk_length {a : List ZFSet.{u}} {T : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {ml : Nat → Nat} :
    {Fs : List Field} → {pre xs rs : List ZFSet.{u}} → IhsOk a T ml (Fs.map (sField H Sk)) pre xs rs →
    rs.length = (Fs.filter Field.isRec).length
  | [], _, xs, rs, h => by rw [ihsOk_nil h]; rfl
  | .plain _ _ :: _, _, _ :: _, _, h => by
    simp only [List.filter_cons, Field.isRec]; exact ihsOk_length h
  | .recur _ _ _ _ :: _, _, _ :: _, _ :: _, ⟨_, h⟩ => by
    simp only [List.filter_cons, Field.isRec, ↓reduceIte, List.length_cons]
    exact congrArg (· + 1) (ihsOk_length h)
  | .plain _ _ :: _, _, [], _, h => h.elim
  | .recur _ _ _ _ :: _, _, [], _, h => h.elim
  | .recur _ _ _ _ :: _, _, _ :: _, [], h => h.elim

omit hbelow in
/-- A recursor, applied to all its arguments. -/
theorem apps_elim {i : Nat} (hi : B[i]? = some d) (ms : List Nat) {ps Ps Ms xs : List ZFSet.{u}} {x : ZFSet.{u}}
    (htop : ∀ v ∈ ps ++ Ps ++ Ms ++ xs ++ [x], v ∈ₛ top H) (hpl : ps.length = d.uniform)
    (hPl : Ps.length = B.length) (hMl : Ms.length = B.ctors.length) (hxl : xs.length = d.indices.length) :
    apps (S (.elim k i ms)) (ps ++ Ps ++ Ms ++ xs ++ [x]) =
      recV (semCtors H Sk B) ps Ms (fun p => ms.getD p 0) i x := by
  have hlenAll : (ps ++ Ps ++ Ms ++ xs ++ [x]).length =
      d.uniform + B.length + B.ctors.length + d.indices.length + 1 := by
    simp only [List.length_append, List.length_singleton, hpl, hPl, hMl, hxl]
  rw [hglob _ rfl]
  simp only [meaning, hi]
  rw [← hlenAll, apps_curry _ _ htop]
  have e1 : (ps ++ Ps ++ Ms ++ xs ++ [x]).take d.uniform = ps := by
    simp only [List.append_assoc]; exact List.take_left' hpl
  have e2 : ((ps ++ Ps ++ Ms ++ xs ++ [x]).drop (d.uniform + B.length)).take B.ctors.length = Ms := by
    have : (ps ++ Ps).length = d.uniform + B.length := by simp [hpl, hPl]
    rw [show ps ++ Ps ++ Ms ++ xs ++ [x] = (ps ++ Ps) ++ (Ms ++ (xs ++ [x])) by
        simp only [List.append_assoc],
      List.drop_left' this, List.take_left' hMl]
  have e3 : (ps ++ Ps ++ Ms ++ xs ++ [x]).getLastD empty = x := by
    rw [List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
  rw [e1, e2, e3]

/-- Data-Elim, in the model. -/
theorem elim_mem (BW : BlockWith (Valid H Sk) sk k B) {i : Nat} (hi : B[i]? = some d) (ms : List Nat)
    {ps Ps Ms xs : List ZFSet.{u}} {x : ZFSet.{u}} (hpl : ps.length = d.uniform) (hPl : Ps.length = B.length)
    (hMl : Ms.length = B.ctors.length)
    (hA : ArgsOk H S [] (ps ++ Ps ++ Ms ++ xs ++ [x]) (B.elimTele k i d ms))
    (hN : NestedSound H S Sk k B ps)
    (hhead : ∀ (j : Nat) (dj : Decl) (c : Nat) (C : Ctor) (rs M fs : List ZFSet.{u}), B[j]? = some dj → dj.ctors[c]? = some C →
      fs.length = C.fields.length → rs.length = Decl.Ctor.recCount C → (∀ v ∈ fs, v ∈ₛ top H) →
      interp H S (dj.ctorApp k j c (Decl.Ctor.recCount C + C.fields.length + M.length)
        (paramVars C.fields.length (Decl.Ctor.recCount C))) (envOf (rs.reverse ++ fs.reverse ++ M ++ ps.reverse)) =
          val c fs) :
    apps (S (.elim k i ms)) (ps ++ Ps ++ Ms ++ xs ++ [x]) ∈ₛ El (apps (Ps.getD i empty) (xs ++ [x])) := by
  have hd := List.mem_of_getElem? hi
  have DW := BW.decls d hd
  have hT1 : (d.params.take d.uniform).length = d.uniform := by
    rw [List.length_take]; exact Nat.min_eq_left DW.uniform_le
  have hT2 : (B.mapIdx fun j dj => (Decl.motive k dj j (ms.getD j 0), Decl.motiveSort dj (ms.getD j 0))).length =
      B.length := List.length_mapIdx
  have hT3 : (B.ctors.mapIdx fun q e => Decl.method k (B[e.1]?.getD d) ms (B.length + q) e.1 e.2.1 e.2.2).length =
      B.ctors.length := List.length_mapIdx
  have hT4 : (d.indices.mapIdx fun ii A => (Tm.lift ii (B.length + B.ctors.length) A.1, A.2)).length =
      d.indices.length := List.length_mapIdx
  simp only [Block.elimTele] at hA
  have hAll := hA
  have hxl : xs.length = d.indices.length := by
    have := hA.length
    simp only [List.length_append, List.length_singleton, hT1, hT2, hT3, hT4, hpl, hPl, hMl] at this
    omega
  obtain ⟨hA, hA5⟩ := (ArgsOk.append (by simp [hpl, hPl, hMl, hxl, hT1, hT3, hT4])).1 hA
  obtain ⟨hA, hA4⟩ := (ArgsOk.append (by simp [hpl, hPl, hMl, hT1, hT3])).1 hA
  obtain ⟨hA, hA3⟩ := (ArgsOk.append (by simp [hpl, hPl, hT1])).1 hA
  obtain ⟨hA1, hA2⟩ := (ArgsOk.append (by simp [hpl, hT1])).1 hA
  have hA1' := (params_congr hbelow DW).1 hA1
  -- The value is in the family at its indices.
  obtain ⟨-, hmaj, -⟩ := hA5
  simp only [List.nil_append] at hmaj hA4
  have hx : Member (semCtors H Sk B) ps (nat i :: xs) x := by
    cases hdk : d.key with
    | none =>
      have hn : d.nest = none := by cases h : d.nest <;> simp_all [Decl.key]
      rw [Decl.former_of_none k hn, interp_apps, List.map_append] at hmaj
      have hpv : (paramVars d.uniform (d.indices.length + B.ctors.length + B.length)).map
          (interp H S · (envOf (ps ++ Ps ++ Ms ++ xs).reverse)) = ps := by
        have := paramVars_interp' (H := H) (S := S) (L := xs.reverse ++ Ms.reverse ++ Ps.reverse) (a := ps)
          (R := []) (j := d.indices.length + B.ctors.length + B.length) (by simp [hxl, hMl, hPl]; omega) hpl
        simpa using this
      have hxv : (paramVars d.indices.length 0).map
          (interp H S · (envOf (ps ++ Ps ++ Ms ++ xs).reverse)) = xs := by
        have := paramVars_interp' (H := H) (S := S) (L := []) (a := xs) (R := Ms.reverse ++ Ps.reverse ++ ps.reverse)
          (j := 0) rfl hxl
        simpa using this
      rw [hpv, hxv] at hmaj
      have htop4 : ∀ v ∈ ps ++ xs, v ∈ₛ top H := fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        · exact hA1.top v hv
        · exact hA4.top v hv
      have hlen : (ps ++ xs).length = d.params.length := by
        rw [List.length_append, hpl, hxl, Decl.indices, List.length_drop]; have := DW.uniform_le; omega
      change x ∈ₛ El (apps (S (.data k i)) (ps ++ xs)) at hmaj
      rw [apps_data hglob hi htop4 hlen, Family.El_dataCode, List.take_left' hpl, List.drop_left' hpl] at hmaj
      exact (mem_famSet (bounded BW hd hA1')).1 hmaj
    | some key =>
      have hind : d.indices = [] := nested_no_indices BW hd hdk
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hxl, hind]; rfl)
      rw [hind] at hmaj
      unfold Decl.former at hmaj
      have e : (ps ++ Ps ++ Ms ++ []).reverse = (Ms.reverse ++ Ps.reverse) ++ ps.reverse := by simp
      rw [hdk, e, interp_recHead hbelow (by simp [paramVars, Tm.globsBelow]) (by simp [hMl, hPl]) hpl] at hmaj
      exact (hN i d key hi hdk [] (by rw [hind]; trivial) x).1 (by simpa [paramVars] using hmaj)
  -- Each member's motive.
  have hmot : ∀ p dp, B[p]? = some dp → Ps.getD p empty ∈ₛ
      El (interp H S (Decl.motive k dp p (ms.getD p 0)) (envOf ((Ps.take p).reverse ++ ps.reverse))) := by
    intro p dp hp
    have hpn : p < B.length := (List.getElem?_eq_some_iff.1 hp).1
    have := ArgsOk.get H S hA2 p (by omega) (by rw [hT2]; exact hpn)
    simp only [List.getElem_mapIdx] at this
    rw [show B[p] = dp from (List.getElem?_eq_some_iff.1 hp).2] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simpa using this
  -- A motive into a proposition has proofs for values.
  have hP0 : ∀ p dp, B[p]? = some dp → ms.getD p 0 = 0 → ∀ ys y z, ArgsOk H Sk ps ys dp.indices →
      Member (semCtors H Sk B) ps (nat p :: ys) y → z ∈ₛ El (apps (Ps.getD p empty) (ys ++ [y])) →
      z = empty := by
    intro p dp hp hm0 ys y z hys hy hz
    have hdp := List.mem_of_getElem? hp
    have DWp := BW.decls dp hdp
    have hpn : p < B.length := (List.getElem?_eq_some_iff.1 hp).1
    have hPm := hmot p dp hp
    unfold Decl.motive at hPm
    have hyl : ys.length = dp.indices.length := hys.length
    have hPt : ((Ps.take p).reverse).length = p := by simp; omega
    have hfitI : TeleFit H S ((Ps.take p).reverse ++ ps.reverse) (Decl.liftTele p 0 dp.indices) ys := by
      have := (teleFit_liftTele H S (M := (Ps.take p).reverse) (R := ps.reverse) (Δ := dp.indices) (X := [])
        (vs := ys)).2 (by simpa using ArgsOk.teleFit H S ((indices_congr hbelow DWp).2 hys))
      rw [hPt] at this
      simpa using this
    have h1 := apps_mem_pis H S hPm hfitI
    have hps' : ArgsOk H Sk [] ps (dp.params.take dp.uniform) := (args_iff_of_block BW hd hdp).2 hA1'
    have hpl' : ps.length = dp.uniform := by rw [hpl, BW.uniform_eq hd hdp]
    have hy' : y ∈ₛ El (interp H S (dp.former k p (dp.indices.length + p) (paramVars dp.indices.length 0))
        (envOf (ys.reverse ++ ((Ps.take p).reverse ++ ps.reverse)))) := by
      unfold Decl.former
      have e2 : (paramVars dp.indices.length 0).map
          (interp H Sk · (envOf ((ys.reverse ++ (Ps.take p).reverse) ++ ps.reverse))) = ys := by
        have := paramVars_interp' (H := H) (S := Sk) (L := []) (a := ys) (R := (Ps.take p).reverse ++ ps.reverse)
          (j := 0) rfl hyl
        simpa [List.append_assoc] using this
      have e3 : ys.reverse ++ ((Ps.take p).reverse ++ ps.reverse) =
          (ys.reverse ++ (Ps.take p).reverse) ++ ps.reverse := by simp
      rw [e3, interp_recHead hbelow (by simp [paramVars, Tm.globsBelow]) (by simp [hyl]; omega) hpl', e2]
      exact (member_iff_mset hglob BW hN hp hps' hys).2 hy
    have h2 := app_mem_pi H S h1 hy'
    rw [El_sort, hm0] at h2
    rw [apps_append] at hz
    exact eq_empty H h2 hz
  -- The recursor.
  have htopAll := hAll.top
  rw [apps_elim H S hglob hi ms htopAll hpl hPl hMl hxl]
  have hgoal : El (apps (Ps.getD i empty) (xs ++ [x])) = El (motT (fun p => Ps.getD p empty) (nat i :: xs) x) := by
    rw [motT_nat]
  rw [hgoal]
  suffices h : recV (semCtors H Sk B) ps Ms (fun p => ms.getD p 0) (memberOf (nat i :: xs)) x ∈ₛ
      El (motT (fun p => Ps.getD p empty) (nat i :: xs) x) by
    rwa [memberOf_cons] at h
  refine recV_mem semCtors_tagged (fun q C' fs hc' hF rs hI => ?_) hx
  obtain ⟨j, c, C, dj, hj, hc, rfl, rfl⟩ := semCtors_get hc'
  have hdj := List.mem_of_getElem? hj
  have DWj := BW.decls dj hdj
  have hC := List.mem_of_getElem? hc
  have hq := Block.ctors_get hj hc
  have hql : B.offset j + c < B.ctors.length := (List.getElem?_eq_some_iff.1 hq).1
  have hqm : B.offset j + c < Ms.length := by omega
  have hfl : fs.length = C.fields.length := by simpa [sCtor] using hF.length
  have hjn : j < B.length := (List.getElem?_eq_some_iff.1 hj).1
  have hu : dj.uniform = d.uniform := BW.uniform_eq hd hdj
  have hlv : dj.level = d.level := BW.level_eq hd hdj
  have hplj : ps.length = dj.uniform := by rw [hpl, hu]
  have hA1j : ArgsOk H Sk [] ps (dj.params.take dj.uniform) := (args_iff_of_block BW hd hdj).2 hA1'
  -- The method's type.
  have hmeth := ArgsOk.get H S hA3 (B.offset j + c) hqm (by rw [hT3]; exact hql)
  simp only [List.getElem_mapIdx] at hmeth
  rw [show B.ctors[B.offset j + c] = (j, c, C) from (List.getElem?_eq_some_iff.1 hq).2, hj,
    Option.getD_some] at hmeth
  simp only [Decl.method, List.nil_append] at hmeth
  have eM : (ps ++ Ps ++ Ms.take (B.offset j + c)).reverse =
      ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse) ++ ps.reverse := by simp
  rw [eM] at hmeth
  have hMlen : ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse).length = B.length + (B.offset j + c) := by
    simp [List.length_take]; omega
  rw [← hMlen] at hmeth
  have hM : ∀ p, p < B.length → ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse)[
      ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse).length - 1 - p]? = some (Ps.getD p empty) := by
    intro p hp
    rw [hMlen, List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega),
      List.getD_eq_getElem?_getD]
    simp only [List.length_reverse, List.length_take, hPl]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    congr 2; omega
  have hMn : B.length ≤ ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse).length := by rw [hMlen]; omega
  -- The fields' binders.
  have hF' : FieldsOk ps (Member (semCtors H Sk B) ps) (C.fields.map (sField H Sk)) [] fs := by
    simpa [sCtor] using hF
  have w := walk (fun d' hd' => BW.uniform_eq hdj hd') (C := C) (P := []) (done := [])
    (R := Member (semCtors H Sk B) ps) (Rest := []) (DWj.fields C hC) (by simp) rfl
    (by simpa [zeroRec_nil] using envOk_params hA1j) hplj (by simpa [zeroRec_nil] using hF')
  have part1 := method_fields H S hbelow DWj hC hplj (M := (Ms.take (B.offset j + c)).reverse ++ Ps.reverse)
    (Fs := C.fields) (P := []) (done := []) (fs := fs) rfl rfl (by simpa [zeroRec_nil] using hF')
    (fun i' p Δ ys hh bs y hi' hbs hy => by
      obtain ⟨dp, hp, hfit⟩ := w.2 i' p Δ ys hh hi'
      obtain ⟨dp', hp', rfl⟩ := (DWj.fields C hC).head_key p Δ ys hh (List.mem_of_getElem? hi')
      rw [hp] at hp'; cases hp'
      have hdp := List.mem_of_getElem? hp
      exact (member_iff_mset hglob BW hN hp
        ((args_iff_of_block BW hd hdp).2 hA1') (hfit bs hbs)).2 hy)
  have part2 := method_ihs H S hbelow DWj hC ms (M := (Ms.take (B.offset j + c)).reverse ++ Ps.reverse)
    (fs := fs) (Pof := fun p => Ps.getD p empty) hM hMn hfl hP0 hF'
    (fun i' p Δ ys hh hi' => by
      obtain ⟨dp, hp, hfit⟩ := w.2 i' p Δ ys hh hi'
      exact ⟨dp, hp, fun bs hbs => by simpa using hfit bs (by simpa using hbs)⟩)
    (Fs := C.fields) (Q := []) (rsDone := []) rfl (by simpa [sCtor, zeroRec_nil] using hI)
  have hrl : rs.length = Decl.Ctor.recCount C := by
    have := ihsOk_length H (Sk := Sk) (Fs := C.fields) (by simpa [sCtor] using hI)
    simpa [Decl.Ctor.recCount] using this
  have htopfs : ∀ v ∈ ps ++ fs, v ∈ₛ top H := fun v hv => by
    rcases List.mem_append.1 hv with hv | hv
    · exact hA1.top v hv
    · exact member_fields_top BW hd hA1' hc' hF v hv
  have hfit : TeleFit H S ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse ++ ps.reverse)
      (Decl.methodTele k dj ms ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse).length C) (fs ++ rs) := by
    unfold Decl.methodTele Decl.fieldTele
    refine TeleFit.append H S ?_ ?_ ?_
    · rw [Decl.liftTele_length, Ctor.tele, fieldsTele_length, hfl]
    · simpa [Ctor.tele] using part1
    · rw [← hfl]; simpa using part2
  have := apps_mem_pis H S hmeth hfit
  have hMj : ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse)[
      ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse).length - 1 - j]? = some (Ps.getD j empty) := hM j hjn
  rw [show (fs ++ rs).reverse ++ ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse ++ ps.reverse) =
      rs.reverse ++ fs.reverse ++ ((Ms.take (B.offset j + c)).reverse ++ Ps.reverse) ++ ps.reverse by simp,
    method_result H S hglob hbelow DWj hc hMj (by omega) hfl hrl
      (hhead j dj c C rs _ fs hj hc hfl hrl fun v hv => htopfs v (List.mem_append_right _ hv))] at this
  rw [List.getElem?_eq_getElem hqm]
  simp only [resultOf, sCtor, zeroed_sField, motT_nat, Option.getD_some]
  exact this

omit hglob hbelow in
theorem interp_getD (ts : List Tm) (c : Nat) (ρ : Nat → ZFSet.{u}) :
    interp H S (ts.getD c .irr) ρ = (ts.map (interp H S · ρ))[c]?.getD empty := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ts[c]? <;> rfl

/-- The induction hypotheses Data-Iota passes are the recursor's results. -/
theorem interp_ihArgs (BW : BlockWith (Valid H Sk) sk k B) (hd : d ∈ B) {C : Ctor} (hC : C ∈ d.ctors)
    (ms : List Nat) {ps Ps Ms fs : List Tm} {ρ : Nat → ZFSet.{u}}
    (hpl : ps.length = d.uniform) (hPl : Ps.length = B.length) (hMl : Ms.length = B.ctors.length)
    (hfl : fs.length = C.fields.length)
    (hps : ArgsOk H Sk [] (ps.map (interp H S · ρ)) (d.params.take d.uniform))
    (htop : ∀ v ∈ (ps ++ Ps ++ Ms ++ fs).map (interp H S · ρ), v ∈ₛ top H)
    (hmem : FieldsOk (ps.map (interp H S · ρ)) (Member (semCtors H Sk B) (ps.map (interp H S · ρ)))
      (C.fields.map (sField H Sk)) [] (fs.map (interp H S · ρ)))
    (hfit : ∀ (i p : Nat) (Δ : List (Tm × Nat)) (ys : List Tm) hh, C.fields[i]? = some (Field.recur p Δ ys hh) →
      ∃ dp, B[p]? = some dp ∧ ∀ bs,
      BranchFit (semTele H Sk Δ) ((zeroRec C.fields ((fs.map (interp H S · ρ)).take i)).reverse ++
        (ps.map (interp H S · ρ)).reverse) bs →
      ArgsOk H Sk (ps.map (interp H S · ρ))
        (ys.map (interp H Sk · (envOf (bs.reverse ++ (zeroRec C.fields ((fs.map (interp H S · ρ)).take i)).reverse ++
          (ps.map (interp H S · ρ)).reverse)))) dp.indices) :
    {Fs Q : List Field} → C.fields = Q ++ Fs →
    (Decl.ihArgs k ms ps Ps Ms fs Fs Q.length).map (interp H S · ρ) =
      ihs (ps.map (interp H S · ρ)) (fun p => ms.getD p 0)
        (recV (semCtors H Sk B) (ps.map (interp H S · ρ)) (Ms.map (interp H S · ρ)) (fun p => ms.getD p 0))
        (Fs.map (sField H Sk)) (zeroRec C.fields ((fs.map (interp H S · ρ)).take Q.length)).reverse
        ((fs.map (interp H S · ρ)).drop Q.length)
  | [], Q, hQ => by
    have : Q.length = fs.length := by rw [hfl, hQ]; simp
    simp [Decl.ihArgs, ihs, this]
  | F :: Fs, Q, hQ => by
    have hlt : Q.length < fs.length := by rw [hfl, hQ]; simp
    have hget : C.fields[Q.length]? = some F := by rw [hQ, List.getElem?_append_right (Nat.le_refl _)]; simp
    have hdrop : (fs.map (interp H S · ρ)).drop Q.length =
        interp H S fs[Q.length] ρ :: (fs.map (interp H S · ρ)).drop (Q.length + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; simp
    have htake : (fs.map (interp H S · ρ)).take (Q.length + 1) =
        (fs.map (interp H S · ρ)).take Q.length ++ [interp H S fs[Q.length] ρ] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt)]; simp
    have hzt : (zeroRec C.fields ((fs.map (interp H S · ρ)).take (Q.length + 1))).reverse =
        fieldVal F (interp H S fs[Q.length] ρ) :: (zeroRec C.fields ((fs.map (interp H S · ρ)).take Q.length)).reverse := by
      have hl' : ((fs.map (interp H S · ρ)).take Q.length).length = Q.length := by simp; omega
      rw [htake, zeroRec_snoc (F := F) (by rw [hl']; exact hget)]
      simp
    rw [hdrop]
    cases F with
    | plain A l =>
      have := interp_ihArgs BW hd hC ms hpl hPl hMl hfl hps htop hmem hfit (Fs := Fs) (Q := Q ++ [.plain A l])
        (by simp [hQ])
      simp only [List.length_append, List.length_singleton] at this
      rw [hzt] at this
      simpa [Decl.ihArgs, ihs, sField, fieldVal] using this
    | recur p Δ ys hh =>
      have := interp_ihArgs BW hd hC ms hpl hPl hMl hfl hps htop hmem hfit (Fs := Fs) (Q := Q ++ [.recur p Δ ys hh])
        (by simp [hQ])
      simp only [List.length_append, List.length_singleton] at this
      rw [hzt] at this
      simp only [Decl.ihArgs, List.map_cons, sField, ihs, List.cons.injEq]
      refine ⟨?_, by simpa [fieldVal] using this⟩
      have DW := BW.decls d hd
      have hsc : (∀ q ∈ Δ, q.1.globsBelow k) ∧ ∀ y ∈ ys, y.globsBelow k :=
        (DW.inScope.2 C hC).2 (.recur p Δ ys hh) (List.mem_of_getElem? hget)
      have hQc : Q.length ≤ C.fields.length := by rw [hQ]; simp
      have hQl : ((fs.map (interp H S · ρ)).take Q.length).length = Q.length := by simp; omega
      have hts : ((ps ++ fs.take Q.length).map (interp H S · ρ)).reverse =
          ((fs.map (interp H S · ρ)).take Q.length).reverse ++ (ps.map (interp H S · ρ)).reverse := by
        simp [List.map_take]
      have hx : interp H S (fs.getD Q.length .irr) ρ = interp H S fs[Q.length] ρ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
      obtain ⟨dp, hp, hfp⟩ := hfit Q.length p Δ ys hh hget
      have hdp := List.mem_of_getElem? hp
      unfold ihVal
      split
      next hm =>
        rw [ite_eq_left (hm.imp_left (semTele_eq_nil (H := H) (S := Sk)).2)]
        have hTE := teleEq_subst H S (S₂ := Sk) (ts := ps ++ fs.take Q.length) (ρ := ρ)
          (Z := (zeroRec C.fields ((fs.map (interp H S · ρ)).take Q.length)).reverse ++ (ps.map (interp H S · ρ)).reverse)
          Δ 0 (fun j hj bsR hbs => by
            rw [hts, interp_decl hbelow (hsc.1 _ (List.getElem_mem hj))]
            have := interp_unused (H := H) (S := Sk) (DW.unused C hC) hQc (mem_termsAt_branch hget hj) hQl bsR
              (ps.map (interp H S · ρ)).reverse (by omega)
            simpa only [List.append_assoc] using this) [] rfl
        have hl := interp_lams H S (Tm.apps (.glob (.elim k p ms)) ((ps ++ Ps ++ Ms).map (shiftN Δ.length) ++
            ys.map (substLUnder Δ.length (ps ++ fs.take Q.length)) ++
            [Tm.apps (shiftN Δ.length (fs.getD Q.length .irr)) (paramVars Δ.length 0)])) ρ
          (substTele (ps ++ fs.take Q.length) 0 Δ) []
        simp only [consL] at hl
        rw [hl]
        refine TeleEq.lamsS_eq hTE fun bs hbs => ?_
        have hbl : bs.length = Δ.length := by have := hbs.length; simpa [semTele] using this
        simp only [List.append_nil]
        rw [interp_apps, List.map_append, List.map_append, List.map_cons, List.map_nil, interp_apps]
        have e1 : ((ps ++ Ps ++ Ms).map (shiftN Δ.length)).map (interp H S · (consL bs.reverse ρ)) =
            (ps ++ Ps ++ Ms).map (interp H S · ρ) := by
          rw [List.map_map]
          refine List.map_congr_left fun t _ => ?_
          simp only [Function.comp]
          rw [← hbl, ← List.length_reverse]
          exact interp_shiftN_consL H S t bs.reverse ρ
        have e2 : (ys.map (substLUnder Δ.length (ps ++ fs.take Q.length))).map
            (interp H S · (consL bs.reverse ρ)) =
            ys.map (interp H Sk · (envOf (bs.reverse ++ (zeroRec C.fields ((fs.map (interp H S · ρ)).take Q.length)).reverse ++
              (ps.map (interp H S · ρ)).reverse))) := by
          rw [List.map_map]
          refine List.map_congr_left fun y hy => ?_
          simp only [Function.comp]
          rw [← hbl, ← List.length_reverse, interp_substLUnder, hts, interp_decl hbelow (hsc.2 y hy)]
          have := interp_unused (H := H) (S := Sk) (DW.unused C hC) hQc (mem_termsAt_index hget hy) hQl
            bs.reverse (ps.map (interp H S · ρ)).reverse (by simp [hbl])
          simpa only [List.append_assoc] using this
        have e3 : interp H S (shiftN Δ.length (fs.getD Q.length .irr)) (consL bs.reverse ρ) =
            interp H S fs[Q.length] ρ := by
          rw [← hbl, ← List.length_reverse, interp_shiftN_consL, hx]
        have e4 : (paramVars Δ.length 0).map (interp H S · (consL bs.reverse ρ)) = bs := by
          rw [← hbl, ← List.length_reverse, paramVars_consL, List.reverse_reverse]
        rw [e1, e2, e3, e4]
        show apps (S (.elim k p ms)) _ = _
        have hf := hfp bs hbs
        obtain ⟨x', hx'get, hxf⟩ := hmem.recAt Q.length p (semTele H Sk Δ)
          (fun env => ys.map (interp H Sk · (envOf env))) (by simp [hget, sField])
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hx'get
        subst hx'get
        rw [zeroed_sField] at hxf
        simp only [List.append_nil] at hxf
        have hleafm := hxf.leaf hbs
        simp only [List.map_append]
        refine apps_elim H S hglob hp ms (ps := ps.map (interp H S · ρ)) (Ps := Ps.map (interp H S · ρ))
          (Ms := Ms.map (interp H S · ρ)) ?_ (by simp [hpl, BW.uniform_eq hd hdp]) (by simp [hPl])
          (by simp [hMl]) hf.length
        intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with ((((hv | hv) | hv) | hv) | hv)
        · exact htop v (by simp_all)
        · exact htop v (by simp_all)
        · exact htop v (by simp_all)
        · exact hf.top v hv
        · subst hv
          exact member_top BW hd hps hleafm
      next hm =>
        rw [ite_eq_right (fun h => hm (h.imp_left (semTele_eq_nil (H := H) (S := Sk)).1))]
        rfl

end Method

/-! ## Inductive types in the signature -/

theorem interp_data {sig : Sig} (hG : Good H sig) {k i : Nat} {B : Block} {d : Decl} (hk : sig[k]? = some B)
    (hi : B[i]? = some d) {as : List Tm} {ρ : Nat → ZFSet.{u}}
    (has : ArgsOk H (semSig H sig) [] (as.map (interp H (semSig H sig) · ρ)) d.params) :
    interp H (semSig H sig) (Tm.apps (.glob (.data k i)) as) ρ =
      dataCode (semCtors H (semSig H (sig.take k)) B) ((as.map (interp H (semSig H sig) · ρ)).take d.uniform) k i
        (nat i :: (as.map (interp H (semSig H sig) · ρ)).drop d.uniform) := by
  obtain ⟨_, hglob, _⟩ := declAt H hG hk
  rw [interp_apps]
  exact apps_data hglob hi has.top has.length

theorem interp_ctorApp {sig : Sig} (hG : Good H sig) {k i c : Nat} {B : Block} {d : Decl} {C : Ctor}
    (hk : sig[k]? = some B) (hi : B[i]? = some d) (hc : d.ctors[c]? = some C) {ps fs : List Tm}
    {ρ : Nat → ZFSet.{u}}
    (hps : ArgsOk H (semSig H sig) [] (ps.map (interp H (semSig H sig) · ρ)) (d.params.take d.uniform))
    (hfs : ArgsOk H (semSig H sig) (ps.map (interp H (semSig H sig) · ρ))
      (fs.map (interp H (semSig H sig) · ρ)) (C.tele k d)) :
    interp H (semSig H sig) (Tm.apps (.glob (.ctor k i c)) (ps ++ fs)) ρ =
      val c (fs.map (interp H (semSig H sig) · ρ)) := by
  obtain ⟨BW, hglob, _⟩ := declAt H hG hk
  have DW := BW.decls d (List.mem_of_getElem? hi)
  rw [interp_apps, List.map_append]
  refine apps_ctor hglob hi hc (fun v hv => ?_) ?_ ?_
  · rcases List.mem_append.1 hv with hv | hv
    · exact hps.top v hv
    · exact hfs.top v hv
  · rw [hps.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
  · rw [hfs.length, Ctor.tele, fieldsTele_length]
/-- Casting fields is the identity in the model. -/
theorem interp_castFields (k : Nat) (d : Decl) (ps ps' fs : List Tm) (ρ : Nat → ZFSet.{u}) :
    (Fs : List Field) → (j : Nat) → (done : List Tm) → j + Fs.length ≤ fs.length →
    (d.castFields k ps ps' fs Fs j done).map (interp H S · ρ) =
      done.map (interp H S · ρ) ++ ((fs.drop j).take Fs.length).map (interp H S · ρ)
  | [], _, done, _ => by simp [Decl.castFields]
  | F :: Fs, j, done, h => by
    simp only [Decl.castFields]
    rw [interp_castFields k d ps ps' fs ρ Fs (j + 1) _ (by simp at h; omega)]
    have hj : j < fs.length := by simp at h; omega
    rw [List.drop_eq_getElem_cons hj]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.take_succ_cons,
      List.singleton_append, List.length_cons]
    congr 2
    show interp H S (fs.getD j .irr) ρ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem interp_andAll (ρ : Nat → ZFSet.{u}) :
    (Ps : List Tm) → (∀ P ∈ Ps, ∃ q, interp H S P ρ = propCode q) →
    interp H S (andAll Ps) ρ = propCode (∀ P ∈ Ps, holds (interp H S P ρ))
  | [], _ => propCode_congr ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | [P], h => by
    obtain ⟨q, e⟩ := h P List.mem_cons_self
    show interp H S P ρ = _
    rw [e]
    refine propCode_congr ⟨fun hq P' hP' => ?_, fun h => ?_⟩
    · rw [List.mem_singleton.1 hP', e, holds_propCode]; exact hq
    · have := h P List.mem_cons_self; rwa [e, holds_propCode] at this
  | P :: Q :: Ps, h => by
    show interp H S (Tm.and P (andAll (Q :: Ps))) ρ = _
    rw [Tm.and, interp_and, interp_shift,
      interp_andAll ρ (Q :: Ps) fun P' hP' => h P' (List.mem_cons_of_mem _ hP'), holds_propCode]
    refine propCode_congr ⟨fun ⟨hP, hr⟩ P' hP' => ?_, fun hall => ⟨hall P List.mem_cons_self,
      fun P' hP' => hall P' (List.mem_cons_of_mem _ hP')⟩⟩
    rcases List.mem_cons.1 hP' with e | hP'
    · exact e ▸ hP
    · exact hr P' hP'

/-- Eq-Ctor's conjunction holds when the fields that are not proofs agree. -/
theorem eqFields_iff (k : Nat) (d : Decl) (ps fs fs' : List Tm) (ρ : Nat → ZFSet.{u}) :
    (Fs : List Field) → (j : Nat) →
    (∀ P ∈ d.eqFields k ps fs fs' Fs j, ∃ q, interp H S P ρ = propCode q) ∧
    ((∀ P ∈ d.eqFields k ps fs fs' Fs j, holds (interp H S P ρ)) ↔
      ∀ i (hi : i < Fs.length), Fs[i].level d.level ≠ 0 →
        interp H S (fs.getD (j + i) .irr) ρ = interp H S (fs'.getD (j + i) .irr) ρ)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil,
      ⟨fun _ _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ h => absurd h List.not_mem_nil⟩⟩
  | F :: Fs, j => by
    have ih := eqFields_iff k d ps fs fs' ρ Fs (j + 1)
    simp only [Decl.eqFields]
    split
    next h0 =>
      refine ⟨ih.1, ih.2.trans ⟨fun h i hi hl => ?_, fun h i hi hl => ?_⟩⟩
      · cases i with
        | zero => exact absurd h0 hl
        | succ i => rw [show j + (i + 1) = j + 1 + i by omega]; exact h i (by simpa using hi) hl
      · rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) (by simpa using hi) hl
    next h0 =>
      refine ⟨fun P hP => ?_, ⟨fun h i hi hl => ?_, fun h P hP => ?_⟩⟩
      · rcases List.mem_cons.1 hP with e | hP
        · subst e; exact ⟨_, rfl⟩
        · exact ih.1 P hP
      · cases i with
        | zero =>
          have := h _ List.mem_cons_self
          rwa [show interp H S (Tm.eq _ _ _ _) ρ = propCode _ from rfl, holds_propCode] at this
        | succ i =>
          rw [show j + (i + 1) = j + 1 + i by omega]
          exact ih.2.1 (fun P hP => h P (List.mem_cons_of_mem _ hP)) i (by simpa using hi) hl
      · rcases List.mem_cons.1 hP with e | hP
        · subst e
          rw [show interp H S (Tm.eq _ _ _ _) ρ = propCode _ from rfl, holds_propCode]
          exact h 0 (by simp) h0
        · exact ih.2.2 (fun i hi hl => by
            rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) (by simpa using hi) hl) P hP

/-! ## Nested occurrences

The correspondence of Rule [Data-Nested]: at fitting parameters, a nested
member's values in its block's family are its type's values at its
arguments (`nestedSound`). One way is induction on the block's family; the
other is induction on the value, since a field of a value of `I` may be of
any earlier type (as `Option (List (Tree a))` holds a `List (Tree a)`), and
membership is well founded. Each way reads the other for the earlier
declaration `I`, so the whole is by induction on the declaration. -/

theorem consL_envOf : (bs L : List ZFSet.{u}) → consL bs (envOf L) = envOf (bs ++ L)
  | [], _ => rfl
  | b :: bs, L => by
    show cons b (consL bs (envOf L)) = _
    rw [consL_envOf bs L, cons_envOf]; rfl

/-- A nested member's constructor's fields fit at the block's parameters
exactly when its type's constructor's fields fit at the arguments. -/
theorem teleFit_nest {k kI : Nat} {d dI : Decl} {ts : List Tm} {a : List ZFSet.{u}} :
    (Fs Fs' : List Field) → (j : Nat) → (pre vs : List ZFSet.{u}) → pre.length = j → Fs.length = Fs'.length →
    (∀ j' F F', Fs[j']? = some F → Fs'[j']? = some F' →
      F'.ty k d.uniform d.level (j + j') = substLUnder (j + j') ts (F.ty kI dI.uniform dI.level (j + j'))) →
    (TeleFit H S (pre ++ a.reverse) (fieldsTele k d j Fs') vs ↔
      TeleFit H S (pre ++ (ts.map (interp H S · (envOf a.reverse))).reverse) (fieldsTele kI dI j Fs) vs)
  | [], [], _, _, vs, _, _, _ => by cases vs <;> simp [fieldsTele, TeleFit]
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, _, [], _, _, _ => by simp [fieldsTele, TeleFit]
  | F :: Fs, F' :: Fs', j, pre, v :: vs, hp, hl, h => by
    simp only [fieldsTele, TeleFit]
    have e := h 0 F F' rfl rfl
    simp only [Nat.add_zero] at e
    have e2 := interp_substLUnder H S ts (F.ty kI dI.uniform dI.level j) (envOf a.reverse) pre
    rw [consL_envOf, hp] at e2
    rw [e, e2]
    exact and_congr Iff.rfl (teleFit_nest Fs Fs' (j + 1) (v :: pre) vs (by simp [hp]) (by simpa using hl)
      (fun j' G G' hG hG' => by
        have := h (j' + 1) G G' (by simpa using hG) (by simpa using hG')
        rwa [show j + (j' + 1) = j + 1 + j' by omega] at this))

/-- The atoms' values, each in the block's universe, extend an environment. -/
theorem envOk_atoms {Sk : Glob → ZFSet.{u}} {lv : Nat} {Γ : List Tm} {L : List ZFSet.{u}}
    (hΓ : EnvOk H Sk Γ (envOf L)) : (ats : List Nat) → (cs : List ZFSet.{u}) → ats.length = cs.length →
    (∀ c ∈ cs, c ∈ₛ H.U lv) → EnvOk H Sk ((ats.map fun _ => Tm.sort lv) ++ Γ) (envOf (cs ++ L))
  | [], [], _, _ => by simpa using hΓ
  | _ :: ats, c :: cs, hl, hc => by
    rw [List.map_cons, List.cons_append, List.cons_append, ← cons_envOf, envOk_cons]
    refine ⟨envOk_atoms hΓ ats cs (by simpa using hl) fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'), ?_⟩
    rw [El_sort]
    exact hc c List.mem_cons_self

variable {H} in
/-- The arguments of a nested member fit its type's parameters. -/
theorem nest_fit {sig : Sig} (hG : Good H sig) {k : Nat} {B : Block} (hk : sig[k]? = some B) {dn : Decl}
    (hdn : dn ∈ B) {M : Nest} {BI : Block} {dI : Decl}
    (hw : NestWith (Valid H (semSig H (sig.take k))) (sig.take k) k B dn M BI dI) {a : List ZFSet.{u}}
    (ha : ArgsOk H (semSig H (sig.take k)) [] a (dn.params.take dn.uniform)) :
    ArgsOk H (semSig H (sig.take M.data)) [] (M.args.map (interp H (semSig H sig) · (envOf a.reverse)))
      dI.params := by
  obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
  have hlt : k < sig.length := (List.getElem?_eq_some_iff.1 hk).1
  obtain ⟨ats, Ds, hats, hN, hsc, hty⟩ := hw.args
  have hal : a.length = dn.uniform := by
    rw [ha.length, List.length_take]; exact Nat.min_eq_left (BW.decls dn hdn).uniform_le
  let code : Nat → ZFSet.{u} := fun p => apps (semSig H sig (.data k p)) a
  have hcodes : ∀ c ∈ ats.map code, c ∈ₛ H.U dn.level := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    obtain ⟨dp, hpB, -, hpu⟩ := hats p hp
    have hdp := List.mem_of_getElem? hpB
    have hap : ArgsOk H (semSig H (sig.take k)) [] a (dp.params.take dp.uniform) :=
      (args_iff_of_block BW hdn hdp).2 ha
    have hu : dp.uniform = dn.uniform := BW.uniform_eq hdn hdp
    have hlen : a.length = dp.params.length := by rw [hal, ← hu, hpu]
    have htk : a.take dp.uniform = a := List.take_of_length_le (by rw [hal, hu]; exact Nat.le_refl _)
    have hdr : a.drop dp.uniform = [] := List.drop_of_length_le (by rw [hal, hu]; exact Nat.le_refl _)
    have hmem := dataCode_mem BW hdp hap p [nat p]
    show apps (semSig H sig (.data k p)) a ∈ₛ _
    rw [apps_data hglob hpB hap.top hlen, htk, hdr, ← BW.level_eq hdn hdp]
    exact hmem
  have henv := envOk_atoms H (lv := dn.level) (envOk_params ha) ats (ats.map code) (by simp) hcodes
  have h1 := hty _ henv
  simp only [List.map_nil] at h1
  have e : M.args.map (interp H (semSig H sig) · (envOf a.reverse)) =
      Ds.map (interp H (semSig H (sig.take k)) · (envOf (ats.map code ++ a.reverse))) := by
    rw [hN, List.map_map]
    refine List.map_congr_left fun D hD => ?_
    simp only [Function.comp, interp_subst]
    rw [← interp_decl hbelow (hsc D hD)]
    congr 1
    funext n
    unfold atomSub
    split
    · next hn =>
      rw [interp_apps, envOf_append_lt (by simpa using hn)]
      have := paramVars_interp (H := H) (S := semSig H sig) (L := []) (a := a) (j := 0) rfl hal
      simp only [List.nil_append] at this
      rw [this]
      simp [envOf, code, List.getElem?_map, hn]
      rfl
    · next hn =>
      rw [envOf_append_ge (by simpa using hn)]
      simp only [List.length_map]
      rfl
  rw [e]
  have hkI : M.data < k := hw.data_lt
  refine (ArgsOk.congr fun p hp ρ => ?_).1 h1
  have hBI : sig[M.data]? = some BI := by
    have := hw.target; rwa [List.getElem?_take_of_lt hkI] at this
  have DWI := (hG M.data BI hBI).decls dI (List.mem_of_getElem? hw.member)
  refine interp_globs H _ (fun g hg => ?_) _ (DWI.inScope.1 p hp) ρ
  rw [← semSig_take H (Nat.le_of_lt hlt) (by omega), ← semSig_take H (by omega) hg]

variable {H} in
/-- A nested member's type, at fitting parameters, holds the values of its
type's family at the arguments. -/
theorem nest_member_iff {sig : Sig} (hG : Good H sig) {k : Nat} {B : Block} (hk : sig[k]? = some B)
    {dn : Decl} (hdn : dn ∈ B) {M : Nest} {BI : Block} {dI : Decl}
    (hw : NestWith (Valid H (semSig H (sig.take k))) (sig.take k) k B dn M BI dI) {a : List ZFSet.{u}}
    (ha : ArgsOk H (semSig H (sig.take k)) [] a (dn.params.take dn.uniform)) {p : Nat} {x : ZFSet.{u}} :
    x ∈ₛ El (mset H (semSig H sig) k p a (some (M.data, M.member, M.args)) []) ↔
      Member (semCtors H (semSig H (sig.take M.data)) BI)
        (M.args.map (interp H (semSig H sig) · (envOf a.reverse))) [nat M.member] x := by
  have hlt : k < sig.length := (List.getElem?_eq_some_iff.1 hk).1
  have hBI : sig[M.data]? = some BI := by
    have := hw.target; rwa [List.getElem?_take_of_lt hw.data_lt] at this
  obtain ⟨BWI, hglobI, _⟩ := declAt H hG hBI
  have hX := nest_fit hG hk hdn hw ha
  have hX' : ArgsOk H (semSig H (sig.take M.data)) [] (M.args.map (interp H (semSig H sig) · (envOf a.reverse)))
      (dI.params.take dI.uniform) := by rwa [hw.no_indices, List.take_length]
  have hind : dI.indices = [] := by simp [Decl.indices, hw.no_indices]
  have := member_of_El hglobI BWI hw.member (ys := []) (x := x) hX' (by rw [hind]; exact trivial)
  simpa [mset] using this

/-- The correspondence of Rule [Data-Nested]: at fitting parameters, each
nested member's values in its block's family are its type's at its
arguments. -/
theorem nestedSound {sig : Sig} (hG : Good H sig) : ∀ k B, sig[k]? = some B → ∀ d ∈ B, ∀ a,
    ArgsOk H (semSig H (sig.take k)) [] a (d.params.take d.uniform) →
    NestedSound H (semSig H sig) (semSig H (sig.take k)) k B a := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro B hk d0 hd0 a ha
  obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
  have hlt : k < sig.length := (List.getElem?_eq_some_iff.1 hk).1
  have haB : ∀ dq ∈ B, ArgsOk H (semSig H (sig.take k)) [] a (dq.params.take dq.uniform) :=
    fun dq hdq => (args_iff_of_block BW hd0 hdq).2 ha
  -- What is known of each nested member: its type, the arguments' fit, and
  -- the correspondence of its type's own block there.
  have hnest : ∀ (q : Nat) (dq : Decl) (key : Nat × Nat × List Tm), B[q]? = some dq → dq.key = some key → ∃ M BI dI, dq.nest = some M ∧
      key = (M.data, M.member, M.args) ∧ NestWith (Valid H (semSig H (sig.take k))) (sig.take k) k B dq M BI dI ∧
      sig[M.data]? = some BI ∧
      NestedSound H (semSig H sig) (semSig H (sig.take M.data)) M.data BI
        (M.args.map (interp H (semSig H sig) · (envOf a.reverse))) := by
    intro q dq key hq hkey
    obtain ⟨M, hM, rfl⟩ : ∃ M, dq.nest = some M ∧ (M.data, M.member, M.args) = key := by
      cases h : dq.nest with
      | none => simp [Decl.key, h] at hkey
      | some M => exact ⟨M, rfl, by simpa [Decl.key, h] using hkey⟩
    have hdq := List.mem_of_getElem? hq
    obtain ⟨BI, dI, hw⟩ := BW.nested dq hdq M hM
    have hBI : sig[M.data]? = some BI := by
      have := hw.target; rwa [List.getElem?_take_of_lt hw.data_lt] at this
    have hX' : ArgsOk H (semSig H (sig.take M.data)) [] (M.args.map (interp H (semSig H sig) · (envOf a.reverse)))
        (dI.params.take dI.uniform) := by
      rw [hw.no_indices, List.take_length]; exact nest_fit hG hk hdq hw (haB dq hdq)
    exact ⟨M, BI, dI, hM, rfl, hw, hBI,
      ih M.data hw.data_lt BI hBI dI (List.mem_of_getElem? hw.member) _ hX'⟩
  -- A nested member has no indices.
  have hnoind : ∀ (q : Nat) (dq : Decl) (key : Nat × Nat × List Tm), B[q]? = some dq → dq.key = some key → ∀ ys,
      ArgsOk H (semSig H (sig.take k)) a ys dq.indices → ys = [] := by
    intro q dq key hq hkey ys hys
    obtain ⟨M, BI, dI, hM, -, hw, -⟩ := hnest q dq key hq hkey
    have : dq.indices = [] := by simp [Decl.indices, hw.own_indices]
    rw [this] at hys
    exact List.eq_nil_of_length_eq_zero hys.length
  -- From the block's family to the types.
  have hA : ∀ (xs : List ZFSet.{u}) (v : ZFSet.{u}), Member (semCtors H (semSig H (sig.take k)) B) a xs v → ∀ (q : Nat) (dq : Decl) (key : Nat × Nat × List Tm), B[q]? = some dq →
      dq.key = some key → xs = [nat q] → v ∈ₛ El (mset H (semSig H sig) k q a (some key) []) := by
    intro xs v hv
    refine Member.induction (Q := fun xs v => ∀ (q : Nat) (dq : Decl) (key : Nat × Nat × List Tm), B[q]? = some dq → dq.key = some key →
      xs = [nat q] → v ∈ₛ El (mset H (semSig H sig) k q a (some key) [])) ?_ hv
    intro c' C' fs hc' hf q dq key hq hkey hxs
    obtain ⟨j, c, C, dj, hj, hc, rfl, rfl⟩ := semCtors_get hc'
    simp only [resultOf, sCtor, List.cons.injEq] at hxs
    obtain ⟨hjq, -⟩ := hxs
    obtain rfl := nat_inj hjq
    rw [hq] at hj; cases hj
    obtain ⟨M, BI, dI, hM, rfl, hw, hBI, hNI⟩ := hnest j dq key hq hkey
    have hdq := List.mem_of_getElem? hq
    have hC := List.mem_of_getElem? hc
    -- The fields fit the member's telescope.
    have tB := teleFit_of_fields H (semSig H sig) hbelow BW hdq hC (haB dq hdq) (fs := fs)
      (R := fun ys x => Member (semCtors H (semSig H (sig.take k)) B) a ys x ∧
        ∀ (q : Nat) (dq : Decl) (key : Nat × Nat × List Tm), B[q]? = some dq → dq.key = some key →
          ys = [nat q] → x ∈ₛ El (mset H (semSig H sig) k q a (some key) [])) (by simpa [sCtor] using hf)
      (fun p dp ys y hp hys hy => by
        cases hk' : dp.key with
        | none =>
          have := member_El H (semSig H sig) hglob BW hp (haB dp (List.mem_of_getElem? hp)) hys hy.1
          simpa [mset] using this
        | some key' =>
          obtain rfl := hnoind p dp key' hp hk' ys hys
          exact hy.2 p dp key' hp hk' rfl)
    -- So they fit its type's constructor's.
    obtain ⟨CI, hCI⟩ : ∃ CI, dI.ctors[c]? = some CI := by
      have hcl : c < dq.ctors.length := (List.getElem?_eq_some_iff.1 hc).1
      exact ⟨dI.ctors[c]'(by rw [← hw.ctors_length]; exact hcl), List.getElem?_eq_getElem _⟩
    obtain ⟨hres, hlen, hty⟩ := hw.ctors c CI C hCI hc
    have tI := (teleFit_nest H (semSig H sig) (k := k) (kI := M.data) (d := dq) (dI := dI) (ts := M.args)
      (a := a) CI.fields C.fields 0 [] fs rfl hlen.symm
      (fun j' F F' hF hF' => by simpa using hty j' F F' hF hF')).1 (by simpa [Ctor.tele] using tB)
    obtain ⟨BWI, hglobI, hbelowI⟩ := declAt H hG hBI
    have hdI := List.mem_of_getElem? hw.member
    have hCI' := List.mem_of_getElem? hCI
    have hX : ArgsOk H (semSig H (sig.take M.data)) [] (M.args.map (interp H (semSig H sig) · (envOf a.reverse)))
        (dI.params.take dI.uniform) := by
      rw [hw.no_indices, List.take_length]; exact nest_fit hG hk hdq hw (haB dq hdq)
    have fI := fieldsOk_of_fit hbelowI BWI hdI hCI' hX (by simpa [Ctor.tele] using tI)
      (R := Member (semCtors H (semSig H (sig.take M.data)) BI) _)
      (fun p dp ys y hp hys hy => (member_iff_mset hglobI BWI hNI hp
        ((args_iff_of_block BWI hdI (List.mem_of_getElem? hp)).2 hX) hys).1 hy)
    have hm := Member.intro (semCtors_at (H := H) (S := semSig H (sig.take M.data)) hw.member hCI) fI
    simp only [resultOf, sCtor, hw.results CI hCI', List.map_nil] at hm
    rw [nest_member_iff hG hk hdq hw (haB dq hdq)]
    simpa [sCtor] using hm
  -- From the types to the block's family, by induction on the value.
  have hB : ∀ (v : ZFSet.{u}) (q : Nat) (dq : Decl) (key : Nat × Nat × List Tm), B[q]? = some dq → dq.key = some key →
      v ∈ₛ El (mset H (semSig H sig) k q a (some key) []) →
      Member (semCtors H (semSig H (sig.take k)) B) a [nat q] v := by
    intro v
    induction v using below_wf.induction with
    | _ v ihv =>
    intro q dq key hq hkey hv
    obtain ⟨M, BI, dI, hM, rfl, hw, hBI, hNI⟩ := hnest q dq _ hq hkey
    have hdq := List.mem_of_getElem? hq
    rw [nest_member_iff hG hk hdq hw (haB dq hdq)] at hv
    obtain ⟨c', CI', fs, hc', hf, hxs, rfl⟩ := Member.cases hv
    obtain ⟨j, c, CI, dj, hj, hc, rfl, rfl⟩ := semCtors_get hc'
    simp only [resultOf, sCtor, List.cons.injEq] at hxs
    obtain ⟨hjq, -⟩ := hxs
    obtain rfl := nat_inj hjq
    rw [hw.member] at hj; cases hj
    obtain ⟨BWI, hglobI, hbelowI⟩ := declAt H hG hBI
    have hdI := List.mem_of_getElem? hw.member
    have hCI := List.mem_of_getElem? hc
    have hX : ArgsOk H (semSig H (sig.take M.data)) [] (M.args.map (interp H (semSig H sig) · (envOf a.reverse)))
        (dI.params.take dI.uniform) := by
      rw [hw.no_indices, List.take_length]; exact nest_fit hG hk hdq hw (haB dq hdq)
    -- The fields fit the type's constructor's telescope.
    have tI := teleFit_of_fields H (semSig H sig) hbelowI BWI hdI hCI hX (by simpa [sCtor] using hf)
      (fun p dp ys y hp hys hy => (member_iff_mset hglobI BWI hNI hp
        ((args_iff_of_block BWI hdI (List.mem_of_getElem? hp)).2 hX) hys).2 hy)
    -- So they fit the member's constructor's.
    obtain ⟨C, hC⟩ : ∃ C, dq.ctors[c]? = some C := by
      have hcl : c < dI.ctors.length := (List.getElem?_eq_some_iff.1 hc).1
      exact ⟨dq.ctors[c]'(by rw [hw.ctors_length]; exact hcl), List.getElem?_eq_getElem _⟩
    obtain ⟨hres, hlen, hty⟩ := hw.ctors c CI C hc hC
    have tB := (teleFit_nest H (semSig H sig) (k := k) (kI := M.data) (d := dq) (dI := dI) (ts := M.args)
      (a := a) CI.fields C.fields 0 [] fs rfl hlen.symm
      (fun j' F F' hF hF' => by simpa using hty j' F F' hF hF')).2 (by simpa [Ctor.tele] using tI)
    have hC' := List.mem_of_getElem? hC
    have fB := fieldsOk_of_fit hbelow BW hdq hC' (haB dq hdq) (by simpa [Ctor.tele] using tB)
      (R := fun ys y => Below y (val c fs) → Member (semCtors H (semSig H (sig.take k)) B) a ys y)
      (fun p dp ys y hp hys hy hbl => by
        cases hk' : dp.key with
        | none =>
          rw [hk'] at hy
          exact (member_of_El hglob BW hp (haB dp (List.mem_of_getElem? hp)) hys).1 (by simpa [mset] using hy)
        | some key' =>
          rw [hk'] at hy
          obtain rfl := hnoind p dp key' hp hk' ys hys
          exact ihv y hbl p dp key' hp hk' hy)
    have fB' := (fB.below (w := val c fs) fun x hx => below_val hx).mono fun _ _ h => h.1 h.2
    have hm := Member.intro (semCtors_at (H := H) (S := semSig H (sig.take k)) hq hC) fB'
    simpa [resultOf, sCtor, hres] using hm
  intro p dn key hp hkey ys hys x
  obtain rfl := hnoind p dn key hp hkey ys hys
  exact ⟨fun h => hB x p dn key hp hkey h, fun h => hA _ x h p dn key hp hkey rfl⟩

variable {H} in
/-- A constructor of a member, at the parameters and fields: for a nested
member, its type's constructor at the arguments, the same value. -/
theorem ctorApp_val {sig : Sig} (hG : Good H sig) {k : Nat} {B : Block} (hk : sig[k]? = some B)
    {d0 : Decl} (hd0 : d0 ∈ B) {a : List ZFSet.{u}}
    (ha : ArgsOk H (semSig H (sig.take k)) [] a (d0.params.take d0.uniform)) :
    ∀ (j : Nat) (dj : Decl) (c : Nat) (C : Ctor) (rs M fs : List ZFSet.{u}), B[j]? = some dj →
      dj.ctors[c]? = some C → fs.length = C.fields.length → rs.length = Decl.Ctor.recCount C →
      (∀ v ∈ fs, v ∈ₛ top H) →
      interp H (semSig H sig) (dj.ctorApp k j c (Decl.Ctor.recCount C + C.fields.length + M.length)
        (paramVars C.fields.length (Decl.Ctor.recCount C))) (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse)) =
          val c fs := by
  intro j dj c C rs M fs hj hc hfl hrl htopf
  obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
  have hdj := List.mem_of_getElem? hj
  have haj : ArgsOk H (semSig H (sig.take k)) [] a (dj.params.take dj.uniform) :=
    (args_iff_of_block BW hd0 hdj).2 ha
  have hal : a.length = dj.uniform := by
    rw [haj.length, List.length_take]; exact Nat.min_eq_left (BW.decls dj hdj).uniform_le
  have hfv : (paramVars C.fields.length (Decl.Ctor.recCount C)).map
      (interp H (semSig H sig) · (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse))) = fs := by
    have := paramVars_interp' (H := H) (S := semSig H sig) (L := rs.reverse) (a := fs) (R := M ++ a.reverse)
      (j := Decl.Ctor.recCount C) (by simp [hrl]) hfl
    simpa [List.append_assoc] using this
  unfold Decl.ctorApp
  cases hn : dj.nest with
  | none =>
    simp only
    rw [interp_apps, List.map_append, hfv]
    show apps (semSig H sig (.ctor k j c)) _ = _
    rw [show (paramVars dj.uniform (Decl.Ctor.recCount C + C.fields.length + M.length)).map
        (interp H (semSig H sig) · (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse))) = a by
      have := paramVars_interp' (H := H) (S := semSig H sig) (L := rs.reverse ++ fs.reverse ++ M) (a := a)
        (R := []) (j := Decl.Ctor.recCount C + C.fields.length + M.length) (by simp; omega) hal
      simpa using this]
    refine apps_ctor hglob hj hc (fun v hv => ?_) hal hfl
    rcases List.mem_append.1 hv with hv | hv
    · exact haj.top v hv
    · exact htopf v hv
  | some N =>
    simp only
    obtain ⟨BI, dI, hw⟩ := BW.nested dj hdj N hn
    have hBI : sig[N.data]? = some BI := by
      have := hw.target; rwa [List.getElem?_take_of_lt hw.data_lt] at this
    obtain ⟨-, hglobI, -⟩ := declAt H hG hBI
    have hX := nest_fit hG hk hdj hw haj
    obtain ⟨CI, hCI⟩ : ∃ CI, dI.ctors[c]? = some CI := by
      have hcl : c < dj.ctors.length := (List.getElem?_eq_some_iff.1 hc).1
      exact ⟨dI.ctors[c]'(by rw [← hw.ctors_length]; exact hcl), List.getElem?_eq_getElem _⟩
    obtain ⟨-, hlen, -⟩ := hw.ctors c CI C hCI hc
    rw [interp_apps, List.map_append, hfv]
    show apps (semSig H sig (.ctor N.data N.member c)) _ = _
    rw [show (N.args.map (Tm.lift 0 (Decl.Ctor.recCount C + C.fields.length + M.length))).map
        (interp H (semSig H sig) · (envOf (rs.reverse ++ fs.reverse ++ M ++ a.reverse))) =
        N.args.map (interp H (semSig H sig) · (envOf a.reverse)) by
      rw [List.map_map]
      refine List.map_congr_left fun D _ => ?_
      simp only [Function.comp]
      exact interp_lift0 (H := H) (S := semSig H sig) (M := rs.reverse ++ fs.reverse ++ M) (by simp; omega)]
    refine apps_ctor hglobI hw.member hCI (fun v hv => ?_) (by rw [hX.length, hw.no_indices]) (by rw [hfl, hlen])
    rcases List.mem_append.1 hv with hv | hv
    · exact hX.top v hv
    · exact htopf v hv

/-- A proof field's value is `∅`. -/
theorem ArgsOk.zero {k : Nat} {d : Decl} : {pre vs : List ZFSet.{u}} → {Fs : List Field} → {j : Nat} →
    ArgsOk H S pre vs (fieldsTele k d j Fs) → ∀ i (hi : i < Fs.length) (hv : i < vs.length),
    Fs[i].level d.level = 0 → vs[i] = empty
  | _, _ :: _, _ :: _, _, ⟨hA, hv, _⟩, 0, _, _, hl => by
    simp only [List.getElem_cons_zero] at hl ⊢
    rw [hl] at hA
    exact eq_empty H hA hv
  | _, _ :: _, _ :: _, _, ⟨_, _, h⟩, i + 1, hi, hv, hl => by
    simp only [List.getElem_cons_succ] at hl ⊢
    exact h.zero i (by simpa using hi) (by simpa using hv) hl
  | _, [], _, _, _, _, _, hv, _ => absurd hv (Nat.not_lt_zero _)
  | _, _ :: _, [], _, h, _, _, _, _ => h.elim

/-! ## Soundness -/

theorem sound {sig : Sig} (hS : S = semSig H sig) (hG : Good H sig) {j : Jdg} (d : Deriv N sig j) :
    Valid H S j := by
  induction d with
  | wfNil => trivial
  | wfCons _ _ => trivial
  | @var Γ i A _ hget _ =>
    intro ρ hρ
    show ρ i ∈ₛ El (interp H S (A.rename (· + (i + 1))) ρ)
    rw [interp_rename]; exact envOk_get H S hρ hget
  | @univ Γ l _ hl _ =>
    intro ρ _
    rw [El_sort]; exact H.univCode_mem hl
  | @piForm Γ A B l l' _ _ ihA ihB =>
    intro ρ hρ
    have hA : interp H S A ρ ∈ₛ H.U l := by have := ihA ρ hρ; rwa [El_sort] at this
    have hB : ∀ x, x ∈ₛ El (interp H S A ρ) → interp H S B (cons x ρ) ∈ₛ H.U l' := fun x hx => by
      have := ihB (cons x ρ) ⟨hρ, hx⟩; rwa [El_sort] at this
    rw [El_sort]
    by_cases hl' : l' = 0
    · subst hl'
      rw [interp_pi_zero]; exact propCode_mem_U0 H _
    · rw [interp_pi H S hl']
      have := H.piCode_mem hl' hA hB
      simp only [Tm.imax, hl', ↓reduceIte]; exact this
  | @lam Γ A B t l l' hl' _ _ _ _ _ iht =>
    intro ρ hρ
    rw [El_pi H S hl']
    exact lam_mem_piSet fun x hx => iht (cons x ρ) ⟨hρ, hx⟩
  | @lamProof Γ A B t l _ _ _ _ ihB iht =>
    intro ρ hρ
    rw [interp_pi_zero]
    show holds (propCode _)
    rw [holds_propCode]
    intro x hx
    have hB := ihB (cons x ρ) ⟨hρ, hx⟩
    rw [El_sort] at hB
    exact holds_of H hB (iht (cons x ρ) ⟨hρ, hx⟩)
  | @app Γ f a A B l l' _ _ ihf iha =>
    intro ρ hρ
    show ZFSet.app (interp H S f ρ) (interp H S a ρ) ∈ₛ El (interp H S (B.inst a) ρ)
    rw [interp_inst]
    have hf := ihf ρ hρ
    have ha := iha ρ hρ
    by_cases hl' : l' = 0
    · subst hl'
      rw [interp_pi_zero, El_propCode] at hf
      obtain ⟨hall, hfe⟩ := mem_ofProp.1 hf
      rw [hfe, app_empty]
      exact hall _ ha
    · rw [El_pi H S hl'] at hf
      exact app_mem_piSet hf ha
  | @sigmaForm Γ A B l l' _ _ ihA ihB =>
    intro ρ hρ
    rw [El_sort]
    by_cases h : l = 0 ∧ l' = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [interp_and]; exact propCode_mem_U0 H _
    · have hA : interp H S A ρ ∈ₛ H.U l := by have := ihA ρ hρ; rwa [El_sort] at this
      have hB : ∀ x, x ∈ₛ El (interp H S A ρ) → interp H S B (cons x ρ) ∈ₛ H.U l' := fun x hx => by
        have := ihB (cons x ρ) ⟨hρ, hx⟩; rwa [El_sort] at this
      rw [interp_sigma H S h]; exact H.sigmaCode_mem h hA hB
  | @pair Γ A B a b l l' h _ _ _ _ _ _ iha ihb =>
    intro ρ hρ
    have hb := ihb ρ hρ
    rw [interp_inst] at hb
    rw [El_sigma H S h]
    exact mem_sigmaSet.2 ⟨_, iha ρ hρ, _, hb, rfl⟩
  | @andIntro Γ A B a b _ _ _ _ ihA ihB iha ihb =>
    intro ρ hρ
    show holds (interp H S (.sigma 0 0 A B) ρ)
    rw [interp_and, holds_propCode]
    have hA := ihA ρ hρ
    rw [El_sort] at hA
    have ha := iha ρ hρ
    have hAh : holds (interp H S A ρ) := holds_of H hA ha
    refine ⟨hAh, ?_⟩
    have hb := ihb ρ hρ
    rw [interp_inst, eq_empty H hA ha] at hb
    have hB := ihB (cons empty ρ) ⟨hρ, hAh⟩
    rw [El_sort] at hB
    exact holds_of H hB hb
  | @fst Γ p A B l l' _ ihp =>
    intro ρ hρ
    have hp := ihp ρ hρ
    show ZFSet.fst (interp H S p ρ) ∈ₛ _
    by_cases h : l = 0 ∧ l' = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [interp_and, El_propCode] at hp
      obtain ⟨⟨hA, _⟩, he⟩ := mem_ofProp.1 hp
      rw [he, fst_empty]; exact hA
    · rw [El_sigma H S h] at hp
      obtain ⟨x, hx, y, _, e⟩ := mem_sigmaSet.1 hp
      rw [e, fst_pair]; exact hx
  | @snd Γ p A B l l' _ ihp =>
    intro ρ hρ
    have hp := ihp ρ hρ
    show ZFSet.snd (interp H S p ρ) ∈ₛ El (interp H S (B.inst (.fst p)) ρ)
    rw [interp_inst]
    show _ ∈ₛ El (interp H S B (cons (ZFSet.fst (interp H S p ρ)) ρ))
    by_cases h : l = 0 ∧ l' = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [interp_and, El_propCode] at hp
      obtain ⟨⟨_, hB⟩, he⟩ := mem_ofProp.1 hp
      rw [he, fst_empty, snd_empty]; exact hB
    · rw [El_sigma H S h] at hp
      obtain ⟨x, _, y, hy, e⟩ := mem_sigmaSet.1 hp
      rw [e, fst_pair, snd_pair]; exact hy
  | @letIn Γ A v t C l _ _ _ _ _ iht =>
    intro ρ hρ
    show interp H S t (cons (interp H S v ρ) ρ) ∈ₛ _
    rw [← interp_inst]; exact iht ρ hρ
  | @top Γ _ _ =>
    intro ρ _
    rw [El_sort]; exact propCode_mem_U0 H _
  | @tt Γ _ _ =>
    intro ρ _
    show holds (propCode True)
    rw [holds_propCode]; trivial
  | @bot Γ _ _ =>
    intro ρ _
    rw [El_sort]; exact propCode_mem_U0 H _
  | @absurd Γ A p l _ _ _ ihp =>
    intro ρ hρ
    have hp : _ ∈ₛ El (propCode False) := ihp ρ hρ
    rw [El_propCode] at hp
    exact (mem_ofProp.1 hp).1.elim
  | @eqForm Γ A a b l _ _ _ _ _ _ _ =>
    intro ρ _
    rw [El_sort]; exact propCode_mem_U0 H _
  | @refl Γ A a l _ _ _ _ _ =>
    intro ρ _
    show holds (propCode _)
    rw [holds_propCode]
  | @transport Γ A t P p u e l _ _ _ _ _ _ _ _ iht ihP ihp _ ihe =>
    intro ρ hρ
    have he : _ ∈ₛ El (propCode (interp H S t ρ = interp H S u ρ)) := ihe ρ hρ
    rw [El_propCode] at he
    have htu := (mem_ofProp.1 he).1
    have hP := ihP ρ hρ
    rw [El_pi H S (by decide : (1 : Nat) ≠ 0)] at hP
    have hPt := app_mem_piSet hP (iht ρ hρ)
    rw [El_sort] at hPt
    have hp : _ ∈ₛ El (ZFSet.app (interp H S P ρ) (interp H S t ρ)) := ihp ρ hρ
    show holds (ZFSet.app (interp H S P ρ) (interp H S u ρ))
    rw [← htu]
    exact holds_of H hPt hp
  | @cast Γ A B e t l _ _ _ _ _ _ ihe iht =>
    intro ρ hρ
    have he : _ ∈ₛ El (propCode (interp H S A ρ = interp H S B ρ)) := ihe ρ hρ
    rw [El_propCode] at he
    show interp H S t ρ ∈ₛ _
    rw [← (mem_ofProp.1 he).1]; exact iht ρ hρ
  | @proof Γ P t _ _ ihP iht =>
    intro ρ hρ
    have hP := ihP ρ hρ
    rw [El_sort] at hP
    exact holds_of H hP (iht ρ hρ)
  | @conv Γ t A B l _ _ iht ihc =>
    intro ρ hρ
    rw [← ihc ρ hρ]; exact iht ρ hρ
  | convRefl _ _ => intro ρ _; rfl
  | convSymm _ ih => intro ρ hρ; exact (ih ρ hρ).symm
  | convTrans _ _ ih ih' => intro ρ hρ; exact (ih ρ hρ).trans (ih' ρ hρ)
  | convType _ _ ih _ => exact ih
  | @piCong Γ A A' B B' l l' _ _ _ ihAA _ ihBB =>
    intro ρ hρ
    have hAA := ihAA ρ hρ
    have hB : ∀ x, x ∈ₛ El (interp H S A ρ) → interp H S B (cons x ρ) = interp H S B' (cons x ρ) :=
      fun x hx => ihBB (cons x ρ) ⟨hρ, hx⟩
    by_cases hl' : l' = 0
    · subst hl'
      rw [interp_pi_zero, interp_pi_zero, ← hAA]
      apply propCode_congr
      exact ⟨fun h x hx => by rw [← hB x hx]; exact h x hx,
             fun h x hx => by rw [hB x hx]; exact h x hx⟩
    · rw [interp_pi H S hl', interp_pi H S hl', ← hAA, lam_congr hB]
  | @lamCong Γ A A' B t t' l l' _ _ _ _ ihAA _ ihtt =>
    intro ρ hρ
    show lam (El (interp H S A ρ)) _ = lam (El (interp H S A' ρ)) _
    rw [← ihAA ρ hρ]
    exact lam_congr fun x hx => ihtt (cons x ρ) ⟨hρ, hx⟩
  | appCong _ _ ihff ihaa =>
    intro ρ hρ
    show ZFSet.app _ _ = ZFSet.app _ _
    rw [ihff ρ hρ, ihaa ρ hρ]
  | @sigmaCong Γ A A' B B' l l' _ _ _ ihAA _ ihBB =>
    intro ρ hρ
    by_cases h : l = 0 ∧ l' = 0
    · obtain ⟨rfl, rfl⟩ := h
      rw [interp_and, interp_and, ← ihAA ρ hρ]
      apply propCode_congr
      constructor
      · rintro ⟨hA, hB⟩; exact ⟨hA, ihBB (cons empty ρ) ⟨hρ, hA⟩ ▸ hB⟩
      · rintro ⟨hA, hB⟩; exact ⟨hA, (ihBB (cons empty ρ) ⟨hρ, hA⟩).symm ▸ hB⟩
    · have hB : ∀ x, x ∈ₛ El (interp H S A ρ) →
          interp H S B (cons x ρ) = interp H S B' (cons x ρ) :=
        fun x hx => ihBB (cons x ρ) ⟨hρ, hx⟩
      rw [interp_sigma H S h, interp_sigma H S h, ← ihAA ρ hρ, lam_congr hB]
  | pairCong _ _ iha ihb =>
    intro ρ hρ
    show ZFSet.pair _ _ = ZFSet.pair _ _
    rw [iha ρ hρ, ihb ρ hρ]
  | fstCong _ ih =>
    intro ρ hρ
    show ZFSet.fst _ = ZFSet.fst _
    rw [ih ρ hρ]
  | sndCong _ ih =>
    intro ρ hρ
    show ZFSet.snd _ = ZFSet.snd _
    rw [ih ρ hρ]
  | @letCong Γ A A' v v' t t' B l _ _ _ _ _ ihv ihvv ihtt =>
    intro ρ hρ
    show interp H S t (cons (interp H S v ρ) ρ) = interp H S t' (cons (interp H S v' ρ) ρ)
    rw [← ihvv ρ hρ]
    exact ihtt _ ⟨hρ, ihv ρ hρ⟩
  | absurdCong _ _ _ _ => intro ρ _; rfl
  | eqCong _ _ _ _ iha ihb =>
    intro ρ hρ
    show propCode _ = propCode _
    rw [iha ρ hρ, ihb ρ hρ]
  | castCong _ _ _ _ _ _ _ iht => exact iht
  | @beta Γ A B t a l l' _ _ _ _ _ _ iha =>
    intro ρ hρ
    show ZFSet.app (lam (El (interp H S A ρ)) _) (interp H S a ρ) = _
    rw [interp_inst, app_lam (iha ρ hρ)]
  | @etaPi Γ f A B l l' hl' _ ihf =>
    intro ρ hρ
    have hf := ihf ρ hρ
    rw [El_pi H S hl'] at hf
    show interp H S f ρ = lam (El (interp H S A ρ)) fun x => ZFSet.app (interp H S f.shift (cons x ρ)) x
    simp only [interp_shift]
    exact (lam_app hf).symm
  | fstPair _ _ => intro ρ _; exact fst_pair _ _
  | sndPair _ _ => intro ρ _; exact snd_pair _ _
  | @etaSigma Γ p q A B l l' h _ _ _ _ ihp ihq ihf ihs =>
    intro ρ hρ
    have hp := ihp ρ hρ
    have hq := ihq ρ hρ
    rw [El_sigma H S h] at hp hq
    obtain ⟨x, _, y, _, ep⟩ := mem_sigmaSet.1 hp
    obtain ⟨x', _, y', _, eq⟩ := mem_sigmaSet.1 hq
    have hf : ZFSet.fst (interp H S p ρ) = ZFSet.fst (interp H S q ρ) := ihf ρ hρ
    have hs : ZFSet.snd (interp H S p ρ) = ZFSet.snd (interp H S q ρ) := ihs ρ hρ
    rw [ep, eq, fst_pair, fst_pair] at hf
    rw [ep, eq, snd_pair, snd_pair] at hs
    rw [ep, eq, hf, hs]
  | @zeta Γ A v t C _ _ =>
    intro ρ _
    show interp H S t (cons (interp H S v ρ) ρ) = _
    rw [interp_inst]
  | @proofIrrelevance Γ P p q _ _ _ ihP ihp ihq =>
    intro ρ hρ
    have hP := ihP ρ hρ
    rw [El_sort] at hP
    rw [eq_empty H hP (ihp ρ hρ), eq_empty H hP (ihq ρ hρ)]
  | @eqFun Γ A B f g l l' hl' _ _ _ _ _ _ ihf ihg =>
    intro ρ hρ
    have hf := ihf ρ hρ
    have hg := ihg ρ hρ
    rw [El_pi H S hl'] at hf hg
    show propCode (interp H S f ρ = interp H S g ρ) = _
    rw [interp_pi_zero]
    apply propCode_congr
    constructor
    · intro e x _
      show holds (propCode (ZFSet.app (interp H S f.shift (cons x ρ)) x =
        ZFSet.app (interp H S g.shift (cons x ρ)) x))
      rw [holds_propCode, interp_shift, interp_shift, e]
    · intro h
      apply ZFSet.funext hf hg
      intro x hx
      have := h x hx
      change holds (propCode (ZFSet.app (interp H S f.shift (cons x ρ)) x =
        ZFSet.app (interp H S g.shift (cons x ρ)) x)) at this
      rwa [holds_propCode, interp_shift, interp_shift] at this
  | @eqPair Γ A B p q l l' h _ _ _ _ _ _ ihp ihq =>
    intro ρ hρ
    have hp := ihp ρ hρ
    have hq := ihq ρ hρ
    rw [El_sigma H S h] at hp hq
    obtain ⟨x, _, y, _, ep⟩ := mem_sigmaSet.1 hp
    obtain ⟨x', _, y', _, eq⟩ := mem_sigmaSet.1 hq
    show propCode (interp H S p ρ = interp H S q ρ) = _
    simp only [Tm.and, interp_and, interp_shift]
    show _ = propCode (holds (propCode (ZFSet.fst (interp H S p ρ) = ZFSet.fst (interp H S q ρ))) ∧
      holds (propCode (ZFSet.snd (interp H S p ρ) = ZFSet.snd (interp H S q ρ))))
    rw [holds_propCode, holds_propCode, ep, eq, fst_pair, fst_pair, snd_pair, snd_pair]
    exact propCode_congr ⟨fun e => pair_inj e, fun ⟨e₁, e₂⟩ => by rw [e₁, e₂]⟩
  | @eqBox Γ P a b _ _ _ ihP iha ihb =>
    intro ρ hρ
    have hP := ihP ρ hρ
    rw [El_sort] at hP
    show propCode _ = propCode True
    rw [eq_empty H hP (iha ρ hρ), eq_empty H hP (ihb ρ hρ)]
    exact propCode_congr ⟨fun _ => trivial, fun _ => rfl⟩
  | @eqOmega Γ P Q _ _ ihP ihQ =>
    intro ρ hρ
    have hP := ihP ρ hρ
    have hQ := ihQ ρ hρ
    rw [El_sort] at hP hQ
    show propCode (interp H S P ρ = interp H S Q ρ) = _
    simp only [Tm.and, Tm.imp, interp_and, interp_shift, interp_pi_zero, holds_propCode]
    apply propCode_congr
    rw [prop_eq_iff H hP hQ]
    exact ⟨fun h => ⟨fun _ hx => h.1 (holds_of H hP hx), fun _ hx => h.2 (holds_of H hQ hx)⟩,
           fun ⟨h₁, h₂⟩ => ⟨fun h => h₁ _ h, fun h => h₂ _ h⟩⟩
  | eqUniv _ _ =>
    intro ρ _
    show propCode _ = propCode True
    exact propCode_congr ⟨fun _ => trivial, fun _ => rfl⟩
  | @eqPi Γ A A' B B' l l' k _ hl' _ _ _ _ _ _ _ _ =>
    intro ρ hρ
    show propCode (interp H S (.pi l l' A B) ρ = interp H S (.pi l l' A' B') ρ) = _
    have inner : ∀ x, holds (interp H S (.eq (l' + 1) (.sort l')
        (B.subst (Tm.under (.cast A'.shift A.shift .irr (.var 0)))) B') (cons x ρ)) ↔
        interp H S B (cons x ρ) = interp H S B' (cons x ρ) := by
      intro x
      show holds (propCode _) ↔ _
      rw [holds_propCode, interp_under]
      rfl
    simp only [Tm.and, interp_and, interp_shift, interp_pi_zero, holds_propCode, inner]
    rw [interp_pi H S hl', interp_pi H S hl']
    apply propCode_congr
    show _ ↔ holds (propCode _) ∧ _
    rw [holds_propCode]
    constructor
    · intro e
      obtain ⟨_, _, hA, hB⟩ := piCode_inj e
      refine ⟨hA.symm, fun x hx => ?_⟩
      have := congrArg (fun g => ZFSet.app g x) hB
      rw [app_lam (hA ▸ hx), app_lam hx] at this
      exact this
    · rintro ⟨hA, hB⟩
      rw [hA] at hB ⊢
      rw [lam_congr hB]
  | @eqSigma Γ A A' B B' l l' k _ h _ _ _ _ _ _ _ _ =>
    intro ρ hρ
    show propCode (interp H S (.sigma l l' A B) ρ = interp H S (.sigma l l' A' B') ρ) = _
    have inner : ∀ x, holds (interp H S (.eq (l' + 1) (.sort l') B
        (B'.subst (Tm.under (.cast A.shift A'.shift .irr (.var 0))))) (cons x ρ)) ↔
        interp H S B (cons x ρ) = interp H S B' (cons x ρ) := by
      intro x
      show holds (propCode _) ↔ _
      rw [holds_propCode, interp_under]
      rfl
    simp only [Tm.and, interp_and, interp_shift, interp_pi_zero, holds_propCode, inner]
    rw [interp_sigma H S h, interp_sigma H S h]
    apply propCode_congr
    show _ ↔ holds (propCode _) ∧ _
    rw [holds_propCode]
    constructor
    · intro e
      obtain ⟨_, _, hA, hB⟩ := sigmaCode_inj e
      refine ⟨hA, fun x hx => ?_⟩
      have := congrArg (fun g => ZFSet.app g x) hB
      rw [app_lam hx, app_lam (hA ▸ hx)] at this
      exact this
    · rintro ⟨hA, hB⟩
      rw [hA] at hB ⊢
      rw [lam_congr hB]
  | @eqUnivNeq Γ X Y k hx hy _ _ _ hX hY hne _ _ =>
    intro ρ _
    show propCode _ = propCode False
    refine propCode_congr ⟨fun e => hne (enc_inj ?_), False.elim⟩
    rw [← hd_interp H S hX ρ, ← hd_interp H S hY ρ, e]
  | @castPi Γ A A' B B' e f l l' m m' k hl' hm' _ _ _ _ _ _ _ _ _ _ ihe ihf =>
    intro ρ hρ
    have he : _ ∈ₛ El (propCode (interp H S (.pi l l' A B) ρ = interp H S (.pi m m' A' B') ρ)) :=
      ihe ρ hρ
    rw [El_propCode] at he
    have e := (mem_ofProp.1 he).1
    rw [interp_pi H S hl', interp_pi H S hm'] at e
    have hA := (piCode_inj e).2.2.1
    have hf := ihf ρ hρ
    rw [El_pi H S hl'] at hf
    show interp H S f ρ = lam (El (interp H S A' ρ)) fun x => ZFSet.app (interp H S f.shift (cons x ρ)) x
    simp only [interp_shift]
    rw [← hA]; exact (lam_app hf).symm
  | @castSigma Γ A A' B B' e p l l' m m' k h _ _ _ _ _ _ _ _ _ _ _ _ ihp =>
    intro ρ hρ
    have hp := ihp ρ hρ
    rw [El_sigma H S h] at hp
    obtain ⟨x, _, y, _, ep⟩ := mem_sigmaSet.1 hp
    show interp H S p ρ = ZFSet.pair (ZFSet.fst (interp H S p ρ)) (ZFSet.snd (interp H S p ρ))
    rw [ep, fst_pair, snd_pair]
  | castUniv _ _ _ _ _ _ => intro ρ _; rfl
  | castRefl _ _ _ _ _ _ => intro ρ _; rfl
  | argsNil _ _ => intro ρ _; trivial
  | @quotForm Γ A R l hl _ _ _ _ _ ihA _ _ _ _ =>
    intro ρ hρ
    have hA := ihA ρ hρ
    rw [El_sort] at hA ⊢
    exact H.quotCode_mem hl hA _
  | @qin Γ A R a l _ _ _ iha =>
    intro ρ hρ
    show cls _ _ _ ∈ₛ El (quotCode _ _ _)
    rw [El_quotCode]
    exact mem_image.2 ⟨_, iha ρ hρ, rfl⟩
  | @qelim Γ A R P f q l m _ _ _ _ _ _ _ _ _ _ _ ihR ihrefl ihsym ihtrans _ ihf _ ihq =>
    intro ρ hρ
    have refl := refl_sem H S (ihrefl ρ hρ)
    have sym := sym_sem H S (ihsym ρ hρ)
    have trans := trans_sem H S (ihtrans ρ hρ)
    have hq : interp H S q ρ ∈ₛ El (quotCode l (interp H S A ρ) (interp H S R ρ)) := ihq ρ hρ
    rw [El_quotCode] at hq
    obtain ⟨x₀, hx₀, e⟩ := mem_image.1 hq
    have hrep : rep (interp H S q ρ) ∈ₛ interp H S q ρ :=
      rep_mem ⟨x₀, e ▸ mem_cls.2 ⟨hx₀, refl x₀ hx₀⟩⟩
    rw [e] at hrep
    obtain ⟨hy, hxy⟩ := mem_cls.1 hrep
    have hf := app_mem_pi H S (ihf ρ hρ) hy
    change _ ∈ₛ El (app (interp H S P.shift (cons _ ρ))
      (cls (interp H S A.shift (cons _ ρ)) (interp H S R.shift (cons _ ρ))
        (rep (cls (interp H S A ρ) (interp H S R ρ) x₀)))) at hf
    rw [interp_shift, interp_shift, interp_shift,
      ← (cls_eq_iff refl sym trans hx₀ hy).2 hxy] at hf
    show app (interp H S f ρ) (rep (interp H S q ρ)) ∈ₛ El (app (interp H S P ρ) (interp H S q ρ))
    rw [e]
    exact hf
  | @quotBeta Γ A R P f a l m _ _ _ _ _ _ _ _ ihrefl _ ihresp iha =>
    intro ρ hρ
    have ha := iha ρ hρ
    have hrep : rep (cls (interp H S A ρ) (interp H S R ρ) (interp H S a ρ)) ∈ₛ
        cls (interp H S A ρ) (interp H S R ρ) (interp H S a ρ) :=
      rep_mem ⟨_, mem_cls.2 ⟨ha, refl_sem H S (ihrefl ρ hρ) _ ha⟩⟩
    obtain ⟨hy, hay⟩ := mem_cls.1 hrep
    show app (interp H S f ρ) (rep _) = app (interp H S f ρ) (interp H S a ρ)
    exact (resp_sem H S (ihresp ρ hρ) _ ha _ hy hay).symm
  | @eqQuotClass Γ A R a b l _ _ _ _ _ _ _ _ ihR ihrefl ihsym ihtrans iha ihb =>
    intro ρ hρ
    have ha := iha ρ hρ
    have hb := ihb ρ hρ
    show propCode (cls _ _ (interp H S a ρ) = cls _ _ (interp H S b ρ)) =
      app (app (interp H S R ρ) (interp H S a ρ)) (interp H S b ρ)
    rw [prop_eq_iff H (propCode_mem_U0 H _) (rel_sem H S (ihR ρ hρ) _ ha _ hb), holds_propCode]
    exact cls_eq_iff (refl_sem H S (ihrefl ρ hρ)) (sym_sem H S (ihsym ρ hρ))
      (trans_sem H S (ihtrans ρ hρ)) ha hb
  | @eqQuot Γ A R A' R' l _ _ _ _ _ ihR _ ihR' =>
    intro ρ hρ
    have hr := rel_sem H S (ihR ρ hρ)
    have hr' := rel_sem H S (ihR' ρ hρ)
    have inner : ∀ x y, holds (interp H S (.eq 1 (.sort 0) (Quot.rel 2 R 1 0)
        (.app (.app (Quot.shiftN 2 R') (.cast (Quot.shiftN 2 A) (Quot.shiftN 2 A') .irr (.var 1)))
          (.cast (Quot.shiftN 2 A) (Quot.shiftN 2 A') .irr (.var 0)))) (cons y (cons x ρ))) ↔
        app (app (interp H S R ρ) x) y = app (app (interp H S R' ρ) x) y := by
      intro x y
      show holds (propCode (app (app (interp H S (Quot.shiftN 2 R) (cons y (cons x ρ))) x) y =
        app (app (interp H S (Quot.shiftN 2 R') (cons y (cons x ρ))) x) y)) ↔ _
      rw [holds_propCode, interp_shiftN, interp_shiftN, interp_shiftN, interp_shiftN]
      rfl
    show propCode (quotCode l _ _ = quotCode l _ _) = _
    simp only [Tm.and, interp_and, interp_shift, interp_pi_zero, holds_propCode, inner]
    apply propCode_congr
    show _ ↔ holds (propCode _) ∧ _
    rw [holds_propCode]
    constructor
    · intro e
      obtain ⟨-, hA, hrel⟩ := quotCode_inj e
      refine ⟨hA, fun x hx y hy => ?_⟩
      rw [prop_eq_iff H (hr x hx y hy) (hr' x (hA ▸ hx) y (hA ▸ hy))]
      have h1 : pair x y ∈ₛ relSet (interp H S A ρ) (interp H S R ρ) ↔
          pair x y ∈ₛ relSet (interp H S A' ρ) (interp H S R' ρ) := by rw [hrel]
      rw [mem_relSet, mem_relSet, ← hA] at h1
      exact ⟨fun h => (h1.1 ⟨hx, hy, h⟩).2.2, fun h => (h1.2 ⟨hx, hy, h⟩).2.2⟩
    · rintro ⟨hA, hrel⟩
      have hpt : ∀ x, x ∈ₛ El (interp H S A ρ) → ∀ y, y ∈ₛ El (interp H S A ρ) →
          app (app (interp H S R ρ) x) y = app (app (interp H S R' ρ) x) y :=
        fun x hx y hy => hrel x hx y hy
      rw [← hA]
      have hrs : relSet (interp H S A ρ) (interp H S R ρ) = relSet (interp H S A ρ) (interp H S R' ρ) :=
        ext fun z => by
          rw [relSet, relSet, mem_sep, mem_sep]
          constructor
          · rintro ⟨hz, h⟩
            obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.1 hz
            rw [fst_pair, snd_pair] at h ⊢
            exact ⟨hz, hpt x hx y hy ▸ h⟩
          · rintro ⟨hz, h⟩
            obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.1 hz
            rw [fst_pair, snd_pair] at h ⊢
            exact ⟨hz, (hpt x hx y hy).symm ▸ h⟩
      have hcl : ∀ x, x ∈ₛ El (interp H S A ρ) →
          cls (interp H S A ρ) (interp H S R ρ) x = cls (interp H S A ρ) (interp H S R' ρ) x :=
        fun x hx => ext fun z => by
          rw [mem_cls, mem_cls]
          exact ⟨fun ⟨hz, h⟩ => ⟨hz, hpt x hx z hz ▸ h⟩, fun ⟨hz, h⟩ => ⟨hz, (hpt x hx z hz).symm ▸ h⟩⟩
      unfold quotCode
      rw [hrs]
      congr 1
      apply ext
      intro z
      rw [mem_image, mem_image]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.trans (hcl x hx)⟩,
        fun ⟨x, hx, e⟩ => ⟨x, hx, e.trans (hcl x hx).symm⟩⟩
  | @castQuot Γ A R A' R' e a l _ _ ihe iha =>
    intro ρ hρ
    have ha := iha ρ hρ
    have he : interp H S e ρ ∈ₛ El (propCode (quotCode l (interp H S A ρ) (interp H S R ρ) =
      quotCode l (interp H S A' ρ) (interp H S R' ρ))) := ihe ρ hρ
    rw [El_propCode] at he
    obtain ⟨-, hA, hrel⟩ := quotCode_inj (mem_ofProp.1 he).1
    show cls _ _ (interp H S a ρ) = cls _ _ (interp H S a ρ)
    apply ext
    intro z
    rw [mem_cls, mem_cls]
    have h1 : pair (interp H S a ρ) z ∈ₛ relSet (interp H S A ρ) (interp H S R ρ) ↔
        pair (interp H S a ρ) z ∈ₛ relSet (interp H S A' ρ) (interp H S R' ρ) := by rw [hrel]
    rw [mem_relSet, mem_relSet] at h1
    constructor
    · rintro ⟨hz, h⟩; exact ⟨(h1.1 ⟨ha, hz, h⟩).2.1, (h1.1 ⟨ha, hz, h⟩).2.2⟩
    · rintro ⟨hz, h⟩
      have := h1.2 ⟨hA ▸ ha, hz, h⟩
      exact ⟨this.2.1, this.2.2⟩
  | quotCong _ _ ihA ihR =>
    intro ρ hρ
    show quotCode _ _ _ = quotCode _ _ _
    rw [ihA ρ hρ, ihR ρ hρ]
  | qinCong _ _ _ ihA ihR iha =>
    intro ρ hρ
    show cls _ _ _ = cls _ _ _
    rw [ihA ρ hρ, ihR ρ hρ, iha ρ hρ]
  | qelimCong _ _ ihf ihq =>
    intro ρ hρ
    show app _ (rep _) = app _ (rep _)
    rw [ihf ρ hρ, ihq ρ hρ]
  | @argsCons Γ pre t ts A Δ l _ _ _ ihA iht ihs =>
    intro ρ hρ
    have hA := ihA ρ hρ
    have ht := iht ρ hρ
    rw [interp_substL] at hA ht
    rw [El_sort] at hA
    have hs := ihs ρ hρ
    rw [List.map_append] at hs
    exact ⟨hA, ht, hs⟩
  | @dataForm Γ as k i B d hk hi _ ihas =>
    intro ρ hρ
    subst hS
    obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
    have hd := List.mem_of_getElem? hi
    have DW := BW.decls d hd
    have has := ihas ρ hρ
    simp only [List.map_nil] at has
    rw [interp_apps, El_sort]
    show apps (semSig H sig (.data k i)) _ ∈ₛ _
    rw [apps_data hglob hi has.top (by rw [has.length])]
    have ha := (ArgsOk.split H _ d.uniform has).1
    exact dataCode_mem BW hd ((params_congr hbelow DW).1 ha) _ _
  | @ctor Γ ps fs k i c B d C hk hi hc _ _ ihps ihfs =>
    intro ρ hρ
    subst hS
    obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
    have hd := List.mem_of_getElem? hi
    have DW := BW.decls d hd
    have hC := List.mem_of_getElem? hc
    have hps := ihps ρ hρ
    simp only [List.map_nil] at hps
    have hfs := ihfs ρ hρ
    obtain ⟨hF, hR⟩ := ctorFacts hglob hbelow BW hi hC
      (nestedSound H hG k B hk d hd _ ((params_congr hbelow DW).1 hps)) hps hfs
    have hpl : (ps.map (interp H (semSig H sig) · ρ)).length = d.uniform := by
      rw [hps.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
    have hfl : (fs.map (interp H (semSig H sig) · ρ)).length = C.fields.length := by
      rw [hfs.length, Ctor.tele, fieldsTele_length]
    rw [interp_apps, interp_apps, List.map_append, List.map_append]
    show apps (semSig H sig (.ctor k i c)) _ ∈ₛ El (apps (semSig H sig (.data k i)) _)
    have htop : ∀ v ∈ ps.map (interp H (semSig H sig) · ρ) ++ fs.map (interp H (semSig H sig) · ρ),
        v ∈ₛ top H := fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact hps.top v hv
      · exact hfs.top v hv
    rw [apps_ctor hglob hi hc htop hpl hfl]
    have hres : (C.result.map (Tm.substL (ps ++ fs))).map (interp H (semSig H sig) · ρ) =
        C.result.map (interp H (semSig H (sig.take k)) · (envOf ((zeroRec C.fields
          (fs.map (interp H (semSig H sig) · ρ))).reverse ++ (ps.map (interp H (semSig H sig) · ρ)).reverse))) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro y hy
      simp only [Function.comp, interp_substL, List.map_append, List.reverse_append]
      rw [interp_decl hbelow ((DW.inScope.2 C hC).1 y hy)]
      exact interp_unused₀ (DW.unused C hC) (Nat.le_refl _) (by simp [Ctor.termsAt, hy]) hfl _
    rw [hres]
    have htop' : ∀ v ∈ ps.map (interp H (semSig H sig) · ρ) ++ C.result.map (interp H (semSig H (sig.take k)) ·
        (envOf ((zeroRec C.fields (fs.map (interp H (semSig H sig) · ρ))).reverse ++
          (ps.map (interp H (semSig H sig) · ρ)).reverse))), v ∈ₛ top H := fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact hps.top v hv
      · exact hR.top v hv
    have hlen : (ps.map (interp H (semSig H sig) · ρ) ++ C.result.map (interp H (semSig H (sig.take k)) ·
        (envOf ((zeroRec C.fields (fs.map (interp H (semSig H sig) · ρ))).reverse ++
          (ps.map (interp H (semSig H sig) · ρ)).reverse)))).length = d.params.length := by
      rw [List.length_append, hpl, hR.length, Decl.indices, List.length_drop]
      have := DW.uniform_le
      omega
    rw [apps_data hglob hi htop' hlen, Family.El_dataCode, List.take_left' hpl, List.drop_left' hpl]
    refine (mem_famSet (bounded BW hd ((params_congr hbelow DW).1 hps))).2 ?_
    have := Member.intro (semCtors_at (H := H) (S := semSig H (sig.take k)) hi hc) hF
    simpa [resultOf, sCtor, zeroed_sField] using this
  | @elim Γ ps Ps Ms xs x k i ms B d hk hi hpl hPl hMl _ _ ihA =>
    intro ρ hρ
    subst hS
    obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
    have hA := ihA ρ hρ
    simp only [List.map_nil, List.map_append, List.map_cons] at hA
    rw [interp_apps, interp_apps, interp_getD]
    simp only [List.map_append, List.map_cons, List.map_nil]
    have hd := List.mem_of_getElem? hi
    have hps : ArgsOk H (semSig H (sig.take k)) [] (ps.map (interp H (semSig H sig) · ρ))
        (d.params.take d.uniform) := by
      have hT1 : (d.params.take d.uniform).length = d.uniform := by
        rw [List.length_take]; exact Nat.min_eq_left (BW.decls d hd).uniform_le
      have := (ArgsOk.split H _ d.uniform hA).1
      simp only [Block.elimTele, List.append_assoc] at this
      rw [List.take_left' hT1] at this
      exact (params_congr hbelow (BW.decls d hd)).1 (by simpa [hpl] using this)
    exact elim_mem H _ hglob hbelow BW hi ms (by simpa using hpl) (by simpa using hPl) (by simpa using hMl) hA
      (nestedSound H hG k B hk d hd _ hps) (ctorApp_val hG hk hd hps)
  | @iota Γ ps Ps Ms xs fs k i c ms B d C hk hi hc hpl hPl hMl _ _ _ ihfs ihA =>
    intro ρ hρ
    subst hS
    obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
    have hd := List.mem_of_getElem? hi
    have DW := BW.decls d hd
    have hC := List.mem_of_getElem? hc
    have hA := ihA ρ hρ
    simp only [List.map_nil, List.map_append, List.map_cons] at hA
    have hfs := ihfs ρ hρ
    simp only [Block.elimTele] at hA
    have hT1 : (d.params.take d.uniform).length = d.uniform := by
      rw [List.length_take]; exact Nat.min_eq_left DW.uniform_le
    have hpl' : (ps.map (interp H (semSig H sig) · ρ)).length = d.uniform := by simpa using hpl
    have hPl' : (Ps.map (interp H (semSig H sig) · ρ)).length = B.length := by simpa using hPl
    have hMl' : (Ms.map (interp H (semSig H sig) · ρ)).length = B.ctors.length := by simpa using hMl
    have hxl : (xs.map (interp H (semSig H sig) · ρ)).length = d.indices.length := by
      have := hA.length
      simp only [List.length_append, List.length_singleton, hT1, List.length_mapIdx, hpl', hPl', hMl'] at this
      omega
    have hA1 : ArgsOk H (semSig H sig) [] (ps.map (interp H (semSig H sig) · ρ))
        (d.params.take d.uniform) := by
      have := (ArgsOk.split H _ d.uniform hA).1
      simp only [List.append_assoc] at this
      rwa [List.take_left' hpl', List.take_left' hT1] at this
    obtain ⟨hF, -⟩ := ctorFacts hglob hbelow BW hi hC
      (nestedSound H hG k B hk d hd _ ((params_congr hbelow DW).1 hA1)) hA1 hfs
    have hA1' := (params_congr hbelow DW).1 hA1
    have w := walk (fun d' hd' => BW.uniform_eq hd hd') (C := C) (P := []) (done := [])
      (R := Member (semCtors H (semSig H (sig.take k)) B) _)
      (Rest := []) (DW.fields C hC) (by simp) rfl (by simpa [zeroRec_nil] using envOk_params hA1') hpl'
      (by simpa [sCtor, zeroRec_nil] using hF)
    have hfl : (fs.map (interp H (semSig H sig) · ρ)).length = C.fields.length := by
      rw [hfs.length, Ctor.tele, fieldsTele_length]
    have htopc : ∀ v ∈ ps.map (interp H (semSig H sig) · ρ) ++ fs.map (interp H (semSig H sig) · ρ),
        v ∈ₛ top H := fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact hA1.top v hv
      · exact hfs.top v hv
    have hcv : interp H (semSig H sig) (Tm.apps (.glob (.ctor k i c)) (ps ++ fs)) ρ =
        val c (fs.map (interp H (semSig H sig) · ρ)) := by
      rw [interp_apps, List.map_append]
      exact apps_ctor hglob hi hc htopc hpl' hfl
    rw [interp_apps]
    simp only [List.map_append, List.map_cons, List.map_nil] at hA ⊢
    rw [hcv] at hA ⊢
    show apps (semSig H sig (.elim k i ms)) _ = interp H (semSig H sig) (Tm.apps (Ms.getD (B.offset i + c) .irr) _) ρ
    rw [apps_elim H _ hglob hi ms hA.top hpl' hPl' hMl' hxl]
    rw [show recV (semCtors H (semSig H (sig.take k)) B) (ps.map (interp H (semSig H sig) · ρ))
        (Ms.map (interp H (semSig H sig) · ρ)) (fun p => ms.getD p 0) i
        (val c (fs.map (interp H (semSig H sig) · ρ))) = _ from
      recV_val semCtors_tagged (semCtors_at (H := H) (S := semSig H (sig.take k)) hi hc) (by simpa [sCtor] using hF),
      interp_apps, List.map_append, interp_getD]
    congr 2
    have := interp_ihArgs H _ hglob hbelow BW hd hC ms (ρ := ρ) (Ps := Ps) (Ms := Ms) hpl hPl hMl
      (by simpa using hfl) hA1'
      (fun v hv => by
        simp only [List.map_append, List.mem_append] at hv
        rcases hv with ((hv | hv) | hv) | hv
        · exact hA1.top v hv
        · exact hA.top v (by simp [hv])
        · exact hA.top v (by simp [hv])
        · exact hfs.top v hv)
      (by simpa [sCtor] using hF)
      (fun i' p Δ ys hh hi' => by
        obtain ⟨dp, hp, hfit⟩ := w.2 i' p Δ ys hh hi'
        exact ⟨dp, hp, fun bs hbs => by simpa using hfit bs (by simpa using hbs)⟩)
      (Fs := C.fields) (Q := []) rfl
    simp only [List.length_nil, List.drop_zero, List.take_zero, zeroRec_nil, List.reverse_nil] at this
    simp only [sCtor]
    exact this.symm
  | @iotaNest Γ ps Ps Ms xs fs k i c ms B d M C hk hi hn hc hpl hPl hMl _ _ _ ihfs ihA =>
    intro ρ hρ
    subst hS
    obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
    have hd := List.mem_of_getElem? hi
    have DW := BW.decls d hd
    have hC := List.mem_of_getElem? hc
    have hA := ihA ρ hρ
    simp only [List.map_nil, List.map_append, List.map_cons] at hA
    have hfs := ihfs ρ hρ
    simp only [Block.elimTele] at hA
    have hT1 : (d.params.take d.uniform).length = d.uniform := by
      rw [List.length_take]; exact Nat.min_eq_left DW.uniform_le
    have hpl' : (ps.map (interp H (semSig H sig) · ρ)).length = d.uniform := by simpa using hpl
    have hPl' : (Ps.map (interp H (semSig H sig) · ρ)).length = B.length := by simpa using hPl
    have hMl' : (Ms.map (interp H (semSig H sig) · ρ)).length = B.ctors.length := by simpa using hMl
    have hxl : (xs.map (interp H (semSig H sig) · ρ)).length = d.indices.length := by
      have := hA.length
      simp only [List.length_append, List.length_singleton, hT1, List.length_mapIdx, hpl', hPl', hMl'] at this
      omega
    have hA1 : ArgsOk H (semSig H sig) [] (ps.map (interp H (semSig H sig) · ρ))
        (d.params.take d.uniform) := by
      have := (ArgsOk.split H _ d.uniform hA).1
      simp only [List.append_assoc] at this
      rwa [List.take_left' hpl', List.take_left' hT1] at this
    obtain ⟨hF, -⟩ := ctorFacts hglob hbelow BW hi hC
      (nestedSound H hG k B hk d hd _ ((params_congr hbelow DW).1 hA1)) hA1 hfs
    have hA1' := (params_congr hbelow DW).1 hA1
    have w := walk (fun d' hd' => BW.uniform_eq hd hd') (C := C) (P := []) (done := [])
      (R := Member (semCtors H (semSig H (sig.take k)) B) _)
      (Rest := []) (DW.fields C hC) (by simp) rfl (by simpa [zeroRec_nil] using envOk_params hA1') hpl'
      (by simpa [sCtor, zeroRec_nil] using hF)
    have hfl : (fs.map (interp H (semSig H sig) · ρ)).length = C.fields.length := by
      rw [hfs.length, Ctor.tele, fieldsTele_length]
    have htopc : ∀ v ∈ ps.map (interp H (semSig H sig) · ρ) ++ fs.map (interp H (semSig H sig) · ρ),
        v ∈ₛ top H := fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact hA1.top v hv
      · exact hfs.top v hv
    have hcv : interp H (semSig H sig) (Tm.apps (.glob (.ctor M.data M.member c)) (M.args.map (Tm.substL ps) ++ fs)) ρ =
        val c (fs.map (interp H (semSig H sig) · ρ)) := by
      obtain ⟨BI, dI, hw⟩ := BW.nested d hd M hn
      have hBI : sig[M.data]? = some BI := by
        have := hw.target; rwa [List.getElem?_take_of_lt hw.data_lt] at this
      obtain ⟨-, hglobI, -⟩ := declAt H hG hBI
      have hX := nest_fit hG hk hd hw hA1'
      obtain ⟨CI, hCI⟩ : ∃ CI, dI.ctors[c]? = some CI := by
        have hcl : c < d.ctors.length := (List.getElem?_eq_some_iff.1 hc).1
        exact ⟨dI.ctors[c]'(by rw [← hw.ctors_length]; exact hcl), List.getElem?_eq_getElem _⟩
      obtain ⟨-, hlen, -⟩ := hw.ctors c CI C hCI hc
      rw [interp_apps, List.map_append, List.map_map]
      have e : M.args.map ((fun x => interp H (semSig H sig) x ρ) ∘ Tm.substL ps) =
          M.args.map (interp H (semSig H sig) · (envOf (ps.map (interp H (semSig H sig) · ρ)).reverse)) :=
        List.map_congr_left fun D _ => by simp only [Function.comp]; exact interp_substL H _ ps D ρ
      rw [e]
      show apps (semSig H sig (.ctor M.data M.member c)) _ = _
      refine apps_ctor hglobI hw.member hCI (fun v hv => ?_) (by rw [hX.length, hw.no_indices])
        (by rw [hfl, hlen])
      rcases List.mem_append.1 hv with hv | hv
      · exact hX.top v hv
      · exact hfs.top v hv
    rw [interp_apps]
    simp only [List.map_append, List.map_cons, List.map_nil] at hA ⊢
    rw [hcv] at hA ⊢
    show apps (semSig H sig (.elim k i ms)) _ = interp H (semSig H sig) (Tm.apps (Ms.getD (B.offset i + c) .irr) _) ρ
    rw [apps_elim H _ hglob hi ms hA.top hpl' hPl' hMl' hxl]
    rw [show recV (semCtors H (semSig H (sig.take k)) B) (ps.map (interp H (semSig H sig) · ρ))
        (Ms.map (interp H (semSig H sig) · ρ)) (fun p => ms.getD p 0) i
        (val c (fs.map (interp H (semSig H sig) · ρ))) = _ from
      recV_val semCtors_tagged (semCtors_at (H := H) (S := semSig H (sig.take k)) hi hc) (by simpa [sCtor] using hF),
      interp_apps, List.map_append, interp_getD]
    congr 2
    have := interp_ihArgs H _ hglob hbelow BW hd hC ms (ρ := ρ) (Ps := Ps) (Ms := Ms) hpl hPl hMl
      (by simpa using hfl) hA1'
      (fun v hv => by
        simp only [List.map_append, List.mem_append] at hv
        rcases hv with ((hv | hv) | hv) | hv
        · exact hA1.top v hv
        · exact hA.top v (by simp [hv])
        · exact hA.top v (by simp [hv])
        · exact hfs.top v hv)
      (by simpa [sCtor] using hF)
      (fun i' p Δ ys hh hi' => by
        obtain ⟨dp, hp, hfit⟩ := w.2 i' p Δ ys hh hi'
        exact ⟨dp, hp, fun bs hbs => by simpa using hfit bs (by simpa using hbs)⟩)
      (Fs := C.fields) (Q := []) rfl
    simp only [List.length_nil, List.drop_zero, List.take_zero, zeroRec_nil, List.reverse_nil] at this
    simp only [sCtor]
    exact this.symm
  | eqUnivData _ _ _ _ _ =>
    intro ρ _
    show propCode _ = propCode True
    exact propCode_congr ⟨fun _ => trivial, fun _ => rfl⟩
  | @eqDataNeq Γ as as' k i k' i' l B B' d d' hk hi hk' hi' hne _ _ ihas ihas' =>
    intro ρ hρ
    subst hS
    show propCode (interp H (semSig H sig) (Tm.apps _ as) ρ = interp H (semSig H sig) (Tm.apps _ as') ρ) = propCode False
    have ha := ihas ρ hρ
    have ha' := ihas' ρ hρ
    simp only [List.map_nil] at ha ha'
    rw [interp_data H hG hk hi ha, interp_data H hG hk' hi' ha']
    refine propCode_congr ⟨fun e => ?_, False.elim⟩
    obtain ⟨e1, e2⟩ := pair_inj (pair_inj (pair_inj (pair_inj e).1).2).1
    exact hne (by rw [nat_inj e1, nat_inj e2])
  | @eqDataHead Γ as Y h k i l B d hk hi _ hY ihas =>
    intro ρ hρ
    subst hS
    show propCode (interp H (semSig H sig) (Tm.apps _ as) ρ = interp H (semSig H sig) Y ρ) = propCode False
    have ha := ihas ρ hρ
    simp only [List.map_nil] at ha
    rw [interp_data H hG hk hi ha]
    refine propCode_congr ⟨fun e => ?_, False.elim⟩
    have ht := congrArg tag e
    rw [Family.tag_dataCode] at ht
    have hy : tag (interp H (semSig H sig) Y ρ) = fst (enc h) := by
      rw [← hd_interp H (semSig H sig) hY ρ, hd, fst_pair]
    rw [hy] at ht
    cases h <;> simp only [enc, fst_pair] at ht <;> exact absurd (nat_inj ht) (by omega)
  | @eqHeadData Γ as Y h k i l B d hk hi _ hY ihas =>
    intro ρ hρ
    subst hS
    show propCode (interp H (semSig H sig) Y ρ = interp H (semSig H sig) (Tm.apps _ as) ρ) = propCode False
    have ha := ihas ρ hρ
    simp only [List.map_nil] at ha
    rw [interp_data H hG hk hi ha]
    refine propCode_congr ⟨fun e => ?_, False.elim⟩
    have ht := congrArg tag e.symm
    rw [Family.tag_dataCode] at ht
    have hy : tag (interp H (semSig H sig) Y ρ) = fst (enc h) := by
      rw [← hd_interp H (semSig H sig) hY ρ, hd, fst_pair]
    rw [hy] at ht
    cases h <;> simp only [enc, fst_pair] at ht <;> exact absurd (nat_inj ht) (by omega)
  | @eqCtorNeq Γ ps fs ps' fs' as k i c c' B d C C' hk hi hne hc hc' _ _ _ _ ihps ihfs ihps' ihfs' =>
    intro ρ hρ
    subst hS
    show propCode (interp H (semSig H sig) (Tm.apps _ (ps ++ fs)) ρ = interp H (semSig H sig) (Tm.apps _ (ps' ++ fs')) ρ) =
      propCode False
    have hps := ihps ρ hρ
    have hps' := ihps' ρ hρ
    simp only [List.map_nil] at hps hps'
    rw [interp_ctorApp H hG hk hi hc hps (ihfs ρ hρ), interp_ctorApp H hG hk hi hc' hps' (ihfs' ρ hρ)]
    exact propCode_congr ⟨fun e => hne (by have := (val_inj e).1; omega), False.elim⟩
  | @castCtor Γ ps fs as as' e k i c B d C hk hi hc _ _ _ _ ihps ihfs ihas' _ =>
    intro ρ hρ
    subst hS
    obtain ⟨BW, hglob, _⟩ := declAt H hG hk
    have DW := BW.decls d (List.mem_of_getElem? hi)
    have hps := ihps ρ hρ
    have ha' := ihas' ρ hρ
    have hfs := ihfs ρ hρ
    simp only [List.map_nil] at hps ha'
    show interp H (semSig H sig) (Tm.apps _ (ps ++ fs)) ρ = interp H (semSig H sig) (Tm.apps _ (as'.take d.uniform ++ _)) ρ
    have hfl : fs.length = C.fields.length := by
      have := hfs.length; rw [List.length_map, Ctor.tele, fieldsTele_length] at this; exact this
    have ecf := interp_castFields H (semSig H sig) k d ps (as'.take d.uniform) fs ρ C.fields 0 []
      (by omega)
    simp only [List.map_nil, List.nil_append, List.drop_zero, ← hfl, List.take_length] at ecf
    rw [interp_ctorApp H hG hk hi hc hps hfs, interp_apps, List.map_append, ecf]
    have ha'u := (ArgsOk.split H _ d.uniform ha').1
    refine (apps_ctor hglob hi hc (fun v hv => ?_) ?_ (by simpa using hfl)).symm
    · rcases List.mem_append.1 hv with hv | hv
      · rw [List.map_take] at hv; exact ha'u.top v hv
      · exact hfs.top v hv
    · rw [List.map_take, ha'u.length, List.length_take]; exact Nat.min_eq_left DW.uniform_le
  | @eqCtor Γ ps fs ps' fs' as k i c B d C hk hi hc _ _ _ _ ihps ihfs ihps' ihfs' =>
    intro ρ hρ
    subst hS
    show propCode (interp H (semSig H sig) (Tm.apps _ (ps ++ fs)) ρ =
      interp H (semSig H sig) (Tm.apps _ (ps' ++ fs')) ρ) = _
    have hps := ihps ρ hρ
    have hps' := ihps' ρ hρ
    have hfs := ihfs ρ hρ
    have hfs' := ihfs' ρ hρ
    simp only [List.map_nil] at hps hps'
    rw [interp_ctorApp H hG hk hi hc hps hfs, interp_ctorApp H hG hk hi hc hps' hfs']
    have E := eqFields_iff H (semSig H sig) k d ps fs fs' ρ C.fields 0
    rw [interp_andAll H _ ρ _ E.1]
    refine propCode_congr ⟨fun e => E.2.2 fun i hi _ => ?_, fun h => ?_⟩
    · have e' := congrArg (·[i]?) (val_inj e).2
      simp only [List.getElem?_map] at e'
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, Nat.zero_add]
      revert e'
      cases fs[i]? <;> cases fs'[i]? <;> intro e' <;> simp at e' <;> first | rfl | exact e'
    · have hfl : fs.length = C.fields.length := by
        have := hfs.length; rw [List.length_map, Ctor.tele, fieldsTele_length] at this; exact this
      have hfl' : fs'.length = C.fields.length := by
        have := hfs'.length; rw [List.length_map, Ctor.tele, fieldsTele_length] at this; exact this
      have h' := E.2.1 h
      congr 1
      apply List.ext_getElem (by simp [hfl, hfl'])
      intro i hi hi'
      simp only [List.length_map] at hi hi'
      by_cases hl : C.fields[i].level d.level = 0
      · rw [ArgsOk.zero H _ hfs i (by omega) (by simpa using hi) hl,
          ArgsOk.zero H _ hfs' i (by omega) (by simpa using hi') hl]
      · have := h' i (by omega) hl
        simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi', Option.getD_some] at this
        simpa using this
  | @dataProj Γ as as' e bs k i c j B d C F hk hi hc hF hFn _ _ _ _ _ ihas ihas' ihe ihbs ihcbs =>
    intro ρ hρ
    subst hS
    obtain ⟨BW, hglob, hbelow⟩ := declAt H hG hk
    have hd := List.mem_of_getElem? hi
    have DW := BW.decls d hd
    have hC := List.mem_of_getElem? hc
    have hj : j < C.fields.length := (List.getElem?_eq_some_iff.1 hF).1
    have ha := ihas ρ hρ
    have ha' := ihas' ρ hρ
    simp only [List.map_nil] at ha ha'
    have he := ihe ρ hρ
    have hbs := ihbs ρ hρ
    have hcbs := ihcbs ρ hρ
    have hau := (ArgsOk.split H _ d.uniform ha).1
    have hau' := (ArgsOk.split H _ d.uniform ha').1
    rw [List.map_take] at hbs hcbs
    have hbl : bs.length = j := by
      have := hbs.length
      rw [List.length_map, List.length_take, Ctor.tele, fieldsTele_length] at this; omega
    have ecf := interp_castFields H (semSig H sig) k d (as.take d.uniform) (as'.take d.uniform) bs ρ
      (C.fields.take j) 0 [] (by simp; omega)
    have hbt : (bs.drop 0).take (C.fields.take j).length = bs := by
      simp only [List.drop_zero, List.length_take]; rw [List.take_of_length_le (by omega)]
    rw [hbt] at ecf
    simp only [List.map_nil, List.nil_append] at ecf
    rw [ecf] at hcbs
    have heq : interp H (semSig H sig) (Tm.apps (.glob (.data k i)) as) ρ =
        interp H (semSig H sig) (Tm.apps (.glob (.data k i)) as') ρ := by
      change _ ∈ₛ El (propCode _) at he
      rw [El_propCode] at he
      exact (mem_ofProp.1 he).1
    rw [interp_data H hG hk hi ha, interp_data H hG hk hi ha'] at heq
    have hlabel := dataCode_label heq
    obtain ⟨hpre, hysa⟩ := prefixFacts hbelow BW hd hC hj hau hbs
    obtain ⟨-, hysa'⟩ := prefixFacts hbelow BW hd hC hj hau' hcbs
    have hc' : (semCtors H (semSig H (sig.take k)) B)[B.offset i + c]? =
        some (sCtor H (semSig H (sig.take k)) i c C) := semCtors_at hi hc
    have hfc := fieldCode_eq hlabel hc' (by simpa [sCtor] using hj) (by simpa [sCtor] using hpre)
    simp only [sCtor, List.getElem?_map, hF, Option.map_some] at hfc
    show empty ∈ₛ El (propCode _)
    rw [El_propCode, mem_ofProp]
    refine ⟨?_, rfl⟩
    rw [interp_substL, interp_substL, List.map_append, List.map_append, ecf, List.map_take,
      List.map_take, List.reverse_append, List.reverse_append]
    have hbl' : (bs.map (interp H (semSig H sig) · ρ)).length = j := by simp [hbl]
    rw [interp_fieldTy_unused (DW.unused C hC) hj hF hbl', interp_fieldTy_unused (DW.unused C hC) hj hF hbl']
    cases F with
    | plain A l =>
      have hA : A.globsBelow k := (DW.inScope.2 C hC).2 (.plain A l) (List.mem_of_getElem? hF)
      simp only [Field.ty]
      rw [interp_decl hbelow hA, interp_decl hbelow hA]
      simpa only [fieldCode, sField] using hfc
    | recur p Δ ys hh =>
      obtain ⟨dq, hq, rfl⟩ := (DW.fields C hC).head_key p Δ ys hh (List.mem_of_getElem? hF)
      have hdk : dq.key = none := by
        cases h : dq.key with
        | none => rfl
        | some _ => simp [h, Field.nested] at hFn
      rw [hdk] at hF ⊢
      have hsc : (∀ q ∈ Δ, q.1.globsBelow k) ∧ ∀ y ∈ ys, y.globsBelow k :=
        (DW.inScope.2 C hC).2 (.recur p Δ ys none) (List.mem_of_getElem? hF)
      simp only [Field.ty, recHead]
      simp only [fieldCode, sField] at hfc
      obtain ⟨dp, hp, hy1⟩ := hysa p Δ ys none hF
      obtain ⟨dp', hp', hy2⟩ := hysa' p Δ ys none hF
      rw [hp] at hp'
      cases hp'
      exact interp_recur_eq hglob BW hd hp hsc.2 hbelow (Nat.pos_iff_ne_zero.1 DW.level_pos)
        ((params_congr hbelow DW).1 hau) ((params_congr hbelow DW).1 hau') hlabel Δ hsc.1 j _ _
        (by simp [zeroRec_length, hbl]) (by simp [zeroRec_length, hbl]) hy1 hy2 hfc

/-! ## Consistency -/

/-- A well-formed signature has a model: each declaration's premises hold
with the meanings of the ones before it. -/
theorem good_of_sigOk {sig : Sig} (h : SigOk N sig) : Good H sig := by
  induction h with
  | nil => intro k d hk; simp at hk
  | @snoc sig d _ hd ih =>
    intro k d' hk
    by_cases hlt : k < sig.length
    · rw [List.getElem?_append_left hlt] at hk
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact ih k d' hk
    · have hk' : k = sig.length := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        simp at this; omega
      subst hk'
      rw [List.getElem?_append_right (Nat.le_refl _)] at hk
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hd.map fun j hj => sound H _ rfl ih hj

include H in
/-- No closed term has type `@Bottom`, in any well-formed signature, for any
bound `N` on the universes that has a hierarchy. -/
theorem consistent {sig : Sig} (hsig : SigOk N sig) (t : Tm) : ¬ Deriv N sig (.ty [] t .bot) := fun d => by
  have h : _ ∈ₛ El (propCode False) := sound H _ rfl (good_of_sigOk H hsig) d (fun _ => empty) trivial
  rw [El_propCode] at h
  exact (mem_ofProp.1 h).1

end Model
