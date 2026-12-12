import Proofs.Typing

/-!
# Numerals

The kernel keeps a numeral of its prelude's `@Nat` as a number and computes
`+`, `-`, `*`, `<`, `==`, `@Nat.pred` and `@Nat.is_zero` on two numerals by
machine arithmetic (Rule [Nat-Literal], `crates/kernel/src/prelude.rs`). Here
a numeral is what it stands for, its constructor chain `num k n`, and each
definition is the prelude's, with the globals it calls written out. The
theorems below derive, by Beta, Data-Iota and Cast-Refl, that each definition
applied to two numerals is convertible to the numeral or boolean the machine
gives, and, by Eq-Ctor, that the equality of two numerals is `@Top` or
`@Bottom` by their numbers. So the rule adds no equation, and
`Lean Consistency` covers it.

A definition's lambdas carry their domains, as every lambda here does
(`Proofs/Syntax.lean`), and its recursors take their motives in `@Type 1`, as
the prelude's `&{.m = 1}` gives them; the motive's type is in `@Type 2`, so
the theorems assume the universes reach it (`Prelude`).
-/

open Tm

set_option linter.unusedSectionVars false

namespace Numerals

/-- The prelude's `@Nat`: `Zero`, then `Succ` with one recursive field. -/
def natDecl : Decl := ⟨[], 0, 1, [⟨[], []⟩, ⟨[.recur 0 [] [] none], []⟩], none⟩

/-- The prelude's `Bool`: `False`, then `True`. -/
def boolDecl : Decl := ⟨[], 0, 1, [⟨[], []⟩, ⟨[], []⟩], none⟩

/-- Where the prelude's types are: `@Nat` is declaration `k`, `Bool`
declaration `b`, and the universes reach `@Type 1 : @Type 2`, which the
recursors' motives need. -/
structure Prelude (N : Nat) (sig : Sig) (k b : Nat) : Prop where
  two_le : 2 ≤ N
  nat : sig[k]? = some [natDecl]
  bool : sig[b]? = some [boolDecl]

/-- `t` names no variable. -/
def Closed (t : Tm) : Prop := (∀ ξ, rename ξ t = t) ∧ ∀ σ, subst σ t = t

theorem Closed.rename {t : Tm} (h : Closed t) (ξ : Nat → Nat) : Tm.rename ξ t = t := h.1 ξ
theorem Closed.subst {t : Tm} (h : Closed t) (σ : Nat → Tm) : Tm.subst σ t = t := h.2 σ

theorem closed_glob (g : Glob) : Closed (glob g) := ⟨fun _ => rfl, fun _ => rfl⟩

theorem closed_app {f a : Tm} (hf : Closed f) (ha : Closed a) : Closed (app f a) :=
  ⟨fun ξ => by simp [rename, hf.rename, ha.rename], fun σ => by simp [subst, hf.subst, ha.subst]⟩

section Terms

variable (k b : Nat)

/-- The type `@Nat`. -/
abbrev nat : Tm := glob (.data k 0)
abbrev zero : Tm := glob (.ctor k 0 0)
abbrev succ (t : Tm) : Tm := app (glob (.ctor k 0 1)) t

-- Rule [Nat-Literal]: the numeral `n` stands for its constructor chain
/-- The numeral `n`: `@Nat.Succ` `n` times around `@Nat.Zero`. -/
def num : Nat → Tm
  | 0 => zero k
  | n + 1 => succ k (num n)

abbrev bool : Tm := glob (.data b 0)
abbrev fls : Tm := glob (.ctor b 0 0)
abbrev tru : Tm := glob (.ctor b 0 1)

/-- The boolean the machine gives, as a constructor. -/
def ofBool : Bool → Tm
  | false => fls b
  | true => tru b

/-- `\_ => T`, a motive over `@Nat`. -/
abbrev motive (T : Tm) : Tm := lam (nat k) T

/-- `@Nat.elim (motive) m0 m1 x`. -/
abbrev elimN (P m0 m1 x : Tm) : Tm := apps (glob (.elim k 0 [1])) [P, m0, m1, x]

/-- `Bool.elim (\_ => Bool) m0 m1 x`, `m0` for `False` and `m1` for `True`. -/
abbrev elimB (m0 m1 x : Tm) : Tm := apps (glob (.elim b 0 [1])) [lam (bool b) (bool b), m0, m1, x]

end Terms

theorem closed_num (k : Nat) : (n : Nat) → Closed (num k n)
  | 0 => closed_glob _
  | n + 1 => closed_app (closed_glob _) (closed_num k n)

@[simp] theorem rename_num (k n : Nat) (ξ : Nat → Nat) : rename ξ (num k n) = num k n := (closed_num k n).rename ξ
@[simp] theorem subst_num (k n : Nat) (σ : Nat → Tm) : subst σ (num k n) = num k n := (closed_num k n).subst σ

theorem ofBool_closed (b : Nat) : (x : Bool) → Closed (ofBool b x)
  | false => closed_glob _
  | true => closed_glob _

@[simp] theorem rename_ofBool (b : Nat) (x : Bool) (ξ : Nat → Nat) : rename ξ (ofBool b x) = ofBool b x :=
  (ofBool_closed b x).rename ξ
@[simp] theorem subst_ofBool (b : Nat) (x : Bool) (σ : Nat → Tm) : subst σ (ofBool b x) = ofBool b x :=
  (ofBool_closed b x).subst σ

/-! ## Typing the prelude's types and constructors -/

variable {N : Nat} {sig : Sig} {k b : Nat}

section Basics

variable (H : Prelude N sig k b)
include H

theorem natTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (nat k) (sort 1)) := by
  have h := Deriv.dataForm (as := []) (i := 0) H.nat rfl (Deriv.argsNil hΓ)
  simpa [apps, natDecl] using h

theorem boolTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (bool b) (sort 1)) := by
  have h := Deriv.dataForm (as := []) (i := 0) H.bool rfl (Deriv.argsNil hΓ)
  simpa [apps, boolDecl] using h

theorem univTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (sort 1) (sort 2)) :=
  Deriv.univ hΓ H.two_le

theorem zeroTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (zero k) (nat k)) := by
  have h := Deriv.ctor (i := 0) (ps := []) (fs := []) (c := 0) (C := ⟨[], []⟩) H.nat rfl rfl
    (Deriv.argsNil hΓ) (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ)
  simpa [apps] using h

theorem succTy {Γ : List Tm} {t : Tm} (hΓ : Deriv N sig (.wf Γ)) (ht : Deriv N sig (.ty Γ t (nat k))) :
    Deriv N sig (.ty Γ (succ k t) (nat k)) := by
  have h := Deriv.ctor (i := 0) (ps := []) (fs := [t]) (c := 1) (C := ⟨[.recur 0 [] [] none], []⟩) H.nat rfl rfl
    (Deriv.argsNil hΓ)
    (by
      show Deriv N sig (.args Γ [] [t] [(nat k, 1)])
      exact Deriv.argsCons (l := 1) (natTy H hΓ) ht (Deriv.argsNil hΓ))
  simpa [apps] using h

theorem numTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : (n : Nat) → Deriv N sig (.ty Γ (num k n) (nat k))
  | 0 => zeroTy H hΓ
  | n + 1 => succTy H hΓ (numTy hΓ n)

theorem flsTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (fls b) (bool b)) := by
  have h := Deriv.ctor (i := 0) (ps := []) (fs := []) (c := 0) (C := ⟨[], []⟩) H.bool rfl rfl
    (Deriv.argsNil hΓ) (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ)
  simpa [apps] using h

theorem truTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (tru b) (bool b)) := by
  have h := Deriv.ctor (i := 0) (ps := []) (fs := []) (c := 1) (C := ⟨[], []⟩) H.bool rfl rfl
    (Deriv.argsNil hΓ) (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ)
  simpa [apps] using h

theorem ofBoolTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : (x : Bool) → Deriv N sig (.ty Γ (ofBool b x) (bool b))
  | false => flsTy H hΓ
  | true => truTy H hΓ

theorem wfNat {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.wf (nat k :: Γ)) :=
  Deriv.wfCons (natTy H hΓ)

theorem wfBool {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.wf (bool b :: Γ)) :=
  Deriv.wfCons (boolTy H hΓ)

end Basics

/-! ## The recursor of `@Nat`

At a motive `\_ => T` for a closed type `T : @Type 1`. -/

section Elim

variable (H : Prelude N sig k b) {T : Tm} (hTc : Closed T)
  (hT : ∀ {Δ : List Tm}, Deriv N sig (.wf Δ) → Deriv N sig (.ty Δ T (sort 1)))
include H hTc hT

theorem motive_closed : Closed (motive k T) :=
  ⟨fun ξ => by simp [rename, hTc.rename], fun σ => by simp [subst, hTc.subst]⟩

theorem motiveTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (motive k T) (pi 1 2 (nat k) (sort 1))) :=
  Deriv.lam (by decide) (natTy H hΓ) (univTy H (wfNat H hΓ)) (hT (wfNat H hΓ))

/-- `(\_ => T) x` is `T`. -/
theorem motiveBeta {Γ : List Tm} {x : Tm} (hΓ : Deriv N sig (.wf Γ)) (hx : Deriv N sig (.ty Γ x (nat k))) :
    Deriv N sig (.conv Γ (app (motive k T) x) T (sort 1)) := by
  have h := Deriv.beta (l' := 1) (by decide) (natTy H hΓ) (hT (wfNat H hΓ)) hx
  simpa [inst, subst, hTc.subst] using h

theorem motiveAppTy {Γ : List Tm} {x : Tm} (hΓ : Deriv N sig (.wf Γ)) (hx : Deriv N sig (.ty Γ x (nat k))) :
    Deriv N sig (.ty Γ (app (motive k T) x) (sort 1)) := by
  simpa [inst, subst] using Deriv.app (motiveTy H hTc hT hΓ) hx

/-- A value of `(\_ => T) x` is one of `T`, and back. -/
theorem toT {Γ : List Tm} {x t : Tm} (hΓ : Deriv N sig (.wf Γ)) (hx : Deriv N sig (.ty Γ x (nat k)))
    (ht : Deriv N sig (.ty Γ t (app (motive k T) x))) : Deriv N sig (.ty Γ t T) :=
  Deriv.conv ht (motiveBeta H hTc hT hΓ hx)

theorem ofT {Γ : List Tm} {x t : Tm} (hΓ : Deriv N sig (.wf Γ)) (hx : Deriv N sig (.ty Γ x (nat k)))
    (ht : Deriv N sig (.ty Γ t T)) : Deriv N sig (.ty Γ t (app (motive k T) x)) :=
  Deriv.conv ht (Deriv.convSymm (motiveBeta H hTc hT hΓ hx))

/-- The type of the method for `@Nat.Succ`. -/
abbrev stepTy (T : Tm) : Tm :=
  pi 1 1 (nat k) (pi 1 1 (app (motive k T) (var 0)) (app (motive k T) (succ k (var 1))))

theorem stepTyTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (stepTy (k := k) T) (sort 1)) := by
  have h1 := wfNat H hΓ
  have hv0 : Deriv N sig (.ty (nat k :: Γ) (var 0) (nat k)) := by
    simpa [rename] using Deriv.var (i := 0) h1 rfl
  have hA := motiveAppTy H hTc hT h1 hv0
  have h2 : Deriv N sig (.wf (app (motive k T) (var 0) :: nat k :: Γ)) := Deriv.wfCons hA
  have hv1 : Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Γ) (var 1) (nat k)) := by
    simpa [rename] using Deriv.var (i := 1) h2 rfl
  have hB := motiveAppTy H hTc hT h2 (succTy H h2 hv1)
  have hi : Deriv N sig (.ty (nat k :: Γ) (pi 1 1 (app (motive k T) (var 0)) (app (motive k T) (succ k (var 1))))
      (sort 1)) := by simpa [imax] using Deriv.piForm hA hB
  simpa [imax] using Deriv.piForm (natTy H hΓ) hi

theorem elimArgs {Γ : List Tm} {m0 m1 x : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm0 : Deriv N sig (.ty Γ m0 T)) (hm1 : Deriv N sig (.ty Γ m1 (stepTy (k := k) T)))
    (hx : Deriv N sig (.ty Γ x (nat k))) :
    Deriv N sig (.args Γ [] ([] ++ [motive k T] ++ [m0, m1] ++ [] ++ [x]) (Block.elimTele k [natDecl] 0 natDecl [1])) := by
  have hc := motive_closed H hTc hT
  have e3 : substL ([] ++ [motive k T] ++ [m0])
      (pi 1 1 (nat k) (pi 1 1 (app (var 2) (var 0)) (app (var 3) (succ k (var 1))))) = stepTy (k := k) T := by
    show pi 1 1 (nat k) (pi 1 1 (app (shift (motive k T)) (var 0))
      (app (shift (shift (motive k T))) (succ k (var 1)))) = _
    simp only [shift, hc.rename]
  show Deriv N sig (.args Γ [] [motive k T, m0, m1, x]
    [(pi 1 2 (nat k) (sort 1), 2), (app (var 0) (zero k), 1),
      (pi 1 1 (nat k) (pi 1 1 (app (var 2) (var 0)) (app (var 3) (succ k (var 1)))), 1), (nat k, 1)])
  have hP : Deriv N sig (.ty Γ (pi 1 2 (nat k) (sort 1)) (sort 2)) := by
    simpa [imax] using Deriv.piForm (natTy H hΓ) (univTy H (wfNat H hΓ))
  refine Deriv.argsCons (l := 2) hP (motiveTy H hTc hT hΓ) ?_
  refine Deriv.argsCons (l := 1) (A := app (var 0) (zero k)) (motiveAppTy H hTc hT hΓ (zeroTy H hΓ))
    (ofT H hTc hT hΓ (zeroTy H hΓ) hm0) ?_
  refine Deriv.argsCons (l := 1) (by rw [e3]; exact stepTyTy H hTc hT hΓ) (by rw [e3]; exact hm1) ?_
  exact Deriv.argsCons (l := 1) (natTy H hΓ) hx (Deriv.argsNil hΓ)

theorem elimTy {Γ : List Tm} {m0 m1 x : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm0 : Deriv N sig (.ty Γ m0 T)) (hm1 : Deriv N sig (.ty Γ m1 (stepTy (k := k) T)))
    (hx : Deriv N sig (.ty Γ x (nat k))) : Deriv N sig (.ty Γ (elimN k (motive k T) m0 m1 x) T) := by
  have h := Deriv.elim (i := 0) (ps := []) (Ps := [motive k T]) (Ms := [m0, m1]) (xs := []) H.nat rfl rfl rfl rfl rfl (elimArgs H hTc hT hΓ hm0 hm1 hx)
  exact toT H hTc hT hΓ hx (by simpa [apps] using h)

/-- A cast from a type to itself is the identity. -/
theorem castSelf {Γ : List Tm} {A t : Tm} (hΓ : Deriv N sig (.wf Γ)) (hA : Deriv N sig (.ty Γ A (sort 1)))
    (ht : Deriv N sig (.ty Γ t A)) : Deriv N sig (.conv Γ (cast A A irr t) t A) :=
  Deriv.castRefl hA (Deriv.refl (by decide) (univTy H hΓ) hA) ht

-- Rule [Data-Iota]
theorem iotaZero {Γ : List Tm} {m0 m1 : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm0 : Deriv N sig (.ty Γ m0 T)) (hm1 : Deriv N sig (.ty Γ m1 (stepTy (k := k) T))) :
    Deriv N sig (.conv Γ (elimN k (motive k T) m0 m1 (zero k)) m0 T) := by
  have h := Deriv.iota (i := 0) (ps := []) (Ps := [motive k T]) (Ms := [m0, m1]) (xs := []) (fs := []) (c := 0) (C := ⟨[], []⟩) (ms := [1]) H.nat rfl rfl rfl rfl rfl rfl
    (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ)
    (by simpa [apps] using elimArgs H hTc hT hΓ hm0 hm1 (zeroTy H hΓ))
  have h' : Deriv N sig (.conv Γ (elimN k (motive k T) m0 m1 (zero k))
      (cast (app (motive k T) (zero k)) (app (motive k T) (zero k)) irr m0) (app (motive k T) (zero k))) := by
    simpa [apps, Decl.ihArgs, Block.offset] using h
  have hA := motiveAppTy H hTc hT hΓ (zeroTy H hΓ)
  have hc := castSelf H hTc hT hΓ hA (ofT H hTc hT hΓ (zeroTy H hΓ) hm0)
  exact Deriv.convType (Deriv.convTrans h' hc) (motiveBeta H hTc hT hΓ (zeroTy H hΓ))

-- Rule [Data-Iota]
theorem iotaSucc {Γ : List Tm} {m0 m1 x : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm0 : Deriv N sig (.ty Γ m0 T)) (hm1 : Deriv N sig (.ty Γ m1 (stepTy (k := k) T)))
    (hx : Deriv N sig (.ty Γ x (nat k))) (hxc : Closed x) :
    Deriv N sig (.conv Γ (elimN k (motive k T) m0 m1 (succ k x))
      (app (app m1 x) (elimN k (motive k T) m0 m1 x)) T) := by
  have h := Deriv.iota (i := 0) (ps := []) (Ps := [motive k T]) (Ms := [m0, m1]) (xs := []) (fs := [x]) (c := 1) (C := ⟨[.recur 0 [] [] none], []⟩) (ms := [1]) H.nat rfl rfl rfl rfl rfl rfl
    (by
      show Deriv N sig (.args Γ [] [x] [(nat k, 1)])
      exact Deriv.argsCons (l := 1) (natTy H hΓ) hx (Deriv.argsNil hΓ))
    (by simpa [apps] using elimArgs H hTc hT hΓ hm0 hm1 (succTy H hΓ hx))
  have h' : Deriv N sig (.conv Γ (elimN k (motive k T) m0 m1 (succ k x))
      (cast (app (motive k T) (succ k x)) (app (motive k T) (succ k x)) irr
        (app (app m1 x) (elimN k (motive k T) m0 m1 x))) (app (motive k T) (succ k x))) := by
    simpa [apps, Decl.ihArgs, Block.offset, substL, lams, substTele, shiftN, paramVars] using h
  have hc := motive_closed H hTc hT
  have h1 : Deriv N sig (.ty Γ (app m1 x) (pi 1 1 (app (motive k T) x) (app (motive k T) (succ k x)))) := by
    simpa [inst, subst, upS, single, shift, hTc.subst, hxc.rename] using Deriv.app hm1 hx
  have hr := ofT H hTc hT hΓ hx (elimTy H hTc hT hΓ hm0 hm1 hx)
  have h2 : Deriv N sig (.ty Γ (app (app m1 x) (elimN k (motive k T) m0 m1 x)) (app (motive k T) (succ k x))) := by
    simpa [inst, subst, hTc.subst, hxc.subst] using Deriv.app h1 hr
  have hA := motiveAppTy H hTc hT hΓ (succTy H hΓ hx)
  exact Deriv.convType (Deriv.convTrans h' (castSelf H hTc hT hΓ hA h2)) (motiveBeta H hTc hT hΓ (succTy H hΓ hx))

/-- A method for `@Nat.Succ`, `\x r => body`. -/
abbrev step (T body : Tm) : Tm := lam (nat k) (lam (app (motive k T) (var 0)) body)

theorem stepCtxWf {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.wf (app (motive k T) (var 0) :: nat k :: Γ)) := by
  have hv0 : Deriv N sig (.ty (nat k :: Γ) (var 0) (nat k)) := by
    simpa [rename] using Deriv.var (i := 0) (wfNat H hΓ) rfl
  exact Deriv.wfCons (motiveAppTy H hTc hT (wfNat H hΓ) hv0)

theorem stepInner {body : Tm}
    {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ))
    (hbody : Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Γ) body T)) :
    Deriv N sig (.ty (nat k :: Γ) (lam (app (motive k T) (var 0)) body)
      (pi 1 1 (app (motive k T) (var 0)) (app (motive k T) (succ k (var 1))))) ∧
    Deriv N sig (.ty (nat k :: Γ) (pi 1 1 (app (motive k T) (var 0)) (app (motive k T) (succ k (var 1))))
      (sort 1)) := by
  have h1 := wfNat H hΓ
  have hv0 : Deriv N sig (.ty (nat k :: Γ) (var 0) (nat k)) := by
    simpa [rename] using Deriv.var (i := 0) h1 rfl
  have hA := motiveAppTy H hTc hT h1 hv0
  have h2 := stepCtxWf H hTc hT hΓ
  have hv1 : Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Γ) (var 1) (nat k)) := by
    simpa [rename] using Deriv.var (i := 1) h2 rfl
  have hs := succTy H h2 hv1
  have hB := motiveAppTy H hTc hT h2 hs
  exact ⟨Deriv.lam (l := 1) (l' := 1) (by decide) hA hB (ofT H hTc hT h2 hs hbody),
    by simpa [imax] using Deriv.piForm hA hB⟩

/-- A method's variables: `x : @Nat` and `r : T`. -/
theorem stepVars {Δ : List Tm} (hΔ : Deriv N sig (.wf Δ)) :
    Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Δ) (var 1) (nat k)) ∧
    Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Δ) (var 0) T) := by
  have h2 := stepCtxWf H hTc hT hΔ
  have hv1 : Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Δ) (var 1) (nat k)) := by
    simpa [rename] using Deriv.var (i := 1) h2 rfl
  have hv0 : Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Δ) (var 0) (app (motive k T) (var 1))) := by
    simpa [rename, hTc.rename] using Deriv.var (i := 0) h2 rfl
  exact ⟨hv1, toT H hTc hT h2 hv1 hv0⟩

/-- In a method at a numeral `n`, `r : T`. -/
theorem stepVar {Δ : List Tm} (n : Nat) (hΔ : Deriv N sig (.wf Δ)) :
    Deriv N sig (.wf (app (motive k T) (num k n) :: Δ)) ∧
    Deriv N sig (.ty (app (motive k T) (num k n) :: Δ) (var 0) T) := by
  have h2 : Deriv N sig (.wf (app (motive k T) (num k n) :: Δ)) :=
    Deriv.wfCons (motiveAppTy H hTc hT hΔ (numTy H hΔ n))
  have hv0 : Deriv N sig (.ty (app (motive k T) (num k n) :: Δ) (var 0) (app (motive k T) (num k n))) := by
    simpa [rename, hTc.rename] using Deriv.var (i := 0) h2 rfl
  exact ⟨h2, toT H hTc hT h2 (numTy H h2 n) hv0⟩

theorem stepTyOf {body : Tm}
    {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ))
    (hbody : Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Γ) body T)) : Deriv N sig (.ty Γ (step (k := k) T body) (stepTy (k := k) T)) :=
  let h := stepInner H hTc hT hΓ hbody
  Deriv.lam (by decide) (natTy H hΓ) h.2 h.1

/-- `(\x r => body) x r` is the body at `x` and `r`, for a closed `x`. -/
theorem stepBeta {body body' x r : Tm}
    {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ))
    (hbody : Deriv N sig (.ty (app (motive k T) (var 0) :: nat k :: Γ) body T))
    (eb : subst (upS (single x)) body = body')
    (hx : Deriv N sig (.ty Γ x (nat k))) (hxc : Closed x)
    (hb' : Deriv N sig (.ty (app (motive k T) x :: Γ) body' T)) (hr : Deriv N sig (.ty Γ r T)) :
    Deriv N sig (.conv Γ (app (app (step (k := k) T body) x) r) (inst body' r) T) := by
  have hOuter := Deriv.beta (l' := 1) (by decide) (natTy H hΓ) (stepInner H hTc hT hΓ hbody).1 hx
  have hOuter' : Deriv N sig (.conv Γ (app (step (k := k) T body) x) (lam (app (motive k T) x) body')
      (pi 1 1 (app (motive k T) x) (app (motive k T) (succ k x)))) := by
    simpa [inst, subst, upS, single, shift, hTc.subst, hxc.rename, eb] using hOuter
  have hr' := ofT H hTc hT hΓ hx hr
  have hApp : Deriv N sig (.conv Γ (app (app (step (k := k) T body) x) r) (app (lam (app (motive k T) x) body') r)
      (app (motive k T) (succ k x))) := by
    simpa [inst, subst, hTc.subst, hxc.subst] using Deriv.appCong hOuter' (Deriv.convRefl hr')
  have hInner := Deriv.beta (l' := 1) (by decide) (motiveAppTy H hTc hT hΓ hx) hb' hr'
  have hInner' : Deriv N sig (.conv Γ (app (lam (app (motive k T) x) body') r) (inst body' r) T) := by
    simpa [inst, hTc.subst] using hInner
  exact Deriv.convTrans (Deriv.convType hApp (motiveBeta H hTc hT hΓ (succTy H hΓ hx))) hInner'

end Elim

/-! ## The recursor of `Bool`, at the motive `\_ => Bool` -/

section ElimBool

variable (H : Prelude N sig k b)
include H

theorem bmotTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (lam (bool b) (bool b)) (pi 1 2 (bool b) (sort 1))) :=
  Deriv.lam (by decide) (boolTy H hΓ) (univTy H (wfBool H hΓ)) (boolTy H (wfBool H hΓ))

theorem bmotBeta {Γ : List Tm} {x : Tm} (hΓ : Deriv N sig (.wf Γ)) (hx : Deriv N sig (.ty Γ x (bool b))) :
    Deriv N sig (.conv Γ (app (lam (bool b) (bool b)) x) (bool b) (sort 1)) := by
  simpa [inst, subst] using Deriv.beta (l' := 1) (by decide) (boolTy H hΓ) (boolTy H (wfBool H hΓ)) hx

theorem bmotAppTy {Γ : List Tm} {x : Tm} (hΓ : Deriv N sig (.wf Γ)) (hx : Deriv N sig (.ty Γ x (bool b))) :
    Deriv N sig (.ty Γ (app (lam (bool b) (bool b)) x) (sort 1)) := by
  simpa [inst, subst] using Deriv.app (bmotTy H hΓ) hx

theorem elimBArgs {Γ : List Tm} {m0 m1 x : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm0 : Deriv N sig (.ty Γ m0 (bool b))) (hm1 : Deriv N sig (.ty Γ m1 (bool b)))
    (hx : Deriv N sig (.ty Γ x (bool b))) :
    Deriv N sig (.args Γ [] ([] ++ [lam (bool b) (bool b)] ++ [m0, m1] ++ [] ++ [x]) (Block.elimTele b [boolDecl] 0 boolDecl [1])) := by
  show Deriv N sig (.args Γ [] [lam (bool b) (bool b), m0, m1, x]
    [(pi 1 2 (bool b) (sort 1), 2), (app (var 0) (fls b), 1), (app (var 1) (tru b), 1), (bool b, 1)])
  have hP : Deriv N sig (.ty Γ (pi 1 2 (bool b) (sort 1)) (sort 2)) := by
    simpa [imax] using Deriv.piForm (boolTy H hΓ) (univTy H (wfBool H hΓ))
  refine Deriv.argsCons (l := 2) hP (bmotTy H hΓ) ?_
  refine Deriv.argsCons (l := 1) (A := app (var 0) (fls b)) (bmotAppTy H hΓ (flsTy H hΓ))
    (Deriv.conv hm0 (Deriv.convSymm (bmotBeta H hΓ (flsTy H hΓ)))) ?_
  refine Deriv.argsCons (l := 1) (A := app (var 1) (tru b)) (bmotAppTy H hΓ (truTy H hΓ))
    (Deriv.conv hm1 (Deriv.convSymm (bmotBeta H hΓ (truTy H hΓ)))) ?_
  exact Deriv.argsCons (l := 1) (boolTy H hΓ) hx (Deriv.argsNil hΓ)

theorem elimBTy {Γ : List Tm} {m0 m1 x : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm0 : Deriv N sig (.ty Γ m0 (bool b))) (hm1 : Deriv N sig (.ty Γ m1 (bool b)))
    (hx : Deriv N sig (.ty Γ x (bool b))) : Deriv N sig (.ty Γ (elimB b m0 m1 x) (bool b)) := by
  have h := Deriv.elim (i := 0) (ps := []) (Ps := [lam (bool b) (bool b)]) (Ms := [m0, m1]) (xs := []) H.bool rfl rfl rfl rfl rfl (elimBArgs H hΓ hm0 hm1 hx)
  exact Deriv.conv (by simpa [apps] using h) (bmotBeta H hΓ hx)

-- Rule [Data-Iota]
theorem iotaBool {Γ : List Tm} {m0 m1 : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm0 : Deriv N sig (.ty Γ m0 (bool b))) (hm1 : Deriv N sig (.ty Γ m1 (bool b))) :
    Deriv N sig (.conv Γ (elimB b m0 m1 (fls b)) m0 (bool b)) ∧
    Deriv N sig (.conv Γ (elimB b m0 m1 (tru b)) m1 (bool b)) := by
  have step : ∀ (c : Nat) (m : Tm) (C : Tm), C = glob (.ctor b 0 c) → boolDecl.ctors[c]? = some ⟨[], []⟩ →
      Deriv N sig (.ty Γ C (bool b)) → ([m0, m1][c]?).getD irr = m → Deriv N sig (.ty Γ m (bool b)) →
      Deriv N sig (.conv Γ (elimB b m0 m1 C) m (bool b)) := by
    intro c m C hC hc hCt hm hmt
    subst hC
    have h := Deriv.iota (i := 0) (ps := []) (Ps := [lam (bool b) (bool b)]) (Ms := [m0, m1]) (xs := []) (fs := []) (c := c)
      (C := ⟨[], []⟩) (ms := [1]) H.bool rfl hc rfl rfl rfl rfl
      (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ)
      (by simpa [apps] using elimBArgs H hΓ hm0 hm1 hCt)
    have h' : Deriv N sig (.conv Γ (elimB b m0 m1 (glob (.ctor b 0 c)))
        (cast (app (lam (bool b) (bool b)) (glob (.ctor b 0 c))) (app (lam (bool b) (bool b)) (glob (.ctor b 0 c))) irr m)
        (app (lam (bool b) (bool b)) (glob (.ctor b 0 c)))) := by
      simpa [apps, Decl.ihArgs, Block.offset, hm] using h
    have hA := bmotAppTy H hΓ hCt
    have hmt' := Deriv.conv hmt (Deriv.convSymm (bmotBeta H hΓ hCt))
    have hcr := Deriv.castRefl hA (Deriv.refl (by decide) (univTy H hΓ) hA) hmt'
    exact Deriv.convType (Deriv.convTrans h' hcr) (bmotBeta H hΓ hCt)
  exact ⟨step 0 m0 _ rfl rfl (flsTy H hΓ) rfl hm0, step 1 m1 _ rfl rfl (truTy H hΓ) rfl hm1⟩

end ElimBool

/-! ## Congruence -/

section Cong

variable (H : Prelude N sig k b)
include H

/-- A closed function respects conversion of its argument. -/
theorem appCong1 {Γ : List Tm} {f a a' A B : Tm} {l l' : Nat} (hBc : Closed B)
    (hf : Deriv N sig (.ty Γ f (pi l l' A B))) (h : Deriv N sig (.conv Γ a a' A)) :
    Deriv N sig (.conv Γ (app f a) (app f a') B) := by
  simpa [inst, hBc.subst] using Deriv.appCong (Deriv.convRefl hf) h

/-- `@Nat.Succ` respects conversion of its field. -/
theorem succCong {Γ : List Tm} {t t' : Tm} (hΓ : Deriv N sig (.wf Γ))
    (ht : Deriv N sig (.ty Γ t (nat k))) (ht' : Deriv N sig (.ty Γ t' (nat k)))
    (h : Deriv N sig (.conv Γ t t' (nat k))) : Deriv N sig (.conv Γ (succ k t) (succ k t') (nat k)) := by
  have h1 := wfNat H hΓ
  have hv0 : Deriv N sig (.ty (nat k :: Γ) (var 0) (nat k)) := by
    simpa [rename] using Deriv.var (i := 0) h1 rfl
  have hbody := succTy H h1 hv0
  have hS : Deriv N sig (.ty Γ (lam (nat k) (succ k (var 0))) (pi 1 1 (nat k) (nat k))) :=
    Deriv.lam (by decide) (natTy H hΓ) (natTy H h1) hbody
  have hb : ∀ {u : Tm}, Deriv N sig (.ty Γ u (nat k)) →
      Deriv N sig (.conv Γ (app (lam (nat k) (succ k (var 0))) u) (succ k u) (nat k)) := fun hu => by
    simpa [inst, subst, single] using Deriv.beta (l' := 1) (by decide) (natTy H hΓ) hbody hu
  exact Deriv.convTrans (Deriv.convSymm (hb ht)) (Deriv.convTrans (appCong1 H (closed_glob _) hS h) (hb ht'))

/-- `(\x => t) a` is `t[x := a]`, at a closed type. -/
theorem beta1 {Γ : List Tm} {A B t a : Tm} {l : Nat} (hBc : Closed B) (hA : Deriv N sig (.ty Γ A (sort l)))
    (ht : Deriv N sig (.ty (A :: Γ) t B)) (ha : Deriv N sig (.ty Γ a A)) :
    Deriv N sig (.conv Γ (app (lam A t) a) (inst t a) B) := by
  simpa [inst, hBc.subst] using Deriv.beta (l' := 1) (by decide) hA ht ha

/-- `(\x y => t) a c` is `t[x := a, y := c]`, at closed types, given the
body with `a` in place, `t'`. -/
theorem beta2 {Γ : List Tm} {A A' B t t' a c : Tm} (hA'c : Closed A') (hBc : Closed B)
    (hΓ : Deriv N sig (.wf Γ)) (hA : Deriv N sig (.ty Γ A (sort 1)))
    (hA' : ∀ {Δ : List Tm}, Deriv N sig (.wf Δ) → Deriv N sig (.ty Δ A' (sort 1)))
    (hB : ∀ {Δ : List Tm}, Deriv N sig (.wf Δ) → Deriv N sig (.ty Δ B (sort 1)))
    (ht : Deriv N sig (.ty (A' :: A :: Γ) t B)) (et : subst (upS (single a)) t = t')
    (ht' : Deriv N sig (.ty (A' :: Γ) t' B)) (ha : Deriv N sig (.ty Γ a A)) (hc : Deriv N sig (.ty Γ c A')) :
    Deriv N sig (.conv Γ (app (app (lam A (lam A' t)) a) c) (inst t' c) B) := by
  have w1 : Deriv N sig (.wf (A :: Γ)) := Deriv.wfCons hA
  have w2 : Deriv N sig (.wf (A' :: A :: Γ)) := Deriv.wfCons (hA' w1)
  have hinner : Deriv N sig (.ty (A :: Γ) (lam A' t) (pi 1 1 A' B)) :=
    Deriv.lam (by decide) (hA' w1) (hB w2) ht
  have hOuter : Deriv N sig (.conv Γ (app (lam A (lam A' t)) a) (lam A' t') (pi 1 1 A' B)) := by
    simpa [inst, subst, hA'c.subst, hBc.subst, et] using Deriv.beta (l' := 1) (by decide) hA hinner ha
  have hApp' : Deriv N sig (.conv Γ (app (app (lam A (lam A' t)) a) c) (app (lam A' t') c) B) := by
    simpa [inst, hBc.subst] using Deriv.appCong hOuter (Deriv.convRefl hc)
  exact Deriv.convTrans hApp' (beta1 H hBc (hA' hΓ) ht' hc)

end Cong

/-! ## The prelude's arithmetic

Each definition as `crates/kernel/src/prelude.rs` writes it, with the
globals it calls written out: `*` calls `+`, `-` calls `@Nat.pred`, and `<`
and `==` call `not`, `&&`, `@Nat.is_zero` and `@Nat.pred`. -/

section Defs

variable (k b : Nat)

abbrev natFn : Tm := pi 1 1 (nat k) (bool b)

/-- `@Nat.pred`: `\n => @Nat.elim (\_ => @Nat) @Nat.Zero (\k _ => k) n`. -/
def predTm : Tm := lam (nat k) (elimN k (motive k (nat k)) (zero k) (step (k := k) (nat k) (var 1)) (var 0))

/-- `+`: `\m n => @Nat.elim (\_ => @Nat) m (\_ r => @Nat.Succ.{ r }) n`. -/
def addTm : Tm :=
  lam (nat k) (lam (nat k) (elimN k (motive k (nat k)) (var 1) (step (k := k) (nat k) (succ k (var 0))) (var 0)))

/-- `-`: `\m n => @Nat.elim (\_ => @Nat) m (\_ r => @Nat.pred r) n`. -/
def subTm : Tm :=
  lam (nat k) (lam (nat k) (elimN k (motive k (nat k)) (var 1) (step (k := k) (nat k) (app (predTm k) (var 0))) (var 0)))

/-- `*`: `\m n => @Nat.elim (\_ => @Nat) @Nat.Zero (\_ r => r + m) n`. -/
def mulTm : Tm :=
  lam (nat k) (lam (nat k)
    (elimN k (motive k (nat k)) (zero k) (step (k := k) (nat k) (app (app (addTm k) (var 0)) (var 3))) (var 0)))

/-- `@Nat.is_zero`: `\n => @Nat.elim (\_ => Bool) true (\_ _ => false) n`. -/
def isZeroTm : Tm := lam (nat k) (elimN k (motive k (bool b)) (tru b) (step (k := k) (bool b) (fls b)) (var 0))

/-- `not`: `\b => Bool.elim (\_ => Bool) true false b`. -/
def notTm : Tm := lam (bool b) (elimB b (tru b) (fls b) (var 0))

/-- `&&`: `\a b => Bool.elim (\_ => Bool) false b a`. -/
def andTm : Tm := lam (bool b) (lam (bool b) (elimB b (fls b) (var 0) (var 1)))

/-- The method `<` and `==` share: `\_ r n => not (@Nat.is_zero n) && r (@Nat.pred n)`. -/
def cmpStep : Tm :=
  step (k := k) (natFn k b) (lam (nat k)
    (app (app (andTm b) (app (notTm b) (app (isZeroTm k b) (var 0)))) (app (var 1) (app (predTm k) (var 0)))))

/-- `<`: `\m => @Nat.elim (\_ => @Nat -> Bool) (\n => not (@Nat.is_zero n)) (cmpStep) m`. -/
def ltTm : Tm :=
  lam (nat k) (elimN k (motive k (natFn k b)) (lam (nat k) (app (notTm b) (app (isZeroTm k b) (var 0))))
    (cmpStep k b) (var 0))

/-- `==`: `\m => @Nat.elim (\_ => @Nat -> Bool) @Nat.is_zero (cmpStep) m`. -/
def eqTm : Tm := lam (nat k) (elimN k (motive k (natFn k b)) (isZeroTm k b) (cmpStep k b) (var 0))

end Defs

theorem closed_predTm : Closed (predTm k) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_addTm : Closed (addTm k) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_subTm : Closed (subTm k) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_mulTm : Closed (mulTm k) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_isZeroTm : Closed (isZeroTm k b) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_notTm : Closed (notTm b) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_andTm : Closed (andTm b) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_natFn : Closed (natFn k b) := ⟨fun _ => rfl, fun _ => rfl⟩
theorem closed_cmpStep : Closed (cmpStep k b) := ⟨fun _ => rfl, fun _ => rfl⟩

section Arith

variable (H : Prelude N sig k b)
include H

theorem natFnTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) : Deriv N sig (.ty Γ (natFn k b) (sort 1)) := by
  simpa [imax] using Deriv.piForm (natTy H hΓ) (boolTy H (wfNat H hΓ))

theorem var0Ty {Γ : List Tm} {A : Tm} (hAc : Closed A) (hΓ : Deriv N sig (.wf (A :: Γ))) :
    Deriv N sig (.ty (A :: Γ) (var 0) A) := by
  simpa [hAc.rename] using Deriv.var (i := 0) hΓ rfl

theorem var1Ty {Γ : List Tm} {A A' : Tm} (hAc : Closed A) (hΓ : Deriv N sig (.wf (A' :: A :: Γ))) :
    Deriv N sig (.ty (A' :: A :: Γ) (var 1) A) := by
  simpa [hAc.rename] using Deriv.var (i := 1) hΓ rfl

/-! ### `@Nat.pred` -/

theorem predStepTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (step (k := k) (nat k) (var 1)) (stepTy (k := k) (nat k))) :=
  stepTyOf H (closed_glob _) (natTy H) hΓ (stepVars H (closed_glob _) (natTy H) hΓ).1

theorem predElim {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) :
    Deriv N sig (.conv Γ (elimN k (motive k (nat k)) (zero k) (step (k := k) (nat k) (var 1)) (num k a))
      (num k (a - 1)) (nat k)) := by
  cases a with
  | zero => exact iotaZero H (closed_glob _) (natTy H) hΓ (zeroTy H hΓ) (predStepTy H hΓ)
  | succ a =>
    have h1 := iotaSucc H (closed_glob _) (natTy H) hΓ (zeroTy H hΓ) (predStepTy H hΓ) (numTy H hΓ a)
      (closed_num k a)
    have hv := stepVar H (closed_glob _) (natTy H) a hΓ
    have h2 := stepBeta H (closed_glob _) (natTy H) (body := var 1) (body' := num k a)
      hΓ (stepVars H (closed_glob _) (natTy H) hΓ).1 (by simp [subst, upS, single, shift])
      (numTy H hΓ a) (closed_num k a) (numTy H hv.1 a)
      (elimTy H (closed_glob _) (natTy H) hΓ (zeroTy H hΓ) (predStepTy H hΓ) (numTy H hΓ a))
    simpa [num, inst] using Deriv.convTrans h1 h2

theorem predTmTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (predTm k) (pi 1 1 (nat k) (nat k))) := by
  have w := wfNat H hΓ
  exact Deriv.lam (by decide) (natTy H hΓ) (natTy H w)
    (elimTy H (closed_glob _) (natTy H) w (zeroTy H w) (predStepTy H w) (var0Ty H (closed_glob _) w))

-- Rule [Nat-Literal]: `@Nat.pred` of a numeral
theorem pred_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) :
    Deriv N sig (.conv Γ (app (predTm k) (num k a)) (num k (a - 1)) (nat k)) := by
  have w := wfNat H hΓ
  have h := beta1 H (closed_glob _) (natTy H hΓ)
    (elimTy H (closed_glob _) (natTy H) w (zeroTy H w) (predStepTy H w) (var0Ty H (closed_glob _) w))
    (numTy H hΓ a)
  exact Deriv.convTrans h (predElim H hΓ a)

/-! ### `+` -/

theorem addStepTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (step (k := k) (nat k) (succ k (var 0))) (stepTy (k := k) (nat k))) :=
  stepTyOf H (closed_glob _) (natTy H) hΓ
    (succTy H (stepCtxWf H (closed_glob _) (natTy H) hΓ) (stepVars H (closed_glob _) (natTy H) hΓ).2)

theorem addElim {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) : (n : Nat) →
    Deriv N sig (.conv Γ (elimN k (motive k (nat k)) (num k a) (step (k := k) (nat k) (succ k (var 0))) (num k n))
      (num k (a + n)) (nat k))
  | 0 => iotaZero H (closed_glob _) (natTy H) hΓ (numTy H hΓ a) (addStepTy H hΓ)
  | n + 1 => by
    have h1 := iotaSucc H (closed_glob _) (natTy H) hΓ (numTy H hΓ a) (addStepTy H hΓ) (numTy H hΓ n)
      (closed_num k n)
    have hv := stepVar H (closed_glob _) (natTy H) n hΓ
    have hr := elimTy H (closed_glob _) (natTy H) hΓ (numTy H hΓ a) (addStepTy H hΓ) (numTy H hΓ n)
    have h2 := stepBeta H (closed_glob _) (natTy H) (body := succ k (var 0)) (body' := succ k (var 0))
      hΓ (succTy H (stepCtxWf H (closed_glob _) (natTy H) hΓ) (stepVars H (closed_glob _) (natTy H) hΓ).2)
      (by simp [subst, upS]) (numTy H hΓ n) (closed_num k n) (succTy H hv.1 hv.2) hr
    have h3 := succCong H hΓ hr (numTy H hΓ (a + n)) (addElim hΓ a n)
    exact Deriv.convTrans h1 (Deriv.convTrans (by simpa [inst, subst, single] using h2) h3)

theorem addBodyTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty (nat k :: nat k :: Γ)
      (elimN k (motive k (nat k)) (var 1) (step (k := k) (nat k) (succ k (var 0))) (var 0)) (nat k)) := by
  have w2 := wfNat H (wfNat H hΓ)
  exact elimTy H (closed_glob _) (natTy H) w2 (var1Ty H (closed_glob _) w2) (addStepTy H w2)
    (var0Ty H (closed_glob _) w2)

theorem addTmTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (addTm k) (pi 1 1 (nat k) (pi 1 1 (nat k) (nat k)))) := by
  have w1 := wfNat H hΓ
  have hinner := Deriv.lam (l := 1) (l' := 1) (by decide) (natTy H w1) (natTy H (wfNat H w1)) (addBodyTy H hΓ)
  exact Deriv.lam (by decide) (natTy H hΓ) (by simpa [imax] using Deriv.piForm (natTy H w1) (natTy H (wfNat H w1)))
    hinner

-- Rule [Nat-Literal]: `+` of two numerals
theorem add_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a n : Nat) :
    Deriv N sig (.conv Γ (app (app (addTm k) (num k a)) (num k n)) (num k (a + n)) (nat k)) := by
  have w1 := wfNat H hΓ
  have h := beta2 H (closed_glob _) (closed_glob _) hΓ (natTy H hΓ) (natTy H) (natTy H) (addBodyTy H hΓ)
    (t' := elimN k (motive k (nat k)) (num k a) (step (k := k) (nat k) (succ k (var 0))) (var 0))
    (by simp [elimN, apps, subst, upS, single, shift]) (elimTy H (closed_glob _) (natTy H) w1 (numTy H w1 a) (addStepTy H w1)
      (var0Ty H (closed_glob _) w1)) (numTy H hΓ a) (numTy H hΓ n)
  exact Deriv.convTrans (by simpa [addTm, inst, subst, upS, single, shift, rename, up, apps] using h) (addElim H hΓ a n)

/-! ### `-` -/

theorem subStepTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (step (k := k) (nat k) (app (predTm k) (var 0))) (stepTy (k := k) (nat k))) := by
  have w := stepCtxWf H (closed_glob _) (natTy H) hΓ
  exact stepTyOf H (closed_glob _) (natTy H) hΓ
    (by simpa [inst, subst] using Deriv.app (predTmTy H w) (stepVars H (closed_glob _) (natTy H) hΓ).2)

theorem subElim {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) : (n : Nat) →
    Deriv N sig (.conv Γ (elimN k (motive k (nat k)) (num k a) (step (k := k) (nat k) (app (predTm k) (var 0)))
      (num k n)) (num k (a - n)) (nat k))
  | 0 => iotaZero H (closed_glob _) (natTy H) hΓ (numTy H hΓ a) (subStepTy H hΓ)
  | n + 1 => by
    have h1 := iotaSucc H (closed_glob _) (natTy H) hΓ (numTy H hΓ a) (subStepTy H hΓ) (numTy H hΓ n)
      (closed_num k n)
    have hv := stepVar H (closed_glob _) (natTy H) n hΓ
    have hr := elimTy H (closed_glob _) (natTy H) hΓ (numTy H hΓ a) (subStepTy H hΓ) (numTy H hΓ n)
    have hw := stepCtxWf H (closed_glob _) (natTy H) hΓ
    have h2 := stepBeta H (closed_glob _) (natTy H) (body := app (predTm k) (var 0))
      (body' := app (predTm k) (var 0)) hΓ
      (by simpa [inst, subst] using Deriv.app (predTmTy H hw) (stepVars H (closed_glob _) (natTy H) hΓ).2)
      (by simp [subst, upS, (closed_predTm (k := k)).subst]) (numTy H hΓ n) (closed_num k n)
      (by simpa [inst, subst] using Deriv.app (predTmTy H hv.1) hv.2) hr
    have h3 := appCong1 H (closed_glob _) (predTmTy H hΓ) (subElim hΓ a n)
    have h4 := pred_num H hΓ (a - n)
    have e : a - n - 1 = a - (n + 1) := by omega
    rw [e] at h4
    exact Deriv.convTrans h1 (Deriv.convTrans (by simpa [inst, subst, single, (closed_predTm (k := k)).subst] using h2)
      (Deriv.convTrans h3 h4))

-- Rule [Nat-Literal]: `-` of two numerals, which stops at `0`
theorem sub_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a n : Nat) :
    Deriv N sig (.conv Γ (app (app (subTm k) (num k a)) (num k n)) (num k (a - n)) (nat k)) := by
  have w1 := wfNat H hΓ
  have w2 := wfNat H w1
  have h := beta2 H (closed_glob _) (closed_glob _) hΓ (natTy H hΓ) (natTy H) (natTy H)
    (elimTy H (closed_glob _) (natTy H) w2 (var1Ty H (closed_glob _) w2) (subStepTy H w2) (var0Ty H (closed_glob _) w2))
    (t' := elimN k (motive k (nat k)) (num k a) (step (k := k) (nat k) (app (predTm k) (var 0))) (var 0))
    (by simp [elimN, apps, subst, upS, single, shift, (closed_predTm (k := k)).subst])
    (elimTy H (closed_glob _) (natTy H) w1 (numTy H w1 a) (subStepTy H w1) (var0Ty H (closed_glob _) w1))
    (numTy H hΓ a) (numTy H hΓ n)
  exact Deriv.convTrans
    (by simpa [subTm, inst, subst, upS, single, shift, apps, (closed_predTm (k := k)).subst] using h)
    (subElim H hΓ a n)

/-! ### `*` -/

theorem mulBodyTy {Γ : List Tm} {m : Tm} (hΓ : Deriv N sig (.wf Γ))
    (hm : Deriv N sig (.ty (app (motive k (nat k)) (var 0) :: nat k :: Γ) m (nat k))) :
    Deriv N sig (.ty Γ (step (k := k) (nat k) (app (app (addTm k) (var 0)) m)) (stepTy (k := k) (nat k))) := by
  have w := stepCtxWf H (closed_glob _) (natTy H) hΓ
  have h1 : Deriv N sig (.ty (app (motive k (nat k)) (var 0) :: nat k :: Γ) (app (addTm k) (var 0))
      (pi 1 1 (nat k) (nat k))) := by
    simpa [inst, subst] using Deriv.app (addTmTy H w) (stepVars H (closed_glob _) (natTy H) hΓ).2
  exact stepTyOf H (closed_glob _) (natTy H) hΓ (by simpa [inst, subst] using Deriv.app h1 hm)

theorem mulStepTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) :
    Deriv N sig (.ty Γ (step (k := k) (nat k) (app (app (addTm k) (var 0)) (num k a))) (stepTy (k := k) (nat k))) :=
  mulBodyTy H hΓ (numTy H (stepCtxWf H (closed_glob _) (natTy H) hΓ) a)

theorem mulElim {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) : (n : Nat) →
    Deriv N sig (.conv Γ (elimN k (motive k (nat k)) (zero k)
      (step (k := k) (nat k) (app (app (addTm k) (var 0)) (num k a))) (num k n)) (num k (a * n)) (nat k))
  | 0 => by simpa [num] using iotaZero H (closed_glob _) (natTy H) hΓ (zeroTy H hΓ) (mulStepTy H hΓ a)
  | n + 1 => by
    have h1 := iotaSucc H (closed_glob _) (natTy H) hΓ (zeroTy H hΓ) (mulStepTy H hΓ a) (numTy H hΓ n)
      (closed_num k n)
    have hv := stepVar H (closed_glob _) (natTy H) n hΓ
    have hr := elimTy H (closed_glob _) (natTy H) hΓ (zeroTy H hΓ) (mulStepTy H hΓ a) (numTy H hΓ n)
    have hw := stepCtxWf H (closed_glob _) (natTy H) hΓ
    have hb : ∀ {Δ : List Tm} {r : Tm}, Deriv N sig (.wf Δ) → Deriv N sig (.ty Δ r (nat k)) →
        Deriv N sig (.ty Δ (app (app (addTm k) r) (num k a)) (nat k)) := fun {Δ r} hΔ hr => by
      have h : Deriv N sig (.ty Δ (app (addTm k) r) (pi 1 1 (nat k) (nat k))) := by
        simpa [inst, subst] using Deriv.app (addTmTy H hΔ) hr
      simpa [inst, subst] using Deriv.app h (numTy H hΔ a)
    have h2 := stepBeta H (closed_glob _) (natTy H) (body := app (app (addTm k) (var 0)) (num k a))
      (body' := app (app (addTm k) (var 0)) (num k a)) hΓ
      (hb hw (stepVars H (closed_glob _) (natTy H) hΓ).2)
      (by simp [subst, upS, (closed_addTm (k := k)).subst]) (numTy H hΓ n) (closed_num k n)
      (hb hv.1 hv.2) hr
    have hpi : Closed (pi 1 1 (nat k) (nat k)) := ⟨fun _ => rfl, fun _ => rfl⟩
    have h3 := Deriv.appCong (appCong1 H hpi (addTmTy H hΓ) (mulElim hΓ a n)) (Deriv.convRefl (numTy H hΓ a))
    have h4 := add_num H hΓ (a * n) a
    exact Deriv.convTrans h1 (Deriv.convTrans
      (by simpa [inst, subst, single, (closed_addTm (k := k)).subst] using h2)
      (Deriv.convTrans (by simpa [inst, subst] using h3) h4))

-- Rule [Nat-Literal]: `*` of two numerals
theorem mul_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a n : Nat) :
    Deriv N sig (.conv Γ (app (app (mulTm k) (num k a)) (num k n)) (num k (a * n)) (nat k)) := by
  have w1 := wfNat H hΓ
  have w2 := wfNat H w1
  have hw := stepCtxWf H (closed_glob _) (natTy H) w2
  have hv3 : Deriv N sig (.ty (app (motive k (nat k)) (var 0) :: nat k :: nat k :: nat k :: Γ) (var 3) (nat k)) := by
    simpa [rename] using Deriv.var (i := 3) hw rfl
  have h := beta2 H (closed_glob _) (closed_glob _) hΓ (natTy H hΓ) (natTy H) (natTy H)
    (elimTy H (closed_glob _) (natTy H) w2 (zeroTy H w2) (mulBodyTy H w2 hv3) (var0Ty H (closed_glob _) w2))
    (t' := elimN k (motive k (nat k)) (zero k) (step (k := k) (nat k) (app (app (addTm k) (var 0)) (num k a))) (var 0))
    (by simp [elimN, apps, subst, upS, single, shift, (closed_addTm (k := k)).subst])
    (elimTy H (closed_glob _) (natTy H) w1 (zeroTy H w1) (mulStepTy H w1 a) (var0Ty H (closed_glob _) w1))
    (numTy H hΓ a) (numTy H hΓ n)
  exact Deriv.convTrans
    (by simpa [mulTm, inst, subst, upS, single, shift, apps, (closed_addTm (k := k)).subst] using h)
    (mulElim H hΓ a n)

/-! ### `@Nat.is_zero` -/

theorem isZeroStepTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (step (k := k) (bool b) (fls b)) (stepTy (k := k) (bool b))) :=
  stepTyOf H (closed_glob _) (boolTy H) hΓ (flsTy H (stepCtxWf H (closed_glob _) (boolTy H) hΓ))

theorem isZeroElim {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) :
    Deriv N sig (.conv Γ (elimN k (motive k (bool b)) (tru b) (step (k := k) (bool b) (fls b)) (num k a))
      (ofBool b (a == 0)) (bool b)) := by
  cases a with
  | zero => simpa [num, ofBool] using iotaZero H (closed_glob _) (boolTy H) hΓ (truTy H hΓ) (isZeroStepTy H hΓ)
  | succ a =>
    have h1 := iotaSucc H (closed_glob _) (boolTy H) hΓ (truTy H hΓ) (isZeroStepTy H hΓ) (numTy H hΓ a)
      (closed_num k a)
    have hv := stepVar H (closed_glob _) (boolTy H) a hΓ
    have h2 := stepBeta H (closed_glob _) (boolTy H) (body := fls b) (body' := fls b) hΓ
      (flsTy H (stepCtxWf H (closed_glob _) (boolTy H) hΓ)) rfl (numTy H hΓ a) (closed_num k a) (flsTy H hv.1)
      (elimTy H (closed_glob _) (boolTy H) hΓ (truTy H hΓ) (isZeroStepTy H hΓ) (numTy H hΓ a))
    simpa [num, ofBool, inst, subst] using Deriv.convTrans h1 h2

theorem isZeroTmTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (isZeroTm k b) (pi 1 1 (nat k) (bool b))) := by
  have w := wfNat H hΓ
  exact Deriv.lam (by decide) (natTy H hΓ) (boolTy H w)
    (elimTy H (closed_glob _) (boolTy H) w (truTy H w) (isZeroStepTy H w) (var0Ty H (closed_glob _) w))

-- Rule [Nat-Literal]: `@Nat.is_zero` of a numeral
theorem isZero_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a : Nat) :
    Deriv N sig (.conv Γ (app (isZeroTm k b) (num k a)) (ofBool b (a == 0)) (bool b)) := by
  have w := wfNat H hΓ
  have h := beta1 H (closed_glob _) (natTy H hΓ)
    (elimTy H (closed_glob _) (boolTy H) w (truTy H w) (isZeroStepTy H w) (var0Ty H (closed_glob _) w))
    (numTy H hΓ a)
  exact Deriv.convTrans h (isZeroElim H hΓ a)

/-! ### `not` and `&&` -/

theorem notTmTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (notTm b) (pi 1 1 (bool b) (bool b))) := by
  have w := wfBool H hΓ
  exact Deriv.lam (by decide) (boolTy H hΓ) (boolTy H w)
    (elimBTy H w (truTy H w) (flsTy H w) (var0Ty H (closed_glob _) w))

theorem not_ofBool {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (x : Bool) :
    Deriv N sig (.conv Γ (app (notTm b) (ofBool b x)) (ofBool b (!x)) (bool b)) := by
  have w := wfBool H hΓ
  have h := beta1 H (closed_glob _) (boolTy H hΓ)
    (elimBTy H w (truTy H w) (flsTy H w) (var0Ty H (closed_glob _) w)) (ofBoolTy H hΓ x)
  have hi := iotaBool H hΓ (truTy H hΓ) (flsTy H hΓ)
  cases x
  · exact Deriv.convTrans (by simpa [notTm, inst, subst, single, ofBool, elimB, apps] using h) hi.1
  · exact Deriv.convTrans (by simpa [notTm, inst, subst, single, ofBool, elimB, apps] using h) hi.2

theorem andBodyTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty (bool b :: bool b :: Γ) (elimB b (fls b) (var 0) (var 1)) (bool b)) := by
  have w2 := wfBool H (wfBool H hΓ)
  exact elimBTy H w2 (flsTy H w2) (var0Ty H (closed_glob _) w2) (var1Ty H (closed_glob _) w2)

theorem andTmTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (andTm b) (pi 1 1 (bool b) (pi 1 1 (bool b) (bool b)))) := by
  have w1 := wfBool H hΓ
  have hinner := Deriv.lam (l := 1) (l' := 1) (by decide) (boolTy H w1) (boolTy H (wfBool H w1)) (andBodyTy H hΓ)
  exact Deriv.lam (by decide) (boolTy H hΓ)
    (by simpa [imax] using Deriv.piForm (boolTy H w1) (boolTy H (wfBool H w1))) hinner

/-- `x && c` is `false` when `x` is, and `c` when `x` is `true`. -/
theorem and_ofBool {Γ : List Tm} {c : Tm} (hΓ : Deriv N sig (.wf Γ)) (x : Bool)
    (hc : Deriv N sig (.ty Γ c (bool b))) :
    Deriv N sig (.conv Γ (app (app (andTm b) (ofBool b x)) c) (if x then c else fls b) (bool b)) := by
  have w1 := wfBool H hΓ
  have h := beta2 H (closed_glob _) (closed_glob _) hΓ (boolTy H hΓ) (boolTy H) (boolTy H) (andBodyTy H hΓ)
    (t' := elimB b (fls b) (var 0) (ofBool b x)) (by simp [elimB, apps, subst, upS, single, shift])
    (elimBTy H w1 (flsTy H w1) (var0Ty H (closed_glob _) w1) (ofBoolTy H w1 x)) (ofBoolTy H hΓ x) hc
  have hi := iotaBool H hΓ (flsTy H hΓ) hc
  cases x
  · exact Deriv.convTrans (by simpa [andTm, inst, subst, single, ofBool, apps] using h) hi.1
  · exact Deriv.convTrans (by simpa [andTm, inst, subst, single, ofBool, apps] using h) hi.2

/-- `not (@Nat.is_zero n)` for a numeral `n`. -/
theorem notIsZero_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (c : Nat) :
    Deriv N sig (.conv Γ (app (notTm b) (app (isZeroTm k b) (num k c))) (ofBool b (!(c == 0))) (bool b)) :=
  Deriv.convTrans (appCong1 H (closed_glob _) (notTmTy H hΓ) (isZero_num H hΓ c)) (not_ofBool H hΓ _)

/-! ### `<` and `==` -/

/-- The body of the method `<` and `==` share, in a context whose variable
`r` (number 1 under the binder) is a function `@Nat -> Bool`. -/
abbrev cmpBody : Tm :=
  lam (nat k) (app (app (andTm b) (app (notTm b) (app (isZeroTm k b) (var 0)))) (app (var 1) (app (predTm k) (var 0))))

/-- The body under its binder `n`, with any function `f : @Nat -> Bool` for `r`. -/
theorem cmpInnerTy {Δ : List Tm} {f : Tm} (w : Deriv N sig (.wf (nat k :: Δ)))
    (hf : Deriv N sig (.ty (nat k :: Δ) f (natFn k b))) :
    Deriv N sig (.ty (nat k :: Δ)
      (app (app (andTm b) (app (notTm b) (app (isZeroTm k b) (var 0)))) (app f (app (predTm k) (var 0))))
      (bool b)) := by
  have hv0 := var0Ty H (closed_glob _) w
  have hX : Deriv N sig (.ty (nat k :: Δ) (app (notTm b) (app (isZeroTm k b) (var 0))) (bool b)) := by
    have h : Deriv N sig (.ty (nat k :: Δ) (app (isZeroTm k b) (var 0)) (bool b)) := by
      simpa [inst, subst] using Deriv.app (isZeroTmTy H w) hv0
    simpa [inst, subst] using Deriv.app (notTmTy H w) h
  have hY : Deriv N sig (.ty (nat k :: Δ) (app f (app (predTm k) (var 0))) (bool b)) := by
    have h : Deriv N sig (.ty (nat k :: Δ) (app (predTm k) (var 0)) (nat k)) := by
      simpa [inst, subst] using Deriv.app (predTmTy H w) hv0
    simpa [inst, subst] using Deriv.app hf h
  have hA : Deriv N sig (.ty (nat k :: Δ) (app (andTm b) (app (notTm b) (app (isZeroTm k b) (var 0))))
      (pi 1 1 (bool b) (bool b))) := by
    simpa [inst, subst] using Deriv.app (andTmTy H w) hX
  simpa [inst, subst] using Deriv.app hA hY

theorem cmpBodyTy {Δ : List Tm} {R : Tm} (hΔ : Deriv N sig (.wf (R :: Δ)))
    (hv1 : Deriv N sig (.ty (nat k :: R :: Δ) (var 1) (natFn k b))) :
    Deriv N sig (.ty (R :: Δ) (cmpBody (k := k) (b := b)) (natFn k b)) :=
  Deriv.lam (by decide) (natTy H hΔ) (boolTy H (wfNat H hΔ)) (cmpInnerTy H (wfNat H hΔ) hv1)

theorem cmpStepTy {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    Deriv N sig (.ty Γ (cmpStep k b) (stepTy (k := k) (natFn k b))) := by
  have w2 := stepCtxWf H (closed_natFn (k := k) (b := b)) (natFnTy H) hΓ
  have w3 := wfNat H w2
  have hv2 : Deriv N sig (.ty (nat k :: app (motive k (natFn k b)) (var 0) :: nat k :: Γ) (var 2) (nat k)) := by
    simpa [rename] using Deriv.var (i := 2) w3 rfl
  have hv1 : Deriv N sig (.ty (nat k :: app (motive k (natFn k b)) (var 0) :: nat k :: Γ) (var 1)
      (app (motive k (natFn k b)) (var 2))) := by
    simpa [rename] using Deriv.var (i := 1) w3 rfl
  exact stepTyOf H (closed_natFn (k := k) (b := b)) (natFnTy H) hΓ
    (cmpBodyTy H w2 (toT H (closed_natFn (k := k) (b := b)) (natFnTy H) w3 hv2 hv1))

theorem closed_elimN {P m0 m1 x : Tm} (hP : Closed P) (h0 : Closed m0) (h1 : Closed m1) (hx : Closed x) :
    Closed (elimN k P m0 m1 x) :=
  closed_app (closed_app (closed_app (closed_app (closed_glob _) hP) h0) h1) hx

/-- The recursion `<` and `==` share, from any base case `m0`: on numerals
it computes `f`, given that `f` steps as both comparisons do. -/
theorem cmpElim {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) {m0 : Tm} (hm0c : Closed m0)
    (hm0 : ∀ {Δ : List Tm}, Deriv N sig (.wf Δ) → Deriv N sig (.ty Δ m0 (natFn k b))) (f : Nat → Nat → Bool)
    (h0 : ∀ c, Deriv N sig (.conv Γ (app m0 (num k c)) (ofBool b (f 0 c)) (bool b)))
    (hS0 : ∀ a, f (a + 1) 0 = false) (hSS : ∀ a c, f (a + 1) (c + 1) = f a c) :
    (a c : Nat) → Deriv N sig (.conv Γ (app (elimN k (motive k (natFn k b)) m0 (cmpStep k b) (num k a)) (num k c))
      (ofBool b (f a c)) (bool b))
  | 0, c => by
    have h := iotaZero H (closed_natFn (k := k) (b := b)) (natFnTy H) hΓ (hm0 hΓ) (cmpStepTy H hΓ)
    have h' := Deriv.appCong h (Deriv.convRefl (numTy H hΓ c))
    exact Deriv.convTrans (by simpa [num, inst, subst] using h') (h0 c)
  | a + 1, c => by
    have hc := closed_natFn (k := k) (b := b)
    have h1 := iotaSucc H hc (natFnTy H) hΓ (hm0 hΓ) (cmpStepTy H hΓ) (numTy H hΓ a) (closed_num k a)
    have hrΔ : ∀ {Δ : List Tm}, Deriv N sig (.wf Δ) →
        Deriv N sig (.ty Δ (elimN k (motive k (natFn k b)) m0 (cmpStep k b) (num k a)) (natFn k b)) :=
      fun hΔ => elimTy H hc (natFnTy H) hΔ (hm0 hΔ) (cmpStepTy H hΔ) (numTy H hΔ a)
    have hrc : Closed (elimN k (motive k (natFn k b)) m0 (cmpStep k b) (num k a)) :=
      closed_elimN H (motive_closed H hc (natFnTy H)) hm0c closed_cmpStep (closed_num k a)
    have hv := stepVar H hc (natFnTy H) a hΓ
    have w2 := stepCtxWf H hc (natFnTy H) hΓ
    have w3 := wfNat H w2
    have hv2 : Deriv N sig (.ty (nat k :: app (motive k (natFn k b)) (var 0) :: nat k :: Γ) (var 2) (nat k)) := by
      simpa [rename] using Deriv.var (i := 2) w3 rfl
    have hv1 : Deriv N sig (.ty (nat k :: app (motive k (natFn k b)) (var 0) :: nat k :: Γ) (var 1)
        (app (motive k (natFn k b)) (var 2))) := by
      simpa [rename] using Deriv.var (i := 1) w3 rfl
    have w3' := wfNat H hv.1
    have hv1' : Deriv N sig (.ty (nat k :: app (motive k (natFn k b)) (num k a) :: Γ) (var 1)
        (app (motive k (natFn k b)) (num k a))) := by
      simpa [rename] using Deriv.var (i := 1) w3' rfl
    have h2 := stepBeta H hc (natFnTy H) (body := cmpBody (k := k) (b := b)) (body' := cmpBody (k := k) (b := b)) hΓ
      (cmpBodyTy H w2 (toT H hc (natFnTy H) w3 hv2 hv1)) (by simp [subst, upS, shift, rename, (closed_andTm (b := b)).subst, (closed_notTm (b := b)).subst, (closed_isZeroTm (k := k) (b := b)).subst, (closed_predTm (k := k)).subst])
      (numTy H hΓ a) (closed_num k a)
      (cmpBodyTy H hv.1 (toT H hc (natFnTy H) w3' (numTy H w3' a) hv1')) (hrΔ hΓ)
    have ei : inst (cmpBody (k := k) (b := b)) (elimN k (motive k (natFn k b)) m0 (cmpStep k b) (num k a)) =
        lam (nat k) (app (app (andTm b) (app (notTm b) (app (isZeroTm k b) (var 0))))
          (app (elimN k (motive k (natFn k b)) m0 (cmpStep k b) (num k a)) (app (predTm k) (var 0)))) := by
      simp only [inst, subst, upS, single, shift, hrc.rename, (closed_andTm (b := b)).subst,
        (closed_notTm (b := b)).subst, (closed_isZeroTm (k := k) (b := b)).subst, (closed_predTm (k := k)).subst]
    have hstep := Deriv.appCong (Deriv.convTrans h1 h2) (Deriv.convRefl (numTy H hΓ c))
    rw [ei] at hstep
    have w1 := wfNat H hΓ
    have hbeta := beta1 H (closed_glob _) (natTy H hΓ) (cmpInnerTy H w1 (hrΔ w1)) (numTy H hΓ c)
    have hl := Deriv.convTrans (by simpa [num, inst, subst] using hstep) hbeta
    have hY : Deriv N sig (.ty Γ (app (elimN k (motive k (natFn k b)) m0 (cmpStep k b) (num k a))
        (app (predTm k) (num k c))) (bool b)) := by
      have h : Deriv N sig (.ty Γ (app (predTm k) (num k c)) (nat k)) := by
        simpa [inst, subst] using Deriv.app (predTmTy H hΓ) (numTy H hΓ c)
      simpa [inst, subst] using Deriv.app (hrΔ hΓ) h
    have hX := notIsZero_num H hΓ c
    have hand := Deriv.appCong (appCong1 H ⟨fun _ => rfl, fun _ => rfl⟩ (andTmTy H hΓ) hX) (Deriv.convRefl hY)
    have hl' := Deriv.convTrans (by simpa [inst, subst, single, hrc.subst, (closed_andTm (b := b)).subst,
      (closed_notTm (b := b)).subst, (closed_isZeroTm (k := k) (b := b)).subst, (closed_predTm (k := k)).subst]
      using hl) (by simpa [inst, subst] using hand)
    have hv := and_ofBool H hΓ (!(c == 0)) hY
    cases c with
    | zero => simpa [num, hS0, ofBool] using Deriv.convTrans hl' hv
    | succ c =>
      have hp := appCong1 H (closed_glob _) (hrΔ hΓ) (pred_num H hΓ (c + 1))
      have ih := cmpElim hΓ hm0c hm0 f h0 hS0 hSS a c
      simpa [num, hSS] using Deriv.convTrans hl' (Deriv.convTrans (by simpa using hv) (Deriv.convTrans hp ih))

-- Rule [Nat-Literal]: `<` of two numerals
theorem lt_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a c : Nat) :
    Deriv N sig (.conv Γ (app (app (ltTm k b) (num k a)) (num k c)) (ofBool b (decide (a < c))) (bool b)) := by
  have hm0 : ∀ {Δ : List Tm}, Deriv N sig (.wf Δ) →
      Deriv N sig (.ty Δ (lam (nat k) (app (notTm b) (app (isZeroTm k b) (var 0)))) (natFn k b)) := fun {Δ} hΔ => by
    have w := wfNat H hΔ
    have h : Deriv N sig (.ty (nat k :: Δ) (app (isZeroTm k b) (var 0)) (bool b)) := by
      simpa [inst, subst] using Deriv.app (isZeroTmTy H w) (var0Ty H (closed_glob _) w)
    exact Deriv.lam (by decide) (natTy H hΔ) (boolTy H w) (by simpa [inst, subst] using Deriv.app (notTmTy H w) h)
  have h0 : ∀ c, Deriv N sig (.conv Γ (app (lam (nat k) (app (notTm b) (app (isZeroTm k b) (var 0)))) (num k c))
      (ofBool b (decide (0 < c))) (bool b)) := fun c => by
    have w := wfNat H hΓ
    have h : Deriv N sig (.ty (nat k :: Γ) (app (isZeroTm k b) (var 0)) (bool b)) := by
      simpa [inst, subst] using Deriv.app (isZeroTmTy H w) (var0Ty H (closed_glob _) w)
    have hb := beta1 H (closed_glob _) (natTy H hΓ) (by simpa [inst, subst] using Deriv.app (notTmTy H w) h)
      (numTy H hΓ c)
    have e : (!(c == 0)) = decide (0 < c) := by cases c <;> simp
    rw [← e]
    exact Deriv.convTrans (by simpa [inst, subst, single, (closed_notTm (b := b)).subst,
      (closed_isZeroTm (k := k) (b := b)).subst] using hb) (notIsZero_num H hΓ c)
  have hE := cmpElim H hΓ ⟨fun _ => rfl, fun _ => rfl⟩ hm0 (fun a c => decide (a < c)) h0 (by simp) (by simp) a c
  have w := wfNat H hΓ
  have hb := beta1 H (closed_natFn (k := k) (b := b)) (natTy H hΓ)
    (elimTy H (closed_natFn (k := k) (b := b)) (natFnTy H) w (hm0 w) (cmpStepTy H w) (var0Ty H (closed_glob _) w))
    (numTy H hΓ a)
  have hA := Deriv.appCong hb (Deriv.convRefl (numTy H hΓ c))
  exact Deriv.convTrans (by simpa [ltTm, inst, subst, upS, single, apps, (closed_cmpStep (k := k) (b := b)).subst,
    (closed_notTm (b := b)).subst, (closed_isZeroTm (k := k) (b := b)).subst] using hA) hE

-- Rule [Nat-Literal]: `==` of two numerals
theorem eq_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) (a c : Nat) :
    Deriv N sig (.conv Γ (app (app (eqTm k b) (num k a)) (num k c)) (ofBool b (a == c)) (bool b)) := by
  have h0 : ∀ c, Deriv N sig (.conv Γ (app (isZeroTm k b) (num k c)) (ofBool b (0 == c)) (bool b)) := fun c => by
    have e : (c == 0) = (0 == c) := by cases c <;> rfl
    rw [← e]
    exact isZero_num H hΓ c
  have hE := cmpElim H hΓ closed_isZeroTm (isZeroTmTy H) (fun a c => a == c) h0 (fun _ => rfl) (fun _ _ => rfl) a c
  have w := wfNat H hΓ
  have hb := beta1 H (closed_natFn (k := k) (b := b)) (natTy H hΓ)
    (elimTy H (closed_natFn (k := k) (b := b)) (natFnTy H) w (isZeroTmTy H w) (cmpStepTy H w)
      (var0Ty H (closed_glob _) w))
    (numTy H hΓ a)
  have hA := Deriv.appCong hb (Deriv.convRefl (numTy H hΓ c))
  exact Deriv.convTrans (by simpa [eqTm, inst, subst, single, apps, (closed_cmpStep (k := k) (b := b)).subst,
    (closed_isZeroTm (k := k) (b := b)).subst] using hA) hE

/-! ### Two numerals compared, and cast -/

-- Rule [Nat-Literal]: the equality of two numerals is `@Top` or `@Bottom`, by
-- their numbers
theorem eqProp_num {Γ : List Tm} (hΓ : Deriv N sig (.wf Γ)) :
    (x y : Nat) → Deriv N sig (.conv Γ (eq 1 (nat k) (num k x) (num k y)) (if x = y then top else bot) (sort 0))
  | 0, 0 => by
    have h := Deriv.eqCtor (i := 0) (ps := []) (fs := []) (ps' := []) (fs' := []) (as := []) (c := 0) (C := ⟨[], []⟩)
      H.nat rfl rfl (Deriv.argsNil hΓ) (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ) (Deriv.argsNil hΓ)
      (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ)
    simpa [num, apps, natDecl, Decl.eqFields, andAll] using h
  | 0, y + 1 => by
    have h := Deriv.eqCtorNeq (i := 0) (ps := []) (fs := []) (ps' := []) (fs' := [num k y]) (as := []) (c := 0) (c' := 1)
      (C := ⟨[], []⟩) (C' := ⟨[.recur 0 [] [] none], []⟩) H.nat rfl (by decide) rfl rfl (Deriv.argsNil hΓ)
      (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ) (Deriv.argsNil hΓ)
      (by
        show Deriv N sig (.args Γ [] [num k y] [(nat k, 1)])
        exact Deriv.argsCons (l := 1) (natTy H hΓ) (numTy H hΓ y) (Deriv.argsNil hΓ))
    simpa [num, apps, natDecl] using h
  | x + 1, 0 => by
    have h := Deriv.eqCtorNeq (i := 0) (ps := []) (fs := [num k x]) (ps' := []) (fs' := []) (as := []) (c := 1) (c' := 0)
      (C := ⟨[.recur 0 [] [] none], []⟩) (C' := ⟨[], []⟩) H.nat rfl (by decide) rfl rfl (Deriv.argsNil hΓ)
      (by
        show Deriv N sig (.args Γ [] [num k x] [(nat k, 1)])
        exact Deriv.argsCons (l := 1) (natTy H hΓ) (numTy H hΓ x) (Deriv.argsNil hΓ))
      (Deriv.argsNil hΓ) (by simpa [Ctor.tele, fieldsTele] using Deriv.argsNil hΓ)
    simpa [num, apps, natDecl] using h
  | x + 1, y + 1 => by
    have hargs : ∀ z, Deriv N sig (.args Γ [] [num k z] (Ctor.tele k natDecl ⟨[.recur 0 [] [] none], []⟩)) := fun z => by
      show Deriv N sig (.args Γ [] [num k z] [(nat k, 1)])
      exact Deriv.argsCons (l := 1) (natTy H hΓ) (numTy H hΓ z) (Deriv.argsNil hΓ)
    have h := Deriv.eqCtor (i := 0) (ps := []) (fs := [num k x]) (ps' := []) (fs' := [num k y]) (as := []) (c := 1)
      (C := ⟨[.recur 0 [] [] none], []⟩) H.nat rfl rfl (Deriv.argsNil hΓ) (hargs x) (Deriv.argsNil hΓ) (hargs y)
    have h' : Deriv N sig (.conv Γ (eq 1 (nat k) (num k (x + 1)) (num k (y + 1)))
        (eq 1 (nat k) (cast (nat k) (nat k) irr (num k x)) (num k y)) (sort 0)) := by
      simpa [num, apps, natDecl, Decl.eqFields, andAll, Field.ty, Field.level, paramVars, substL, subst, pisSort, pis] using h
    have hA := natTy H hΓ
    have hcast := Deriv.castRefl hA (Deriv.refl (by decide) (univTy H hΓ) hA) (numTy H hΓ x)
    have hcong := Deriv.eqCong (Deriv.convRefl hA) hcast (Deriv.convRefl (numTy H hΓ y))
    simpa using Deriv.convTrans h' (Deriv.convTrans hcong (eqProp_num hΓ x y))

-- Rule [Nat-Literal]: a cast of a numeral from `@Nat` to `@Nat` is the numeral
theorem cast_num {Γ : List Tm} {e : Tm} (hΓ : Deriv N sig (.wf Γ))
    (he : Deriv N sig (.ty Γ e (eq 2 (sort 1) (nat k) (nat k)))) (n : Nat) :
    Deriv N sig (.conv Γ (cast (nat k) (nat k) e (num k n)) (num k n) (nat k)) :=
  Deriv.castRefl (natTy H hΓ) he (numTy H hΓ n)

end Arith

end Numerals
