import Proofs.Typing

/-!
# Weakening of the signature

The kernel re-checks each global in the signature cut down to the globals it
rests on, renumbered (Note [The axiom report is complete] in
`crates/kernel/src/signature.rs`). What it checks there holds in the whole
signature, and in every signature between the two: a derivation over a
signature stays a derivation, its globals renumbered, over any signature that
holds the first one's declarations, renumbered the same way and in the same
order (`Deriv.mapG`), and so does a declaration's well-formedness
(`BlockWith.mapG`).

The renumbering `ι` sends declaration `k` of the smaller signature to
declaration `ι k` of the larger. It must keep the order, since a declaration
names only the ones before it (`Decl.scoped`).
-/

open Tm

namespace Glob

/-- The same global, its declaration renumbered. -/
def map (ι : Nat → Nat) : Glob → Glob
  | data k i => data (ι k) i
  | ctor k i c => ctor (ι k) i c
  | elim k i ms => elim (ι k) i ms

theorem decl_map (ι : Nat → Nat) : (g : Glob) → (g.map ι).decl = ι g.decl
  | data _ _ => rfl
  | ctor _ _ _ => rfl
  | elim _ _ _ => rfl

end Glob

namespace Tm

variable (ι : Nat → Nat)

/-- A term with every global renumbered. -/
def mapG : Tm → Tm
  | var i => var i
  | sort l => sort l
  | pi l l' A B => pi l l' (mapG A) (mapG B)
  | lam A t => lam (mapG A) (mapG t)
  | app f a => app (mapG f) (mapG a)
  | letIn A v t => letIn (mapG A) (mapG v) (mapG t)
  | sigma l l' A B => sigma l l' (mapG A) (mapG B)
  | pair a b => pair (mapG a) (mapG b)
  | fst p => fst (mapG p)
  | snd p => snd (mapG p)
  | top => top
  | tt => tt
  | bot => bot
  | absurd A p => absurd (mapG A) (mapG p)
  | eq l A a b => eq l (mapG A) (mapG a) (mapG b)
  | cast A B e t => cast (mapG A) (mapG B) (mapG e) (mapG t)
  | irr => irr
  | glob g => glob (g.map ι)
  | quot l A R => quot l (mapG A) (mapG R)
  | qin A R a => qin (mapG A) (mapG R) (mapG a)
  | qelim m P f q => qelim m (mapG P) (mapG f) (mapG q)

theorem mapG_rename (t : Tm) : ∀ ξ : Nat → Nat, (t.rename ξ).mapG ι = (t.mapG ι).rename ξ := by
  induction t <;> intro ξ <;> simp [rename, mapG, *]

theorem mapG_shift (t : Tm) : t.shift.mapG ι = (t.mapG ι).shift := mapG_rename ι t _

theorem mapG_upS (σ : Nat → Tm) (n : Nat) : (upS σ n).mapG ι = upS (fun n => (σ n).mapG ι) n := by
  cases n with
  | zero => rfl
  | succ n => exact mapG_shift ι (σ n)

theorem mapG_subst (t : Tm) : ∀ σ : Nat → Tm, (t.subst σ).mapG ι = (t.mapG ι).subst fun n => (σ n).mapG ι := by
  induction t with
  | var i => intro σ; rfl
  | glob g => intro σ; rfl
  | _ => intro σ; simp only [subst, mapG, *, funext (mapG_upS ι σ)]

theorem mapG_inst (B a : Tm) : (B.inst a).mapG ι = (B.mapG ι).inst (a.mapG ι) := by
  rw [inst, mapG_subst, inst]
  congr 1; funext n; cases n <;> rfl

theorem mapG_under (B t : Tm) : (B.subst (under t)).mapG ι = (B.mapG ι).subst (under (t.mapG ι)) := by
  rw [mapG_subst]
  congr 1; funext n; cases n <;> rfl

theorem mapG_apps (f : Tm) (ts : List Tm) : (apps f ts).mapG ι = apps (f.mapG ι) (ts.map (mapG ι)) := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => exact ih (app f t)

theorem mapG_substL (ts : List Tm) (A : Tm) :
    (substL ts A).mapG ι = substL (ts.map (mapG ι)) (A.mapG ι) := by
  rw [substL, mapG_subst, substL]
  congr 1; funext i
  rw [← List.map_reverse, List.getElem?_map]
  cases ts.reverse[i]? <;> rfl

theorem mapG_lift (c' c : Nat) (t : Tm) : (lift c' c t).mapG ι = lift c' c (t.mapG ι) := mapG_rename ι t _

theorem mapG_imp (P Q : Tm) : (imp P Q).mapG ι = imp (P.mapG ι) (Q.mapG ι) := by
  simp [imp, mapG, mapG_shift]

theorem mapG_and (P Q : Tm) : (Tm.and P Q).mapG ι = Tm.and (P.mapG ι) (Q.mapG ι) := by
  simp [Tm.and, mapG, mapG_shift]

theorem head_mapG : (t : Tm) → (t.mapG ι).head = t.head
  | var _ => rfl
  | sort _ => rfl
  | pi _ _ _ _ => rfl
  | lam _ _ => rfl
  | app _ _ => rfl
  | letIn _ _ _ => rfl
  | sigma _ _ _ _ => rfl
  | pair _ _ => rfl
  | fst _ => rfl
  | snd _ => rfl
  | top => rfl
  | tt => rfl
  | bot => rfl
  | absurd _ _ => rfl
  | eq _ _ _ _ => rfl
  | cast _ _ _ _ => rfl
  | irr => rfl
  | glob _ => rfl
  | quot _ _ _ => rfl
  | qin _ _ _ => rfl
  | qelim _ _ _ _ => rfl

theorem occurs_mapG (t : Tm) : ∀ i, (t.mapG ι).occurs i = t.occurs i := by
  induction t <;> intro i <;> simp [occurs, mapG, *]

theorem globsBelow_mapG (hι : ∀ a b, a < b → ι a < ι b) {k : Nat} (t : Tm) :
    t.globsBelow k → (t.mapG ι).globsBelow (ι k) := by
  induction t <;> simp_all [globsBelow, mapG, Glob.decl_map]

theorem mapG_shiftN (t : Tm) : (n : Nat) → (shiftN n t).mapG ι = shiftN n (t.mapG ι)
  | 0 => rfl
  | n + 1 => by simp only [shiftN, mapG_shift, mapG_shiftN t n]

theorem mapG_quotShiftN (t : Tm) : (n : Nat) → (Quot.shiftN n t).mapG ι = Quot.shiftN n (t.mapG ι)
  | 0 => rfl
  | n + 1 => by simp only [Quot.shiftN, mapG_shift, mapG_quotShiftN t n]

theorem mapG_upSN (σ : Nat → Tm) : (i n : Nat) → (upSN i σ n).mapG ι = upSN i (fun n => (σ n).mapG ι) n
  | 0, n => rfl
  | i + 1, n => by
    show (upS (upSN i σ) n).mapG ι = upS (upSN i fun n => (σ n).mapG ι) n
    rw [mapG_upS]
    congr 1; funext n; exact mapG_upSN σ i n

theorem mapG_substLUnder (i : Nat) (ts : List Tm) (A : Tm) :
    (substLUnder i ts A).mapG ι = substLUnder i (ts.map (mapG ι)) (A.mapG ι) := by
  rw [substLUnder, mapG_subst, substLUnder]
  congr 1; funext n
  rw [mapG_upSN]
  congr 1; funext n
  rw [← List.map_reverse, List.getElem?_map]
  cases ts.reverse[n]? <;> rfl

theorem paramVars_mapG (u j : Nat) : (paramVars u j).map (mapG ι) = paramVars u j := by
  simp [paramVars, mapG]

end Tm

open Tm

section Decls

variable (ι : Nat → Nat)

/-- A telescope with every global renumbered. -/
def teleMapG (Δ : List (Tm × Nat)) : List (Tm × Nat) := Δ.map fun p => (p.1.mapG ι, p.2)

@[simp] theorem teleMapG_nil : teleMapG ι [] = [] := rfl

@[simp] theorem teleMapG_cons (A : Tm) (l : Nat) (Δ : List (Tm × Nat)) :
    teleMapG ι ((A, l) :: Δ) = (A.mapG ι, l) :: teleMapG ι Δ := rfl

@[simp] theorem teleMapG_append (Δ Δ' : List (Tm × Nat)) :
    teleMapG ι (Δ ++ Δ') = teleMapG ι Δ ++ teleMapG ι Δ' := List.map_append

@[simp] theorem teleMapG_take (n : Nat) (Δ : List (Tm × Nat)) :
    teleMapG ι (Δ.take n) = (teleMapG ι Δ).take n := List.map_take ..

@[simp] theorem teleMapG_drop (n : Nat) (Δ : List (Tm × Nat)) :
    teleMapG ι (Δ.drop n) = (teleMapG ι Δ).drop n := List.map_drop ..

@[simp] theorem teleMapG_length (Δ : List (Tm × Nat)) : (teleMapG ι Δ).length = Δ.length := List.length_map ..

theorem teleMapG_eq_nil {Δ : List (Tm × Nat)} : teleMapG ι Δ = [] ↔ Δ = [] := List.map_eq_nil_iff

@[simp] theorem pisSort_teleMapG (l : Nat) : (Δ : List (Tm × Nat)) → pisSort (teleMapG ι Δ) l = pisSort Δ l
  | [] => rfl
  | (_, _) :: Δ => by simp only [teleMapG_cons, pisSort, pisSort_teleMapG l Δ]

theorem mapG_pis (B : Tm) (l : Nat) : (Δ : List (Tm × Nat)) →
    (pis Δ B l).mapG ι = pis (teleMapG ι Δ) (B.mapG ι) l
  | [] => rfl
  | (A, l') :: Δ => by
    simp only [pis, mapG, teleMapG_cons, pisSort_teleMapG, mapG_pis B l Δ]

theorem mapG_lams (t : Tm) : (Δ : List (Tm × Nat)) → (lams Δ t).mapG ι = lams (teleMapG ι Δ) (t.mapG ι)
  | [] => rfl
  | (A, _) :: Δ => by simp only [lams, mapG, teleMapG_cons, mapG_lams t Δ]

theorem teleMapG_renameTele (ξ : Nat → Nat) : (i : Nat) → (Δ : List (Tm × Nat)) →
    teleMapG ι (renameTele ξ i Δ) = renameTele ξ i (teleMapG ι Δ)
  | _, [] => rfl
  | i, (A, l) :: Δ => by
    simp only [renameTele, teleMapG_cons, mapG_rename, teleMapG_renameTele ξ (i + 1) Δ]

theorem teleMapG_substTele (ts : List Tm) : (i : Nat) → (Δ : List (Tm × Nat)) →
    teleMapG ι (substTele ts i Δ) = substTele (ts.map (Tm.mapG ι)) i (teleMapG ι Δ)
  | _, [] => rfl
  | i, (A, l) :: Δ => by
    simp only [substTele, teleMapG_cons, mapG_substLUnder, teleMapG_substTele ts (i + 1) Δ]

theorem teleMapG_liftTele (o : Nat) : (j : Nat) → (Δ : List (Tm × Nat)) →
    teleMapG ι (Decl.liftTele o j Δ) = Decl.liftTele o j (teleMapG ι Δ)
  | _, [] => rfl
  | j, (A, l) :: Δ => by
    simp only [Decl.liftTele, teleMapG_cons, mapG_lift, teleMapG_liftTele o (j + 1) Δ]

/-- A nested occurrence's key with every global renumbered. -/
def keyMapG : Option (Nat × Nat × List Tm) → Option (Nat × Nat × List Tm)
  | none => none
  | some (kI, iI, Ds) => some (ι kI, iI, Ds.map (Tm.mapG ι))

/-- A field with every global renumbered. -/
def Field.mapG : Field → Field
  | .plain A l => .plain (A.mapG ι) l
  | .recur p Δ ys hh => .recur p (teleMapG ι Δ) (ys.map (Tm.mapG ι)) (keyMapG ι hh)

/-- A nested occurrence with every global renumbered. -/
def Nest.mapG (N : Nest) : Nest := ⟨ι N.data, N.member, N.args.map (Tm.mapG ι)⟩

/-- A constructor with every global renumbered. -/
def Ctor.mapG (C : Ctor) : Ctor := ⟨C.fields.map (Field.mapG ι), C.result.map (Tm.mapG ι)⟩

/-- A member with every global renumbered. -/
def Decl.mapG (d : Decl) : Decl :=
  ⟨teleMapG ι d.params, d.uniform, d.level, d.ctors.map (Ctor.mapG ι), d.nest.map (Nest.mapG ι)⟩

/-- A block with every global renumbered. -/
def Block.mapG (B : Block) : Block := B.map (Decl.mapG ι)

@[simp] theorem decl_mapG_params (d : Decl) : (d.mapG ι).params = teleMapG ι d.params := rfl
@[simp] theorem decl_mapG_uniform (d : Decl) : (d.mapG ι).uniform = d.uniform := rfl
@[simp] theorem decl_mapG_level (d : Decl) : (d.mapG ι).level = d.level := rfl
@[simp] theorem decl_mapG_ctors (d : Decl) : (d.mapG ι).ctors = d.ctors.map (Ctor.mapG ι) := rfl
@[simp] theorem decl_mapG_nest (d : Decl) : (d.mapG ι).nest = d.nest.map (Nest.mapG ι) := rfl

theorem decl_mapG_key (d : Decl) : (d.mapG ι).key = keyMapG ι d.key := by
  cases h : d.nest <;> simp [Decl.key, h, keyMapG, Nest.mapG]

theorem recHead_mapG (k u i : Nat) (hh : Option (Nat × Nat × List Tm)) (n : Nat) (ys : List Tm) :
    (recHead k u i hh n ys).mapG ι = recHead (ι k) u i (keyMapG ι hh) n (ys.map (Tm.mapG ι)) := by
  cases hh with
  | none => simp [recHead, keyMapG, mapG_apps, paramVars_mapG, Tm.mapG, Glob.map]
  | some key =>
    obtain ⟨kI, iI, Ds⟩ := key
    simp [recHead, keyMapG, mapG_apps, Tm.mapG, Glob.map, Function.comp_def, mapG_lift]

theorem former_mapG (k j n : Nat) (d : Decl) (ys : List Tm) :
    (d.former k j n ys).mapG ι = (d.mapG ι).former (ι k) j n (ys.map (Tm.mapG ι)) := by
  simp only [Decl.former, recHead_mapG, decl_mapG_key, decl_mapG_uniform]

theorem ctorApp_mapG (k j c n : Nat) (d : Decl) (fs : List Tm) :
    (d.ctorApp k j c n fs).mapG ι = (d.mapG ι).ctorApp (ι k) j c n (fs.map (Tm.mapG ι)) := by
  unfold Decl.ctorApp
  cases h : d.nest <;>
    simp [h, mapG_apps, paramVars_mapG, Tm.mapG, Glob.map, Nest.mapG, Function.comp_def, mapG_lift]
@[simp] theorem ctor_mapG_fields (C : Ctor) : (C.mapG ι).fields = C.fields.map (Field.mapG ι) := rfl
@[simp] theorem ctor_mapG_result (C : Ctor) : (C.mapG ι).result = C.result.map (Tm.mapG ι) := rfl
@[simp] theorem block_mapG_length (B : Block) : (Block.mapG ι B).length = B.length := List.length_map ..

@[simp] theorem decl_mapG_indices (d : Decl) : (d.mapG ι).indices = teleMapG ι d.indices := by
  simp [Decl.indices]

theorem block_get_mapG {B : Block} {i : Nat} {d : Decl} (h : B[i]? = some d) :
    (Block.mapG ι B)[i]? = some (d.mapG ι) := by
  simp [Block.mapG, h]

theorem block_ctorsFrom_mapG : (B : Block) → (i₀ : Nat) →
    Block.ctorsFrom i₀ (Block.mapG ι B) = (Block.ctorsFrom i₀ B).map fun e => (e.1, e.2.1, e.2.2.mapG ι)
  | [], _ => rfl
  | d :: B, i₀ => by
    simp only [Block.mapG, List.map_cons, Block.ctorsFrom, List.map_append]
    rw [← Block.mapG, block_ctorsFrom_mapG B (i₀ + 1)]
    congr 1
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp [List.getElem_mapIdx]

theorem block_ctors_mapG (B : Block) :
    (Block.mapG ι B).ctors = B.ctors.map fun e => (e.1, e.2.1, e.2.2.mapG ι) :=
  block_ctorsFrom_mapG ι B 0

@[simp] theorem block_ctors_mapG_length (B : Block) : (Block.mapG ι B).ctors.length = B.ctors.length := by
  rw [block_ctors_mapG, List.length_map]

theorem block_offset_mapG : (B : Block) → (i : Nat) → (Block.mapG ι B).offset i = B.offset i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | d :: B, i + 1 => by
    simp only [Block.mapG, List.map_cons, Block.offset, decl_mapG_ctors, List.length_map]
    rw [← Block.mapG, block_offset_mapG B i]

theorem field_level_mapG (lv : Nat) : (F : Field) → (F.mapG ι).level lv = F.level lv
  | .plain _ _ => rfl
  | .recur _ Δ _ _ => pisSort_teleMapG ι lv Δ

theorem field_isRec_mapG : (F : Field) → (F.mapG ι).isRec = F.isRec
  | .plain _ _ => rfl
  | .recur _ _ _ _ => rfl

theorem field_ty_mapG (k u lv j : Nat) : (F : Field) →
    (F.ty k u lv j).mapG ι = (F.mapG ι).ty (ι k) u lv j
  | .plain _ _ => rfl
  | .recur p Δ ys hh => by
    simp only [Field.ty, Field.mapG, mapG_pis, teleMapG_length]
    rw [recHead_mapG]

theorem fieldsTele_mapG (k : Nat) (d : Decl) : (j : Nat) → (Fs : List Field) →
    teleMapG ι (fieldsTele k d j Fs) = fieldsTele (ι k) (d.mapG ι) j (Fs.map (Field.mapG ι))
  | _, [] => rfl
  | j, F :: Fs => by
    simp only [fieldsTele, teleMapG_cons, List.map_cons, field_ty_mapG, field_level_mapG,
      fieldsTele_mapG k d (j + 1) Fs, decl_mapG_uniform, decl_mapG_level]

theorem ctor_tele_mapG (k : Nat) (d : Decl) (C : Ctor) :
    teleMapG ι (C.tele k d) = (C.mapG ι).tele (ι k) (d.mapG ι) :=
  fieldsTele_mapG ι k d 0 C.fields

theorem paramCtx_mapG (d : Decl) : (d.mapG ι).paramCtx = d.paramCtx.map (Tm.mapG ι) := by
  simp [Decl.paramCtx, teleMapG, List.map_take, List.map_reverse, Function.comp_def]

theorem ctors_get_mapG {d : Decl} {c : Nat} {C : Ctor} (h : d.ctors[c]? = some C) :
    (d.mapG ι).ctors[c]? = some (C.mapG ι) := by
  simp [h]

theorem motive_mapG (k j m : Nat) (d : Decl) :
    (Decl.motive k d j m).mapG ι = Decl.motive (ι k) (d.mapG ι) j m := by
  simp only [Decl.motive, mapG_pis, mapG, former_mapG, paramVars_mapG, decl_mapG_indices,
    teleMapG_length, decl_mapG_level, teleMapG_liftTele]

theorem motiveSort_mapG (m : Nat) (d : Decl) : Decl.motiveSort (d.mapG ι) m = Decl.motiveSort d m := by
  simp [Decl.motiveSort]

theorem ihTele_mapG (ms : List Nat) (o nf : Nat) : (Fs : List Field) → (f h : Nat) →
    teleMapG ι (Decl.ihTele ms o nf Fs f h) = Decl.ihTele ms o nf (Fs.map (Field.mapG ι)) f h
  | [], _, _ => rfl
  | .plain _ _ :: Fs, f, h => by
    simp only [Decl.ihTele, List.map_cons, Field.mapG]
    exact ihTele_mapG ms o nf Fs (f + 1) h
  | .recur p Δ ys _ :: Fs, f, h => by
    simp only [Decl.ihTele, List.map_cons, Field.mapG, teleMapG_cons, mapG_pis, mapG_apps, mapG,
      List.map_append, List.map_cons, List.map_nil, paramVars_mapG, teleMapG_renameTele,
      teleMapG_length, pisSort_teleMapG, ihTele_mapG ms o nf Fs (f + 1) (h + 1), List.map_map]
    simp [Function.comp_def, mapG_rename]

theorem recCount_mapG (C : Ctor) : Decl.Ctor.recCount (C.mapG ι) = Decl.Ctor.recCount C := by
  simp only [Decl.Ctor.recCount, ctor_mapG_fields]
  rw [List.filter_map, List.length_map]
  congr 2
  funext F
  simp [Function.comp, field_isRec_mapG]

theorem method_mapG (k : Nat) (ms : List Nat) (o j c : Nat) (d : Decl) (C : Ctor) :
    ((Decl.method k d ms o j c C).1.mapG ι, (Decl.method k d ms o j c C).2) =
      Decl.method (ι k) (d.mapG ι) ms o j c (C.mapG ι) := by
  have htele : teleMapG ι (Decl.methodTele k d ms o C) = Decl.methodTele (ι k) (d.mapG ι) ms o (C.mapG ι) := by
    simp only [Decl.methodTele, teleMapG_append, Decl.fieldTele, teleMapG_liftTele, ctor_tele_mapG,
      ihTele_mapG, ctor_mapG_fields, List.length_map]
  have hres : (Decl.methodResult k d o j c C).mapG ι = Decl.methodResult (ι k) (d.mapG ι) o j c (C.mapG ι) := by
    simp only [Decl.methodResult, mapG_apps, mapG, List.map_append, List.map_cons, List.map_nil,
      List.map_map, recCount_mapG, ctor_mapG_fields, ctor_mapG_result, List.length_map, ctorApp_mapG,
      paramVars_mapG]
    simp [Function.comp_def, mapG_rename]
  simp only [Decl.method, mapG_pis, htele, hres]
  rw [← htele, pisSort_teleMapG]

theorem elimTele_mapG (k i : Nat) (B : Block) (d : Decl) (ms : List Nat) :
    teleMapG ι (B.elimTele k i d ms) = (Block.mapG ι B).elimTele (ι k) i (d.mapG ι) ms := by
  have h0 : teleMapG ι (B.mapIdx fun j dj => (Decl.motive k dj j (ms.getD j 0), Decl.motiveSort dj (ms.getD j 0))) =
      (Block.mapG ι B).mapIdx fun j dj => (Decl.motive (ι k) dj j (ms.getD j 0), Decl.motiveSort dj (ms.getD j 0)) := by
    apply List.ext_getElem (by simp [teleMapG, Block.mapG])
    intro j h₁ h₂
    simp only [teleMapG, Block.mapG, List.getElem_map, List.getElem_mapIdx, motive_mapG, motiveSort_mapG]
  have h1 : teleMapG ι (B.ctors.mapIdx fun q e => Decl.method k (B[e.1]?.getD d) ms (B.length + q) e.1 e.2.1 e.2.2) =
      (Block.mapG ι B).ctors.mapIdx fun q e => Decl.method (ι k) ((Block.mapG ι B)[e.1]?.getD (d.mapG ι)) ms
        ((Block.mapG ι B).length + q) e.1 e.2.1 e.2.2 := by
    apply List.ext_getElem (by simp [teleMapG])
    intro q h₁ h₂
    simp only [teleMapG, List.getElem_map, List.getElem_mapIdx, block_ctors_mapG, block_mapG_length]
    have e : (Block.mapG ι B)[(B.ctors[q]'(by simpa [teleMapG] using h₁)).1]?.getD (d.mapG ι) =
        (B[(B.ctors[q]'(by simpa [teleMapG] using h₁)).1]?.getD d).mapG ι := by
      simp only [Block.mapG, List.getElem?_map]
      cases B[(B.ctors[q]'(by simpa [teleMapG] using h₁)).1]? <;> rfl
    rw [e]
    exact method_mapG ι k ms _ _ _ _ _
  have h2 : teleMapG ι (d.indices.mapIdx fun ii A => (lift ii (B.length + B.ctors.length) A.1, A.2)) =
      (teleMapG ι d.indices).mapIdx fun ii A =>
        (lift ii ((Block.mapG ι B).length + (Block.mapG ι B).ctors.length) A.1, A.2) := by
    apply List.ext_getElem (by simp [teleMapG])
    intro ii h₁ h₂
    simp [teleMapG, List.getElem_mapIdx, mapG_lift]
  simp only [Block.elimTele, teleMapG_append, teleMapG_take, teleMapG_cons, teleMapG_nil,
    former_mapG, paramVars_mapG,
    decl_mapG_indices, teleMapG_length, decl_mapG_params, decl_mapG_uniform,
    decl_mapG_level, h0, h1, h2, block_mapG_length, block_ctors_mapG_length]

theorem ihArgs_mapG (k : Nat) (ms : List Nat) (ps Ps Ms fs : List Tm) :
    (Fs : List Field) → (j : Nat) →
    (Decl.ihArgs k ms ps Ps Ms fs Fs j).map (Tm.mapG ι) =
      Decl.ihArgs (ι k) ms (ps.map (Tm.mapG ι)) (Ps.map (Tm.mapG ι)) (Ms.map (Tm.mapG ι)) (fs.map (Tm.mapG ι))
        (Fs.map (Field.mapG ι)) j
  | [], _ => rfl
  | .plain _ _ :: Fs, j => by
    simp only [Decl.ihArgs, List.map_cons, Field.mapG]
    exact ihArgs_mapG k ms ps Ps Ms fs Fs (j + 1)
  | .recur p Δ ys _ :: Fs, j => by
    simp only [Decl.ihArgs, List.map_cons, Field.mapG, ihArgs_mapG k ms ps Ps Ms fs Fs (j + 1),
      teleMapG_eq_nil, teleMapG_length]
    congr 1
    split
    · simp only [mapG_lams, teleMapG_substTele, mapG_apps, mapG, List.map_append, List.map_cons,
        List.map_nil, List.map_map, List.map_take, paramVars_mapG]
      simp [Function.comp_def, mapG_shiftN, mapG_substLUnder, List.map_take, Glob.map]
      cases fs[j]? <;> rfl
    · rfl

theorem getD_mapG (ts : List Tm) (j : Nat) : (ts.getD j irr).mapG ι = (ts.map (Tm.mapG ι)).getD j irr := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ts[j]? <;> rfl

theorem castFields_mapG (k : Nat) (d : Decl) (ps ps' fs : List Tm) :
    (Fs : List Field) → (j : Nat) → (done : List Tm) →
    (Decl.castFields k d ps ps' fs Fs j done).map (Tm.mapG ι) =
      Decl.castFields (ι k) (d.mapG ι) (ps.map (Tm.mapG ι)) (ps'.map (Tm.mapG ι)) (fs.map (Tm.mapG ι))
        (Fs.map (Field.mapG ι)) j (done.map (Tm.mapG ι))
  | [], _, _ => rfl
  | F :: Fs, j, done => by
    simp only [Decl.castFields, List.map_cons]
    rw [castFields_mapG k d ps ps' fs Fs (j + 1)]
    simp only [List.map_append, List.map_cons, List.map_nil, mapG, mapG_substL, field_ty_mapG,
      List.map_take, getD_mapG, decl_mapG_uniform, decl_mapG_level]

theorem eqFields_mapG (k : Nat) (d : Decl) (ps fs fs' : List Tm) :
    (Fs : List Field) → (j : Nat) →
    (Decl.eqFields k d ps fs fs' Fs j).map (Tm.mapG ι) =
      Decl.eqFields (ι k) (d.mapG ι) (ps.map (Tm.mapG ι)) (fs.map (Tm.mapG ι)) (fs'.map (Tm.mapG ι))
        (Fs.map (Field.mapG ι)) j
  | [], _ => rfl
  | F :: Fs, j => by
    simp only [Decl.eqFields, List.map_cons, field_level_mapG, decl_mapG_level]
    split
    · exact eqFields_mapG k d ps fs fs' Fs (j + 1)
    · simp only [List.map_cons, mapG, mapG_substL, field_ty_mapG, List.map_append, List.map_take,
        eqFields_mapG k d ps fs fs' Fs (j + 1), getD_mapG, decl_mapG_uniform]

theorem mapG_andAll : (Ps : List Tm) → (andAll Ps).mapG ι = andAll (Ps.map (Tm.mapG ι))
  | [] => rfl
  | [_] => rfl
  | P :: Q :: Ps => by
    show (Tm.and P (andAll (Q :: Ps))).mapG ι = Tm.and (P.mapG ι) (andAll ((Q :: Ps).map (Tm.mapG ι)))
    rw [mapG_and, mapG_andAll (Q :: Ps)]

theorem fieldCtx_mapG : (Γ : List Tm) → (Fs : List Field) →
    (fieldCtx Γ Fs).map (Tm.mapG ι) = fieldCtx (Γ.map (Tm.mapG ι)) (Fs.map (Field.mapG ι))
  | _, [] => rfl
  | Γ, .plain A _ :: Fs => by simp only [fieldCtx, List.map_cons, Field.mapG]; exact fieldCtx_mapG (A :: Γ) Fs
  | Γ, .recur _ _ _ _ :: Fs => by simp only [fieldCtx, List.map_cons, Field.mapG]; exact fieldCtx_mapG (.top :: Γ) Fs

end Decls

namespace Quot

variable (ι : Nat → Nat) (l m : Nat) (A R P f : Tm)

theorem rel_mapG (n : Nat) (x y : Nat) : (rel n R x y).mapG ι = rel n (R.mapG ι) x y := by
  simp [rel, Tm.mapG, mapG_quotShiftN]

theorem relTy_mapG : (relTy l A).mapG ι = relTy l (A.mapG ι) := by simp [relTy, Tm.mapG, mapG_shift]

theorem reflTy_mapG : (reflTy l A R).mapG ι = reflTy l (A.mapG ι) (R.mapG ι) := by
  simp [reflTy, Tm.mapG, rel_mapG]

theorem symTy_mapG : (symTy l A R).mapG ι = symTy l (A.mapG ι) (R.mapG ι) := by
  simp [symTy, Tm.mapG, rel_mapG, mapG_shift]

theorem transTy_mapG : (transTy l A R).mapG ι = transTy l (A.mapG ι) (R.mapG ι) := by
  simp [transTy, Tm.mapG, rel_mapG, mapG_shift, mapG_quotShiftN]

theorem respTy_mapG : (respTy l m A R P f).mapG ι = respTy l m (A.mapG ι) (R.mapG ι) (P.mapG ι) (f.mapG ι) := by
  simp [respTy, Tm.mapG, rel_mapG, mapG_shift, mapG_quotShiftN]

end Quot

/-! ## Judgments -/

/-- A judgment with every global renumbered. -/
def Jdg.mapG (ι : Nat → Nat) : Jdg → Jdg
  | .wf Γ => .wf (Γ.map (Tm.mapG ι))
  | .ty Γ t A => .ty (Γ.map (Tm.mapG ι)) (t.mapG ι) (A.mapG ι)
  | .conv Γ t u A => .conv (Γ.map (Tm.mapG ι)) (t.mapG ι) (u.mapG ι) (A.mapG ι)
  | .args Γ pre ts Δ => .args (Γ.map (Tm.mapG ι)) (pre.map (Tm.mapG ι)) (ts.map (Tm.mapG ι)) (teleMapG ι Δ)

/-- `sig` holds the declarations of `sig'`, declaration `k` renumbered to
`ι k`, in the same order. -/
structure Embeds (ι : Nat → Nat) (sig' sig : Sig) : Prop where
  mono : ∀ a b, a < b → ι a < ι b
  get : ∀ k B, sig'[k]? = some B → sig[ι k]? = some (Block.mapG ι B)

theorem Embeds.inj {ι : Nat → Nat} {sig' sig : Sig} (he : Embeds ι sig' sig) {a b : Nat} (h : a ≠ b) : ι a ≠ ι b := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact Nat.ne_of_lt (he.mono _ _ h)
  · exact Nat.ne_of_gt (he.mono _ _ h)

/-- The rules hold over the larger signature, globals renumbered: what the
kernel checks in a global's cut holds in every signature that holds the cut. -/
theorem Deriv.mapG {N : Nat} {sig' sig : Sig} {ι : Nat → Nat} (he : Embeds ι sig' sig) {j : Jdg}
    (h : Deriv N sig' j) : Deriv N sig (j.mapG ι) := by
  induction h with
  | wfNil => exact .wfNil
  | wfCons _ ih => exact .wfCons ih
  | var _ hget ih =>
    simp only [Jdg.mapG, Tm.mapG, mapG_rename] at *
    exact .var ih (by simp [hget])
  | univ _ hl ih => exact .univ ih hl
  | piForm _ _ ihA ihB => exact .piForm ihA ihB
  | lam hl' _ _ _ ihA ihB iht => exact .lam hl' ihA ihB iht
  | lamProof _ _ _ ihA ihB iht => exact .lamProof ihA ihB iht
  | app _ _ ihf iha =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .app ihf iha
  | sigmaForm _ _ ihA ihB => exact .sigmaForm ihA ihB
  | pair h _ _ _ _ ihA ihB iha ihb =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .pair h ihA ihB iha ihb
  | andIntro _ _ _ _ ihA ihB iha ihb =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .andIntro ihA ihB iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .snd ih
  | letIn _ _ _ ihA ihv iht =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .letIn ihA ihv iht
  | top _ ih => exact .top ih
  | tt _ ih => exact .tt ih
  | bot _ ih => exact .bot ih
  | absurd _ _ ihA ihp => exact .absurd ihA ihp
  | eqForm hl _ _ _ ihA iha ihb => exact .eqForm hl ihA iha ihb
  | refl hl _ _ ihA iha => exact .refl hl ihA iha
  | transport hl _ _ _ _ _ _ ihA iht ihP ihp ihu ihe => exact .transport hl ihA iht ihP ihp ihu ihe
  | cast _ _ _ _ ihA ihB ihe iht => exact .cast ihA ihB ihe iht
  | proof _ _ ihP iht => exact .proof ihP iht
  | conv _ _ iht ihc => exact .conv iht ihc
  | argsNil _ ih => exact .argsNil ih
  | argsCons _ _ _ ihA iht ihs =>
    simp only [Jdg.mapG, mapG_substL, List.map_append, List.map_cons, List.map_nil, teleMapG_cons] at *
    exact .argsCons ihA iht ihs
  | dataForm hk hi _ ih =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil] at *
    exact .dataForm (d := Decl.mapG ι _) (he.get _ _ hk) (block_get_mapG ι hi) ih
  | ctor hk hi hc _ _ ihps ihfs =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, teleMapG_take,
      ctor_tele_mapG] at *
    have := Deriv.ctor (he.get _ _ hk) (block_get_mapG ι hi) (ctors_get_mapG ι hc) ihps ihfs
    simpa [List.map_map, Function.comp_def, mapG_substL] using this
  | elim hk hi hpl hPl hMl hmsl _ ihA =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, List.map_cons,
      elimTele_mapG, getD_mapG] at *
    exact .elim (he.get _ _ hk) (block_get_mapG ι hi) (by simpa using hpl) (by simpa using hPl)
      (by simpa using hMl) (by simpa using hmsl) ihA
  | quotForm hl _ _ _ _ _ ihA ihR ihrefl ihsym ihtrans =>
    simp only [Jdg.mapG, Tm.mapG, Quot.relTy_mapG, Quot.reflTy_mapG, Quot.symTy_mapG, Quot.transTy_mapG] at *
    exact .quotForm hl ihA ihR ihrefl ihsym ihtrans
  | qin _ _ ihq iha => exact .qin ihq iha
  | qelim hl _ _ _ _ _ _ _ _ _ ihA ihR ihrefl ihsym ihtrans ihP ihf ihresp ihq =>
    simp only [Jdg.mapG, Tm.mapG, Quot.relTy_mapG, Quot.reflTy_mapG, Quot.symTy_mapG, Quot.transTy_mapG,
      Quot.respTy_mapG, mapG_shift] at *
    exact .qelim hl ihA ihR ihrefl ihsym ihtrans ihP ihf ihresp ihq
  | convRefl _ ih => exact .convRefl ih
  | convSymm _ ih => exact .convSymm ih
  | convTrans _ _ ih ih' => exact .convTrans ih ih'
  | convType _ _ ih ih' => exact .convType ih ih'
  | piCong _ _ _ ihAA ihA ihBB => exact .piCong ihAA ihA ihBB
  | lamCong hl' _ _ _ ihAA ihA ihtt => exact .lamCong hl' ihAA ihA ihtt
  | appCong _ _ ihff ihaa =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .appCong ihff ihaa
  | sigmaCong _ _ _ ihAA ihA ihBB => exact .sigmaCong ihAA ihA ihBB
  | pairCong _ _ iha ihb =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .pairCong iha ihb
  | fstCong _ ih => exact .fstCong ih
  | sndCong _ ih =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .sndCong ih
  | letCong _ _ _ _ ihAA ihv ihvv ihtt =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .letCong ihAA ihv ihvv ihtt
  | absurdCong _ _ ihA ihp => exact .absurdCong ihA ihp
  | eqCong _ _ _ ihA iha ihb => exact .eqCong ihA iha ihb
  | quotCong _ _ ihA ihR =>
    simp only [Jdg.mapG, Tm.mapG, Quot.relTy_mapG] at *
    exact .quotCong ihA ihR
  | qinCong _ _ _ ihA ihR iha =>
    simp only [Jdg.mapG, Tm.mapG, Quot.relTy_mapG] at *
    exact .qinCong ihA ihR iha
  | qelimCong _ _ ihf ihq => exact .qelimCong ihf ihq
  | castCong _ _ _ _ ihA ihB ihe iht => exact .castCong ihA ihB ihe iht
  | beta hl' _ _ _ ihA iht iha =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .beta hl' ihA iht iha
  | etaPi hl' _ ihf =>
    simp only [Jdg.mapG, Tm.mapG, mapG_shift] at *
    exact .etaPi hl' ihf
  | fstPair _ ih => exact .fstPair ih
  | sndPair _ ih =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .sndPair ih
  | etaSigma h _ _ _ _ ihp ihq ihf ihs =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .etaSigma h ihp ihq ihf ihs
  | zeta _ ih =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .zeta ih
  | proofIrrelevance _ _ _ ihP ihp ihq => exact .proofIrrelevance ihP ihp ihq
  | eqFun hl' _ _ _ _ ihA ihB ihf ihg =>
    simp only [Jdg.mapG, Tm.mapG, mapG_shift] at *
    exact .eqFun hl' ihA ihB ihf ihg
  | eqPair h _ _ _ _ ihA ihB ihp ihq =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst, mapG_and] at *
    exact .eqPair h ihA ihB ihp ihq
  | eqBox _ _ _ ihP iha ihb => exact .eqBox ihP iha ihb
  | eqOmega _ _ ihP ihQ =>
    simp only [Jdg.mapG, Tm.mapG, mapG_and, mapG_imp] at *
    exact .eqOmega ihP ihQ
  | eqUniv _ ih => exact .eqUniv ih
  | eqPi hk hl' _ _ _ _ ihA ihB ihA' ihB' =>
    simp only [Jdg.mapG, Tm.mapG, mapG_and, mapG_under, mapG_shift] at *
    exact .eqPi hk hl' ihA ihB ihA' ihB'
  | eqSigma hk h _ _ _ _ ihA ihB ihA' ihB' =>
    simp only [Jdg.mapG, Tm.mapG, mapG_and, mapG_under, mapG_shift] at *
    exact .eqSigma hk h ihA ihB ihA' ihB'
  | eqUnivNeq hk _ _ hx hy hne ihX ihY =>
    exact .eqUnivNeq hk ihX ihY (by rw [head_mapG]; exact hx) (by rw [head_mapG]; exact hy) hne
  | castPi hl' hm' _ _ _ _ _ _ ihA ihB ihA' ihB' ihe ihf =>
    simp only [Jdg.mapG, Tm.mapG, mapG_under, mapG_shift] at *
    exact .castPi hl' hm' ihA ihB ihA' ihB' ihe ihf
  | castSigma h h' _ _ _ _ _ _ ihA ihB ihA' ihB' ihe ihp =>
    simp only [Jdg.mapG, Tm.mapG, mapG_inst] at *
    exact .castSigma h h' ihA ihB ihA' ihB' ihe ihp
  | iota hk hi hc hpl hPl hMl hmsl _ _ ihfs ihA =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, List.map_cons,
      elimTele_mapG, ctor_tele_mapG, getD_mapG, ihArgs_mapG] at *
    have := Deriv.iota (he.get _ _ hk) (block_get_mapG ι hi) (ctors_get_mapG ι hc) (by simpa using hpl)
      (by simpa using hPl) (by simpa using hMl) (by simpa using hmsl) ihfs ihA
    simpa [List.map_map, Function.comp_def, mapG_substL, mapG_apps, ihArgs_mapG, block_offset_mapG] using this
  | @iotaNest _ _ Ps Ms xs _ _ _ _ _ _ _ M _ hk hi hn hc hpl hPl hMl hmsl _ _ ihfs ihA =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, List.map_cons,
      elimTele_mapG, ctor_tele_mapG, getD_mapG, ihArgs_mapG, List.map_map] at *
    have := Deriv.iotaNest (M := M.mapG ι) (Ps := Ps.map (Tm.mapG ι)) (Ms := Ms.map (Tm.mapG ι))
      (xs := xs.map (Tm.mapG ι)) (he.get _ _ hk) (block_get_mapG ι hi) (by simp [hn])
      (ctors_get_mapG ι hc) (by simpa using hpl) (by simpa using hPl) (by simpa using hMl) (by simpa using hmsl)
      ihfs (by simpa [Nest.mapG, List.map_map, Function.comp_def, mapG_substL] using ihA)
    simpa [List.map_map, Function.comp_def, mapG_substL, mapG_apps, ihArgs_mapG, block_offset_mapG,
      Nest.mapG] using this
  | eqCtorNeq hk hi hne hc hc' _ _ _ _ ihps ihfs ihps' ihfs' =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, teleMapG_take,
      ctor_tele_mapG] at *
    exact .eqCtorNeq (d := Decl.mapG ι _) (he.get _ _ hk) (block_get_mapG ι hi) hne (ctors_get_mapG ι hc)
      (ctors_get_mapG ι hc') ihps ihfs ihps' ihfs'
  | eqCtor hk hi hc _ _ _ _ ihps ihfs ihps' ihfs' =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, teleMapG_take,
      ctor_tele_mapG, mapG_andAll, eqFields_mapG] at *
    exact .eqCtor (he.get _ _ hk) (block_get_mapG ι hi) (ctors_get_mapG ι hc) ihps ihfs ihps' ihfs'
  | eqUnivData hk hi hp _ ih =>
    exact .eqUnivData (d := Decl.mapG ι _) (he.get _ _ hk) (block_get_mapG ι hi) (by simp [hp]) ih
  | eqDataNeq hk hi hk' hi' hne _ _ ihas ihas' =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil] at *
    refine .eqDataNeq (he.get _ _ hk) (block_get_mapG ι hi) (he.get _ _ hk') (block_get_mapG ι hi') ?_ ihas ihas'
    intro h
    simp only [Prod.mk.injEq] at h
    exact hne (Prod.ext (Classical.byContradiction fun hkk => he.inj hkk h.1) h.2)
  | eqDataHead hk hi _ hY ihas =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil] at *
    exact .eqDataHead (he.get _ _ hk) (block_get_mapG ι hi) ihas (by rw [head_mapG]; exact hY)
  | eqHeadData hk hi _ hY ihas =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil] at *
    exact .eqHeadData (he.get _ _ hk) (block_get_mapG ι hi) ihas (by rw [head_mapG]; exact hY)
  | castCtor hk hi hc _ _ _ _ ihps ihfs ihas' ihe =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, teleMapG_take,
      ctor_tele_mapG] at *
    have := Deriv.castCtor (he.get _ _ hk) (block_get_mapG ι hi) (ctors_get_mapG ι hc) ihps ihfs ihas' ihe
    simpa [List.map_map, Function.comp_def, mapG_substL, castFields_mapG, List.map_take] using this
  | @dataProj _ _ _ _ _ _ _ _ _ _ _ _ F hk hi hc hF hFn _ _ _ _ _ ihas ihas' ihe ihbs ihcbs =>
    simp only [Jdg.mapG, mapG_apps, Tm.mapG, Glob.map, List.map_nil, List.map_append, teleMapG_take,
      ctor_tele_mapG, castFields_mapG, List.map_take, mapG_substL, field_ty_mapG] at *
    have := Deriv.dataProj (he.get _ _ hk) (block_get_mapG ι hi) (ctors_get_mapG ι hc) (F := Field.mapG ι F)
      (by simp [hF]) (by rcases F with _ | ⟨_, _, _, _ | _⟩ <;> simp_all [Field.nested, Field.mapG, keyMapG])
      ihas ihas' ihe ihbs ihcbs
    simpa [field_level_mapG, List.map_take] using this
  | quotBeta _ _ _ _ _ _ ihA ihR ihrefl ihf ihresp iha =>
    simp only [Jdg.mapG, Tm.mapG, Quot.relTy_mapG, Quot.reflTy_mapG, Quot.respTy_mapG, mapG_shift] at *
    exact .quotBeta ihA ihR ihrefl ihf ihresp iha
  | eqQuotClass _ _ _ _ _ _ _ ihA ihR ihrefl ihsym ihtrans iha ihb =>
    simp only [Jdg.mapG, Tm.mapG, Quot.relTy_mapG, Quot.reflTy_mapG, Quot.symTy_mapG, Quot.transTy_mapG] at *
    exact .eqQuotClass ihA ihR ihrefl ihsym ihtrans iha ihb
  | eqQuot _ _ _ _ ihA ihR ihA' ihR' =>
    simp only [Jdg.mapG, Tm.mapG, Quot.relTy_mapG, Quot.rel_mapG, mapG_and, mapG_shift, mapG_quotShiftN] at *
    exact .eqQuot ihA ihR ihA' ihR'
  | castQuot _ _ ihe iha => exact .castQuot ihe iha
  | castUniv _ _ _ ihj ihe ihX => exact .castUniv ihj ihe ihX
  | castRefl _ _ _ ihA ihe iht => exact .castRefl ihA ihe iht

/-! ## Declarations -/

section DeclWith

variable {ι : Nat → Nat} {J J' : Jdg → Prop} (hJ : ∀ j, J j → J' (j.mapG ι))
include hJ

theorem TeleOk.mapG : {Γ : List Tm} → {Δ : List (Tm × Nat)} → TeleOk J Γ Δ →
    TeleOk J' (Γ.map (Tm.mapG ι)) (teleMapG ι Δ)
  | _, [], t => hJ _ t
  | _, (_, _) :: _, ⟨t, ts⟩ => ⟨hJ _ t, TeleOk.mapG ts⟩

theorem BranchTyped.mapG {d : Decl} {ys : List Tm} : {Γ : List Tm} → {j : Nat} → {Δ : List (Tm × Nat)} →
    BranchTyped J d Γ j Δ ys → BranchTyped J' (d.mapG ι) (Γ.map (Tm.mapG ι)) j (teleMapG ι Δ) (ys.map (Tm.mapG ι))
  | _, _, [], t => by
    have := hJ _ t
    simp only [Jdg.mapG, paramVars_mapG] at this
    simpa [BranchTyped] using this
  | _, _, (_, _) :: _, ⟨t, hl, ts⟩ => ⟨hJ _ t, hl, BranchTyped.mapG ts⟩

theorem FieldsTyped.mapG {B : Block} {d : Decl} : {Γ : List Tm} → {j : Nat} → {Fs : List Field} →
    FieldsTyped J B d Γ j Fs →
      FieldsTyped J' (Block.mapG ι B) (d.mapG ι) (Γ.map (Tm.mapG ι)) j (Fs.map (Field.mapG ι))
  | _, _, [], _ => trivial
  | _, _, .plain _ _ :: _, ⟨t, hl, ts⟩ => ⟨hJ _ t, hl, FieldsTyped.mapG ts⟩
  | _, _, .recur _ _ _ _ :: _, ⟨⟨dp, hp, hh, t⟩, ts⟩ =>
    ⟨⟨dp.mapG ι, block_get_mapG ι hp, by rw [hh, decl_mapG_key], t.mapG hJ⟩, FieldsTyped.mapG ts⟩

end DeclWith

theorem termsAt_mapG (ι : Nat → Nat) (C : Ctor) (j : Nat) :
    (C.mapG ι).termsAt j = (C.termsAt j).map fun p => (p.1, p.2.mapG ι) := by
  unfold Ctor.termsAt
  simp only [ctor_mapG_fields, ctor_mapG_result, List.getElem?_map]
  cases C.fields[j]? with
  | none => simp
  | some F =>
    cases F with
    | plain A l => simp [Field.mapG]
    | recur p Δ ys _ =>
      simp only [Option.map_some, Field.mapG, List.map_append, List.map_map, teleMapG_length]
      congr 1
      apply List.ext_getElem (by simp [teleMapG])
      intro i h₁ h₂
      simp [teleMapG, List.getElem_mapIdx]

theorem recursiveUnused_mapG (ι : Nat → Nat) {C : Ctor} (hu : C.recursiveUnused) : (C.mapG ι).recursiveUnused := by
  intro j p Δ ys hh hF j' hj hj' r hr
  simp only [ctor_mapG_fields, List.getElem?_map] at hF
  cases hF0 : C.fields[j]? with
  | none => rw [hF0] at hF; cases hF
  | some F =>
    rw [hF0] at hF
    cases F with
    | plain _ _ => simp [Field.mapG] at hF
    | recur p0 Δ0 ys0 hh0 =>
      rw [termsAt_mapG] at hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      simp only [ctor_mapG_fields, List.length_map] at hj'
      rw [occurs_mapG]
      exact hu j p0 Δ0 ys0 hh0 hF0 j' hj hj' q hq

theorem scoped_mapG {ι : Nat → Nat} (hι : ∀ a b, a < b → ι a < ι b) {k : Nat} {d : Decl}
    (h : d.scoped k) : (d.mapG ι).scoped (ι k) := by
  refine ⟨fun p hp => ?_, fun C hC => ?_⟩
  · simp only [decl_mapG_params, teleMapG, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact globsBelow_mapG ι hι _ (h.1 q hq)
  · simp only [decl_mapG_ctors, List.mem_map] at hC
    obtain ⟨C, hC, rfl⟩ := hC
    have hs := h.2 C hC
    refine ⟨fun t ht => ?_, fun F hF => ?_⟩
    · simp only [ctor_mapG_result, List.mem_map] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      exact globsBelow_mapG ι hι _ (hs.1 t ht)
    · simp only [ctor_mapG_fields, List.mem_map] at hF
      obtain ⟨F, hF, rfl⟩ := hF
      have := hs.2 F hF
      cases F with
      | plain A l => exact globsBelow_mapG ι hι _ this
      | recur p Δ ys _ =>
        refine ⟨fun q hq => ?_, fun y hy => ?_⟩
        · simp only [teleMapG, List.mem_map] at hq
          obtain ⟨q, hq, rfl⟩ := hq
          exact globsBelow_mapG ι hι _ (this.1 q hq)
        · simp only [List.mem_map] at hy
          obtain ⟨y, hy, rfl⟩ := hy
          exact globsBelow_mapG ι hι _ (this.2 y hy)

/-- A member well formed over the smaller signature is well formed over the
larger one, renumbered. -/
theorem DeclWith.mapG {N : Nat} {sig' sig : Sig} {ι : Nat → Nat} (he : Embeds ι sig' sig) {k : Nat} {B : Block}
    {d : Decl} (w : DeclWith (Deriv N sig') k B d) :
    DeclWith (Deriv N sig) (ι k) (Block.mapG ι B) (d.mapG ι) where
  level_pos := w.level_pos
  uniform_le := by simpa using w.uniform_le
  params := by simpa using w.params.mapG (fun _ h => h.mapG he)
  fields C hC := by
    simp only [decl_mapG_ctors, List.mem_map] at hC
    obtain ⟨C, hC, rfl⟩ := hC
    have := (w.fields C hC).mapG (fun _ h => h.mapG he)
    rw [← paramCtx_mapG] at this
    exact this
  result C hC := by
    simp only [decl_mapG_ctors, List.mem_map] at hC
    obtain ⟨C, hC, rfl⟩ := hC
    have := (w.result C hC).mapG he
    simp only [Jdg.mapG, fieldCtx_mapG, paramVars_mapG, ← paramCtx_mapG] at this
    simpa using this
  unused C hC := by
    simp only [decl_mapG_ctors, List.mem_map] at hC
    obtain ⟨C, hC, rfl⟩ := hC
    exact recursiveUnused_mapG ι (w.unused C hC)
  inScope := scoped_mapG he.mono w.inScope

theorem atomSub_mapG (ι : Nat → Nat) (k u : Nat) (ats : List Nat) (n : Nat) :
    (atomSub k u ats n).mapG ι = atomSub (ι k) u ats n := by
  unfold atomSub
  split
  · simp [Tm.mapG, mapG_apps, paramVars_mapG, Glob.map]
  · rfl

theorem ctors_get_mapG_inv {ι : Nat → Nat} {d : Decl} {c : Nat} {C : Ctor} (h : (d.mapG ι).ctors[c]? = some C) :
    ∃ C₀, d.ctors[c]? = some C₀ ∧ C = C₀.mapG ι := by
  simp only [decl_mapG_ctors, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨C₀, h₀, rfl⟩ := h
  exact ⟨C₀, h₀, rfl⟩

theorem fields_get_mapG_inv {ι : Nat → Nat} {C : Ctor} {j : Nat} {F : Field} (h : (C.mapG ι).fields[j]? = some F) :
    ∃ F₀, C.fields[j]? = some F₀ ∧ F = F₀.mapG ι := by
  simp only [ctor_mapG_fields, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨F₀, h₀, rfl⟩ := h
  exact ⟨F₀, h₀, rfl⟩

/-- A nested occurrence well formed over the smaller signature is well
formed over the larger one, renumbered. -/
theorem NestWith.mapG {N : Nat} {sig' sig : Sig} {ι : Nat → Nat} (he : Embeds ι sig' sig) {k : Nat} {B : Block}
    {d : Decl} {M : Nest} {BI : Block} {dI : Decl} (w : NestWith (Deriv N sig') sig' k B d M BI dI) :
    NestWith (Deriv N sig) sig (ι k) (Block.mapG ι B) (d.mapG ι) (M.mapG ι) (Block.mapG ι BI) (dI.mapG ι) where
  data_lt := he.mono _ _ w.data_lt
  target := he.get _ _ w.target
  member := block_get_mapG ι w.member
  declared := by simp [w.declared]
  no_indices := by simpa using w.no_indices
  results C hC := by
    simp only [decl_mapG_ctors, List.mem_map] at hC
    obtain ⟨C, hC, rfl⟩ := hC
    simp [w.results C hC]
  own_indices := by simpa using w.own_indices
  level := by simpa using w.level
  args := by
    obtain ⟨ats, Ds, hats, hN, hsc, hty⟩ := w.args
    refine ⟨ats, Ds.map (Tm.mapG ι), fun p hp => ?_, ?_, fun D hD => ?_, ?_⟩
    · obtain ⟨dp, hp, hn, hu⟩ := hats p hp
      exact ⟨dp.mapG ι, block_get_mapG ι hp, by simp [hn], by simpa using hu⟩
    · simp only [Nest.mapG, hN, List.map_map, decl_mapG_uniform]
      refine List.map_congr_left fun D _ => ?_
      simp only [Function.comp, mapG_subst, atomSub_mapG]
    · simp only [List.mem_map] at hD
      obtain ⟨D, hD, rfl⟩ := hD
      exact globsBelow_mapG ι he.mono _ (hsc D hD)
    · have := hty.mapG he
      simp only [Jdg.mapG, List.map_append, List.map_map, List.map_nil] at this
      rw [paramCtx_mapG]
      simpa [Function.comp_def, Tm.mapG] using this
  ctors_length := by simpa using w.ctors_length
  ctors c C C' hC hC' := by
    obtain ⟨C₀, hC₀, rfl⟩ := ctors_get_mapG_inv hC
    obtain ⟨C₀', hC₀', rfl⟩ := ctors_get_mapG_inv hC'
    obtain ⟨hr, hl, hf⟩ := w.ctors c C₀ C₀' hC₀ hC₀'
    refine ⟨by simp [hr], by simpa using hl, fun j F F' hF hF' => ?_⟩
    obtain ⟨F₀, hF₀, rfl⟩ := fields_get_mapG_inv hF
    obtain ⟨F₀', hF₀', rfl⟩ := fields_get_mapG_inv hF'
    have := congrArg (Tm.mapG ι) (hf j F₀ F₀' hF₀ hF₀')
    rw [field_ty_mapG, mapG_substLUnder, field_ty_mapG] at this
    simpa [Nest.mapG] using this

/-- A block well formed over the smaller signature is well formed over the
larger one, renumbered. -/
theorem BlockWith.mapG {N : Nat} {sig' sig : Sig} {ι : Nat → Nat} (he : Embeds ι sig' sig) {k : Nat} {B : Block}
    (w : BlockWith (Deriv N sig') sig' k B) : BlockWith (Deriv N sig) sig (ι k) (Block.mapG ι B) where
  shared d hd d' hd' := by
    simp only [Block.mapG, List.mem_map] at hd hd'
    obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨d', hd', rfl⟩ := hd'
    obtain ⟨hu, hl, hp⟩ := w.shared d hd d' hd'
    refine ⟨by simpa using hu, by simpa using hl, ?_⟩
    simp only [decl_mapG_params, decl_mapG_uniform, ← teleMapG_take]
    rw [hp]
  decls d hd := by
    simp only [Block.mapG, List.mem_map] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    exact (w.decls d hd).mapG he
  nested d hd M hM := by
    simp only [Block.mapG, List.mem_map] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    simp only [decl_mapG_nest, Option.map_eq_some_iff] at hM
    obtain ⟨M, hM, rfl⟩ := hM
    obtain ⟨BI, dI, hw⟩ := w.nested d hd M hM
    exact ⟨_, _, hw.mapG he⟩

theorem mapG_id (t : Tm) : t.mapG id = t := by
  induction t with
  | glob g => cases g <;> rfl
  | _ => simp_all [Tm.mapG]

theorem map_eq_self {α : Type} {f : α → α} (hf : ∀ a, f a = a) : (l : List α) → l.map f = l
  | [] => rfl
  | a :: l => by rw [List.map_cons, hf a, map_eq_self hf l]

theorem decl_mapG_id (d : Decl) : d.mapG id = d := by
  have ht : ∀ Δ : List (Tm × Nat), teleMapG id Δ = Δ := map_eq_self fun p => by simp [mapG_id]
  have hk : ∀ hh : Option (Nat × Nat × List Tm), keyMapG id hh = hh := fun hh => by
    rcases hh with _ | ⟨kI, iI, Ds⟩ <;> simp [keyMapG, map_eq_self mapG_id]
  have hF : ∀ F : Field, F.mapG id = F := fun F => by
    cases F <;> simp [Field.mapG, ht, mapG_id, map_eq_self mapG_id, hk]
  have hC : ∀ C : Ctor, C.mapG id = C := fun C => by
    cases C; simp [Ctor.mapG, map_eq_self hF, map_eq_self mapG_id]
  have hN : ∀ N : Nest, N.mapG id = N := fun N => by
    cases N; simp [Nest.mapG, map_eq_self mapG_id]
  have hO : ∀ o : Option Nest, o.map (Nest.mapG id) = o := fun o => by cases o <;> simp [hN]
  cases d
  simp [Decl.mapG, ht, map_eq_self hC, hO]

theorem block_mapG_id (B : Block) : Block.mapG id B = B := map_eq_self decl_mapG_id B

/-- A prefix of a signature embeds in it, unrenumbered. -/
theorem Embeds.prefix (sig more : Sig) : Embeds id sig (sig ++ more) where
  mono _ _ h := h
  get k B h := by
    have hk : k < sig.length := (List.getElem?_eq_some_iff.1 h).1
    show (sig ++ more)[k]? = _
    rw [List.getElem?_append_left hk, h]
    congr 1
    exact (block_mapG_id B).symm
