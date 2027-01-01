module

public import Cardinals.Triples.InternalChains

/-!
# Label equality after command selection

A name can only be inspected by its cell, its numerical value at the bottom,
or a reading in one of the three argument positions. These observations
determine equality before quantifying over the resulting quotient. In
particular the congruence test makes sense without equality of raw labels.

The recording statement below applies separately to each supplied predicate.
No comprehension for arbitrary external subsets of the quotient is assumed.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection

structure LabelData (A C N : Type*) where
  data ::
  bottom : C
  cell : A → C
  number : A → N
  R : A → A → A → Prop

namespace LabelData

variable {A C N : Type*} (D : LabelData A C N)

def Interchange (x y : A) : Prop :=
  ∀ u v, (D.R x u v ↔ D.R y u v) ∧ (D.R u x v ↔ D.R u y v) ∧ (D.R u v x ↔ D.R u v y)

def same (x y : A) : Prop :=
  D.cell x = D.cell y ∧ (D.cell x = D.bottom → D.number x = D.number y) ∧ D.Interchange x y

theorem same_refl (x : A) : D.same x x :=
  ⟨rfl, fun _ => rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

theorem same_symm {x y : A} (h : D.same x y) : D.same y x :=
  ⟨h.1.symm, fun e => (h.2.1 (h.1.trans e)).symm, fun u v =>
    ⟨(h.2.2 u v).1.symm, (h.2.2 u v).2.1.symm, (h.2.2 u v).2.2.symm⟩⟩

theorem same_trans {x y z : A} (h : D.same x y) (k : D.same y z) : D.same x z :=
  ⟨h.1.trans k.1, fun e => (h.2.1 e).trans (k.2.1 (h.1.symm.trans e)), fun u v =>
    ⟨(h.2.2 u v).1.trans (k.2.2 u v).1,
     (h.2.2 u v).2.1.trans (k.2.2 u v).2.1,
     (h.2.2 u v).2.2.trans (k.2.2 u v).2.2⟩⟩

theorem congr {x y z x' y' z' : A} (hx : D.same x x') (hy : D.same y y') (hz : D.same z z') :
    D.R x y z ↔ D.R x' y' z' :=
  (hx.2.2 y z).1.trans ((hy.2.2 x' z).2.1.trans (hz.2.2 x' y').2.2)

def equiv : Setoid A where
  r := D.same
  iseqv := ⟨D.same_refl, D.same_symm, D.same_trans⟩

def Label := Quotient D.equiv

def mk (x : A) : D.Label := Quotient.mk D.equiv x

theorem surj (z : D.Label) : ∃ x, D.mk x = z := Quotient.exists_rep z

theorem mk_eq (x y : A) : D.mk x = D.mk y ↔ D.same x y :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

def qcell : D.Label → C :=
  Quotient.lift (s := D.equiv) D.cell fun _ _ h => h.1

def qnumber : D.Label → Option N := by
  classical
  refine Quotient.lift (s := D.equiv)
    (fun x => if D.cell x = D.bottom then some (D.number x) else none) ?_
  intro x y h
  by_cases hx : D.cell x = D.bottom
  · rw [ite_eq_left hx, ite_eq_left (h.1.symm.trans hx), h.2.1 hx]
  · rw [ite_eq_right hx, ite_eq_right fun hy => hx (h.1.trans hy)]

def qR : D.Label → D.Label → D.Label → Prop := by
  refine Quotient.lift (s := D.equiv) (fun x => Quotient.lift₂
    (s₁ := D.equiv) (s₂ := D.equiv) (D.R x) ?_) ?_
  · exact fun _ _ _ _ hy hz => propext (D.congr (D.same_refl _) hy hz)
  intro x x' hx
  funext y z
  obtain ⟨v, rfl⟩ := D.surj y
  obtain ⟨w, rfl⟩ := D.surj z
  exact propext (hx.2.2 v w).1

@[simp] theorem qcell_mk (x : A) : D.qcell (D.mk x) = D.cell x := rfl

theorem qnumber_bottom {x : A} (h : D.cell x = D.bottom) :
    D.qnumber (D.mk x) = some (D.number x) := by
  classical
  exact ite_eq_left h

theorem qnumber_other {x : A} (h : D.cell x ≠ D.bottom) :
    D.qnumber (D.mk x) = none := by
  classical
  exact ite_eq_right h

@[simp] theorem qR_mk (x y z : A) : D.qR (D.mk x) (D.mk y) (D.mk z) ↔ D.R x y z := Iff.rfl

/-- In the quotient all three slots, the cell and the partial numerical
observation jointly distinguish labels. -/
theorem qext {x y : D.Label} (hc : D.qcell x = D.qcell y)
    (hn : D.qnumber x = D.qnumber y)
    (hr : ∀ u v, (D.qR x u v ↔ D.qR y u v) ∧ (D.qR u x v ↔ D.qR u y v) ∧
      (D.qR u v x ↔ D.qR u v y)) : x = y := by
  obtain ⟨x, rfl⟩ := D.surj x
  obtain ⟨y, rfl⟩ := D.surj y
  change D.cell x = D.cell y at hc
  refine (D.mk_eq _ _).mpr ⟨hc, ?_, fun u v => hr (D.mk u) (D.mk v)⟩
  intro hx
  rw [D.qnumber_bottom hx, D.qnumber_bottom (hc.symm.trans hx)] at hn
  exact Option.some.inj hn

/-- The raw equality of bottom values is sufficient once common realizations
identify two presentations of the same bottom number in readings. -/
theorem bottom_eq (h : ∀ x y, D.cell x = D.bottom → D.cell y = D.bottom →
    D.number x = D.number y → D.Interchange x y)
    {x y : A} (hx : D.cell x = D.bottom) (hy : D.cell y = D.bottom) :
    D.mk x = D.mk y ↔ D.number x = D.number y :=
  (D.mk_eq x y).trans ⟨fun e => e.2.1 hx, fun e => ⟨hx.trans hy.symm, fun _ => e, h x y hx hy e⟩⟩

def Records (below : C → C → Prop) (c : C) (P : A → A → Prop) : Prop :=
  ∃ z, D.cell z = c ∧ ∀ x y, D.R z x y ↔ below (D.cell x) c ∧ below (D.cell y) c ∧ P x y

def QRecords (below : C → C → Prop) (c : C) (P : D.Label → D.Label → Prop) : Prop :=
  ∃ z, D.qcell z = c ∧ ∀ x y, D.qR z x y ↔ below (D.qcell x) c ∧ below (D.qcell y) c ∧ P x y

theorem records_iff (below : C → C → Prop) (c : C) (P : D.Label → D.Label → Prop) :
    D.Records below c (fun x y => P (D.mk x) (D.mk y)) ↔ D.QRecords below c P := by
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨D.mk z, hz, ?_⟩
    intro u v
    obtain ⟨x, rfl⟩ := D.surj u
    obtain ⟨y, rfl⟩ := D.surj v
    exact h x y
  rintro ⟨z, hz, h⟩
  obtain ⟨z, rfl⟩ := D.surj z
  exact ⟨z, hz, fun x y => h (D.mk x) (D.mk y)⟩

def Saturated (P : A → A → Prop) : Prop :=
  ∀ x y u v, D.same x u → D.same y v → (P x y ↔ P u v)

def descend (P : A → A → Prop) (h : D.Saturated P) : D.Label → D.Label → Prop :=
  Quotient.lift₂ (s₁ := D.equiv) (s₂ := D.equiv) P fun _ _ _ _ hx hy =>
    propext (h _ _ _ _ hx hy)

theorem records_descend {below : C → C → Prop} {c : C} {P : A → A → Prop}
    (h : D.Saturated P) (r : D.Records below c P) : D.QRecords below c (D.descend P h) :=
  (D.records_iff _ _ _).mp r

section Formulas

variable {L : Language} {ξ : Type*} {n : ℕ}
  [s : Tarski.Structure L A] [t : Tarski.Structure L D.Label]

/-- The atomic checks for a chosen first-order language on the label sort.
Equality on the source uses `same`, so the projection need not be injective. -/
structure Atoms : Prop where
  func : ∀ {k : ℕ} (f : L.Func k) (v : Fin k → A), D.mk (s.func f v) = t.func f (D.mk ∘ v)
  rel : ∀ {k : ℕ} (r : L.Rel k) (v : Fin k → A), t.rel r (D.mk ∘ v) ↔ s.rel r v

variable (h : D.Atoms (L := L))

include h

theorem val_mk (v : Fin n → A) (f : ξ → A) (u : Semiterm L ξ n) :
    u.val (D.mk ∘ v) (D.mk ∘ f) = D.mk (u.val v f) := by
  induction u with
  | bvar | fvar => rfl
  | func F w ih =>
    change t.func F (fun i => (w i).val (D.mk ∘ v) (D.mk ∘ f)) =
      D.mk (s.func F (fun i => (w i).val v f))
    rw [h.func]
    exact congrArg _ (funext ih)

/-- Standard formulas with arbitrary assignments of representatives. -/
theorem eval_mk (v : Fin n → A) (f : ξ → A) (φ : Semiformula L ξ n) :
    Semiformula.Eval (D.mk ∘ v) (D.mk ∘ f) φ ↔ Semiformula.Eval v f φ := by
  induction φ with
  | verum | falsum => exact Iff.rfl
  | rel r w =>
    rw [Semiformula.eval_rel', Semiformula.eval_rel']
    simp only [D.val_mk h]
    exact h.rel r _
  | nrel r w =>
    rw [Semiformula.eval_nrel', Semiformula.eval_nrel']
    simp only [D.val_mk h]
    exact not_congr (h.rel r _)
  | and _ _ l r => exact and_congr (l v) (r v)
  | or _ _ l r => exact or_congr (l v) (r v)
  | all φ ih =>
    change (∀ x, Semiformula.Eval (x :> D.mk ∘ v) (D.mk ∘ f) φ) ↔
      (∀ x, Semiformula.Eval (x :> v) f φ)
    constructor
    · intro a x
      exact (ih (x :> v)).mp (by rw [Matrix.comp_vecCons'']; exact a _)
    intro a x
    obtain ⟨x, rfl⟩ := D.surj x
    rw [← Matrix.comp_vecCons'']
    exact (ih _).mpr (a x)
  | exs φ ih =>
    change (∃ x, Semiformula.Eval (x :> D.mk ∘ v) (D.mk ∘ f) φ) ↔
      (∃ x, Semiformula.Eval (x :> v) f φ)
    constructor
    · rintro ⟨x, a⟩
      obtain ⟨x, rfl⟩ := D.surj x
      exact ⟨x, (ih (x :> v)).mp (by rw [Matrix.comp_vecCons'']; exact a)⟩
    rintro ⟨x, a⟩
    refine ⟨D.mk x, ?_⟩
    rw [← Matrix.comp_vecCons'']
    exact (ih _).mpr a

theorem eval_congr {v w : Fin n → A} {f g : ξ → A} (φ : Semiformula L ξ n)
    (hv : ∀ i, D.same (v i) (w i)) (hf : ∀ i, D.same (f i) (g i)) :
    Semiformula.Eval v f φ ↔ Semiformula.Eval w g φ := by
  have ev : D.mk ∘ v = D.mk ∘ w := funext fun i => (D.mk_eq _ _).mpr (hv i)
  have ef : D.mk ∘ f = D.mk ∘ g := funext fun i => (D.mk_eq _ _).mpr (hf i)
  rw [← D.eval_mk h, ← D.eval_mk h w g, ev, ef]

/-- A record for a formula on representatives yields a record for the same
formula on the label quotient, with its parameters projected. -/
theorem records_formula {below : C → C → Prop} {c : C} (f : ξ → A)
    (φ : Semiformula L ξ 2) (r : D.Records below c (fun x y => Semiformula.Eval ![x,y] f φ)) :
    D.QRecords below c (fun x y => Semiformula.Eval ![x,y] (D.mk ∘ f) φ) := by
  apply (D.records_iff _ _ _).mp
  obtain ⟨z, hz, hz'⟩ := r
  refine ⟨z, hz, fun x y => (hz' x y).trans ?_⟩
  have e : D.mk ∘ ![x,y] = ![D.mk x,D.mk y] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      obtain rfl := Subsingleton.elim i (0 : Fin 1)
      rfl
  dsimp only
  rw [← e, D.eval_mk h]

theorem comprehension {below : C → C → Prop} {c : C} (φ : Semiformula L ξ 2)
    (r : ∀ f, D.Records below c (fun x y => Semiformula.Eval ![x,y] f φ))
    (g : ξ → D.Label) : D.QRecords below c (fun x y => Semiformula.Eval ![x,y] g φ) := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (fun i => D.surj (g i))
  have hg : D.mk ∘ f = g := funext hf
  rw [← hg]
  exact D.records_formula h f φ (r f)

end Formulas

/-- When only some codes name labels, use quantifiers restricted to names
for interchangeability. The cell and number functions may have arbitrary
default values on unused codes. -/
def restrict (P : A → Prop) : LabelData (Subtype P) C N where
  bottom := D.bottom
  cell x := D.cell x
  number x := D.number x
  R x y z := D.R x y z

def sameOn (P : A → Prop) (x y : A) : Prop :=
  D.cell x = D.cell y ∧ (D.cell x = D.bottom → D.number x = D.number y) ∧
  ∀ u v, P u → P v → (D.R x u v ↔ D.R y u v) ∧ (D.R u x v ↔ D.R u y v) ∧
    (D.R u v x ↔ D.R u v y)

theorem sameOn_iff (P : A → Prop) (x y : Subtype P) :
    D.sameOn P x y ↔ (D.restrict P).mk x = (D.restrict P).mk y := by
  rw [(D.restrict P).mk_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, fun u v => h.2.2 u v u.2 v.2⟩,
    fun h => ⟨h.1, h.2.1, fun u v hu hv => h.2.2 ⟨u,hu⟩ ⟨v,hv⟩⟩⟩

section Arithmetic

variable {M : Type*} [ORingStructure M] (E : LabelData M M M)

/-- The test for label equality can be expressed over raw names. -/
theorem same_def (hc : ℒₒᵣ-function₁ E.cell) (hn : ℒₒᵣ-function₁ E.number)
    (hr : ℒₒᵣ-relation₃ E.R) : ℒₒᵣ-relation E.same := by
  unfold same Interchange
  definability

theorem sameOn_def {P : M → Prop} (dp : ℒₒᵣ-predicate P)
    (hc : ℒₒᵣ-function₁ E.cell) (hn : ℒₒᵣ-function₁ E.number)
    (hr : ℒₒᵣ-relation₃ E.R) : ℒₒᵣ-relation (E.sameOn P) := by
  unfold sameOn
  definability

end Arithmetic
end LabelData
end Cardinals.Triples.Selection
end
