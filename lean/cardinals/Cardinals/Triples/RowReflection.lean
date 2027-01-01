module

public import Cardinals.Triples.RowSchemes

/-!
# Reflecting a collecting row at two cutoffs

In the larger segment, the smaller segment itself is a collecting
row. Only the two relations for literal membership and a supplied
matrix are needed in the elementary comparison. The formula checked
here is fixed, while the supplied matrix may be nonstandard.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection

variable {X C : Type*}

namespace Rows

inductive Symbol : ℕ → Type
  | edge : Symbol 2
  | test : Symbol 2

abbrev language : Language where
  Func _ := Empty
  Rel := Symbol

variable {Y K : Type*} {F : Rows X C} {G : Rows Y K}

@[instance_reducible] def expansion (F : Rows X C) (P : X → X → Prop) : Tarski.Structure language X where
  func _ f := Empty.elim f
  rel _ r := match r with
    | Symbol.edge => fun v => F.E (v 0) (v 1)
    | Symbol.test => fun v => P (v 0) (v 1)

def holds (F : Rows X C) (P : X → X → Prop) {n : ℕ}
    (φ : Semisentence language n) (v : Fin n → X) :=
  Semiformula.Evalb (s := F.expansion P) v φ

def atom {n : ℕ} (r : Symbol 2) (i j : Fin n) : Semisentence language n :=
  Semiformula.rel (L := language) (arity := 2) r ![.bvar i,.bvar j]

def collecting : Semisentence language 1 :=
  ∃¹ ∀¹ (Semiformula.nrel (L := language) (arity := 2) Symbol.edge ![.bvar 0,.bvar 2] ⋎
    (∃¹ (atom .edge 0 2 ⋏ atom .test 1 0)))

theorem collecting_iff (P : X → X → Prop) (b : X) :
    F.holds P collecting ![b] ↔ F.Collects b P := by
  change (∃ r, ∀ x, ¬ F.E x b ∨ ∃ y, F.E y r ∧ P x y) ↔ _
  simp only [Collects,or_iff_not_imp_left,not_not]

structure Cut (F : Rows X C) (G : Rows Y K) where
  map : X → Y
  point : K
  image : ∀ y, G.Low point y ↔ ∃ x, map x = y
  record : G.Row point (fun _ => True)

namespace Cut
variable (j : Cut F G) {P : X → X → Prop} {Q : Y → Y → Prop}

/-- Agreement in the two-relation reduct for the chosen matrix. -/
def Agrees (j : Cut F G) (P : X → X → Prop) (Q : Y → Y → Prop) :=
  ∀ {n : ℕ} (φ : Semisentence language n) (v : Fin n → X),
    F.holds P φ v ↔ G.holds Q φ (j.map ∘ v)

theorem edge (h : j.Agrees P Q) (x y : X) : F.E x y ↔ G.E (j.map x) (j.map y) :=
  by
    have e := h (atom .edge 0 1) ![x,y]
    simp [holds,atom,Semiformula.Evalb,Function.comp_def] at e
    exact e

theorem test (h : j.Agrees P Q) (x y : X) : P x y ↔ Q (j.map x) (j.map y) :=
  by
    have e := h (atom .test 0 1) ![x,y]
    simp [holds,atom,Semiformula.Evalb,Function.comp_def] at e
    exact e

theorem all_old (b : X) {y : Y} (e : G.E y (j.map b)) : ∃ x, j.map x = y :=
  (j.image _).mp (G.down e ((j.image _).mpr ⟨b,rfl⟩))

theorem collect (h : j.Agrees P Q) {b : X} (t : F.TotalOn b P) : F.Collects b P := by
  apply (collecting_iff P b).mp
  apply (h collecting ![b]).mpr
  have eq : j.map ∘ ![b] = ![j.map b] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [eq,collecting_iff]
  obtain ⟨r,_,spec⟩ := j.record
  refine ⟨r,?_⟩
  intro u e
  obtain ⟨x,rfl⟩ := j.all_old b e
  obtain ⟨y,f⟩ := t x ((j.edge h _ _).mpr e)
  exact ⟨_,(spec _).mpr ⟨(j.image _).mpr ⟨y,rfl⟩,trivial⟩,(j.test h _ _).mp f⟩

open FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}

def Compares (j : Cut F G) (p : F.Naming D R) (A : Logic ℒₛₑₜ M) :=
  ∀ t, IsSemiformula ℒₛₑₜ 2 t → ∀ u, ∃ Q, j.Agrees (p.two A t u) Q

theorem collection (p : F.Naming D R) (comp : j.Compares p A) : p.Collection A := by
  intro t ht u b _ total
  obtain ⟨Q,h⟩ := comp t ht u
  exact j.collect h total

end Cut
end Rows
end Cardinals.Triples.Selection
end
