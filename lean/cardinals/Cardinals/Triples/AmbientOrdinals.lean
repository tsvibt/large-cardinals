module

public import Cardinals.Triples.Twins

/-! Pass indiscernibility to the ordinal heights in the ambient Zermelo model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The comparison is over every member of A and uses the full ambient language. -/
structure TwinRegions (A D : V) : Prop where
  twins : Cardinals.Twins A D
  below : A ∈ D
  transitive : IsTransitive A
  power : ∀ x ∈ A, ℘ x ∈ A
  infinity : ω ∈ A

namespace TwinRegions
variable {A D : V}

def height (x : V) := SetTheory.sep x IsOrdinal

@[simp] theorem mem_height {x y : V} : y ∈ height x ↔ y ∈ x ∧ IsOrdinal y := by
  simp [height]

def atHeight {n : ℕ} (φ : SetTheorySemisentence (n+1)) : SetTheorySemisentence (n+1) :=
  ∃¹ ((“∀ x, x ∈ #1 ↔ x ∈ #2 ∧ !IsOrdinal.dfn x” : SetTheorySemisentence (n+2)) ⋏
    (φ ⇜ (#0 :> (#·.succ.succ))))

theorem atHeight_iff {n : ℕ} (φ : SetTheorySemisentence (n+1)) (e : Fin n → V) (x : V) :
    (V ⊧/(x :> e) (atHeight φ)) ↔ (V ⊧/(height x :> e) φ) := by
  change Semiformula.Eval (x :> e) Empty.elim _ ↔ Semiformula.Eval _ Empty.elim _
  simp [atHeight]
  constructor
  · rintro ⟨z,hz,h⟩
    have eq : z = height x := mem_ext_iff.mpr fun y => (hz y).trans mem_height.symm
    exact eq ▸ h
  exact fun h => ⟨height x,fun _ => mem_height,h⟩

variable (h : TwinRegions A D)
include h

theorem compare {n : ℕ} (φ : SetTheorySemisentence (n+1)) (e : Fin n → V)
    (he : ∀ i, e i ∈ A) :
    (V ⊧/(height A :> e) φ) ↔ (V ⊧/(height D :> e) φ) := by
  rw [← atHeight_iff,← atHeight_iff]
  exact h.twins _ _ he

theorem indiscernible : Cardinals.Twins (height A) (height D) :=
  fun _ φ e he => h.compare φ e (fun i => (mem_height.mp (he i)).1)

theorem ordinal : IsOrdinal (height A) := by
  apply IsOrdinal.of_transitive_of_isOrdinal
  · constructor
    intro x hx y hy
    obtain ⟨o,ord⟩ := mem_height.mp hx
    exact mem_height.mpr ⟨h.transitive.transitive x o y hy,IsOrdinal.of_mem hy⟩
  exact fun x hx => (mem_height.mp hx).2

theorem larger_transitive : IsTransitive D := by
  have p := h.twins IsTransitive.dfn ![] (fun i => Fin.elim0 i)
  simpa using p.mp (by simpa using h.transitive)

theorem larger_power : ∀ x ∈ D, ℘ x ∈ D := by
  have t := h.twins f“a. ∀ x ∈ a, !power.dfn x ∈ a” ![] (fun i => Fin.elim0 i)
  simpa using t.mp (by simpa using h.power)

theorem lt : height A ∈ height D := by
  have sub : height A ⊆ A := fun _ u => (mem_height.mp u).1
  exact mem_height.mpr ⟨h.larger_transitive.transitive _ (h.larger_power _ h.below) _
    (mem_power_iff.mpr sub),h.ordinal⟩

theorem omega_mem : ω ∈ height A := mem_height.mpr ⟨h.infinity,inferInstance⟩
end TwinRegions

end Cardinals.Triples
end
