module

public import Cardinals.Triples.AmbientOrdinals
public import Cardinals.Triples.TwinsTower

/-!
# Club reflection and diagonal iteration at the smaller region height
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.TwinRegions
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

variable {A D : V} (h : TwinRegions A D)
include h

theorem withSubsets : Twins.WithSubsets (height A) (height D) := by
  intro a ha y hy φ
  have old := (mem_height.mp ha).1
  have oldY := h.transitive.transitive _ (h.power a old) y (mem_power_iff.mpr hy)
  exact h.compare φ ![a,y] (Fin.cases old (Fin.cases oldY (fun j => Fin.elim0 j)))

/-- Apply this to any definably well-ordered class with set-sized initial
segments. All features refer to the ambient Zermelo structure. -/
theorem through_height (L : Twins.ClassOrder V) : L.Through (height A) (height A) := by
  have := h.ordinal
  exact L.diagonal h.indiscernible h.withSubsets h.lt h.omega_mem

theorem mahlo_obstructions (L : Twins.ClassOrder V) :
    L.Good (height A) ∧ ∀ C : V, L.Certified C → Club (height A) C → ∃ i ∈ C, L.Good i := by
  have := h.ordinal
  exact L.mahlo h.indiscernible h.withSubsets h.lt h.omega_mem

/-- The diagonal test itself holds unboundedly often below the smaller
height. No closure assumption on the certified class is needed. -/
theorem unbounded_diagonal (L : Twins.ClassOrder V) :
    ∀ a ∈ height A, ∃ i ∈ height A, a ∈ i ∧ L.Through i i := by
  intro a ha
  have step := h.indiscernible.one “k a. ∃ i ∈ k, a ∈ i ∧ !L.throughDef i i” ha
  simp [-mem_height] at step
  exact step.mpr ⟨_,h.lt,ha,h.through_height L⟩

/-- Moreover each certified club contains a point satisfying the diagonal
test, and such a point can be taken above any given old ordinal. -/
theorem club_diagonal (L : Twins.ClassOrder V) (c : L.Certified C) (club : Club (height A) C) :
    ∀ a ∈ height A, ∃ i ∈ C, a ∈ i ∧ L.Through i i := by
  intro a ha
  let χ : SetTheorySemisentence 2 := “i a. a ∈ i ∧ !L.throughDef i i”
  have χ_iff (i : V) : (V ⊧/![i,a] χ) ↔ a ∈ i ∧ L.Through i i := by simp [χ]
  obtain ⟨i,hi,yes⟩ := L.reflects_at h.indiscernible h.lt ha χ
    ((χ_iff _).mpr ⟨ha,h.through_height L⟩) c club
  exact ⟨i,hi,(χ_iff i).mp yes⟩

end Cardinals.Triples.TwinRegions
end
