module

public import Cardinals.Triples.ConstructOps
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-! Hereditary membership in a definable class. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

open FFL.FirstOrder.SetTheory.TransitiveClosure

variable {V : Type*} [SetStructure V] {C : V → Prop} {x y : V}

/-- A single transitive set witnesses membership of x and its descendants
in the class. -/
def Hered (C : V → Prop) (x : V) :=
  ∃ T : V, IsTransitive T ∧ x ∈ T ∧ ∀ u ∈ T, C u

namespace Hered

theorem self (h : Hered C x) : C x := by
  obtain ⟨_,_,hx,hit⟩ := h
  exact hit _ hx

theorem mem (h : Hered C x) (hy : y ∈ x) : Hered C y := by
  obtain ⟨T,t,hx,hit⟩ := h
  exact ⟨T,t,t.transitive x hx _ hy,hit⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem definable (defC : ℒₛₑₜ-predicate C) : ℒₛₑₜ-predicate (Hered C) := by
  unfold Hered
  definability

/-- Separate the hereditary part of the transitive closure, then add x.
This avoids selecting one transitive witness for each member of x. -/
theorem of_mem (defC : ℒₛₑₜ-predicate C) (hx : C x) (h : ∀ y ∈ x, Hered C y) :
    Hered C x := by
  obtain ⟨D,hd⟩ := separation_exists (transClosure x) (Hered C) (definable defC)
  refine ⟨D ∪ {x},?_,by simp,?_⟩
  · constructor
    intro y hy z hz
    rw [mem_union_iff,mem_singleton_iff] at hy
    suffices z ∈ D from mem_union_iff.mpr (.inl this)
    rcases hy with hD | rfl
    · obtain ⟨yt,hy⟩ := (hd _).mp hD
      exact (hd z).mpr ⟨isTransitive_transClosure.transitive _ yt _ hz,hy.mem hz⟩
    exact (hd z).mpr ⟨self_subset_transClosure _ hz,h z hz⟩
  intro u hu
  rw [mem_union_iff,mem_singleton_iff] at hu
  rcases hu with hD | rfl
  · exact ((hd _).mp hD).2.self
  exact hx

theorem two (defC : ℒₛₑₜ-predicate C) (dbl : ∀ x y : V, C x → C y → C (doubleton x y))
    (hx : Hered C x) (hy : Hered C y) : Hered C (doubleton x y) := by
  refine of_mem defC (dbl x y hx.self hy.self) ?_
  intro a ha
  rcases mem_doubleton_iff.mp ha with rfl | rfl
  · exact hx
  exact hy

theorem pair (defC : ℒₛₑₜ-predicate C) (dbl : ∀ x y : V, C x → C y → C (doubleton x y))
    (hx : Hered C x) (hy : Hered C y) : Hered C ⟨x,y⟩ₖ := by
  simp only [kpair,pair_eq_doubleton]
  simp only [SetTheory.singleton_def]
  exact two defC dbl (two defC dbl hx hx) (two defC dbl hx hy)

theorem left (h : Hered C ⟨x,y⟩ₖ) : Hered C x :=
  (h.mem (show doubleton x y ∈ ⟨x,y⟩ₖ by simp [kpair,pair_eq_doubleton])).mem (by simp)

theorem right (h : Hered C ⟨x,y⟩ₖ) : Hered C y :=
  (h.mem (show doubleton x y ∈ ⟨x,y⟩ₖ by simp [kpair,pair_eq_doubleton])).mem (by simp)

end Hered

end Cardinals.Triples.Construct
end
