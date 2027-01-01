module

public import Cardinals.Triples.UltraGraphs

/-!
# Hereditarily small labels in the collapsed ultrapower

The index sets and enumeration codes belong to the source model. A
downward closed list can repeat nodes. Neither the list nor the indexing
function has to be in the target. This is the membership half of the
comparison used for the old labels in the last row.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {k l n U A e f x X : V} (W : Witness k l n U)
include W

/-- Closure for a set covered by a definable list of length n. Values
outside A are allowed, including the case when A is empty. -/
theorem covered_mem (p : V → V) (defP : ℒₛₑₜ-function₁ p)
    (cover : ∀ a ∈ A, ∃ i ∈ n, p i = a)
    (vals : ∀ a ∈ A, a ∈ W.ultra.target W.well) :
    A ∈ W.ultra.target W.well := by
  by_cases ne : ∃ a, a ∈ A
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨s,hs,sel⟩ := bounded_choice n A (fun i y => p i ∈ A → p i = y)
      (by definability) (by
        intro i _
        by_cases h : p i ∈ A
        · exact ⟨_,h,fun _ => rfl⟩
        exact ⟨a,ha,fun hi => (h hi).elim⟩)
    have seq := W.sequence_closed hs (fun i hi =>
      vals _ (range_subset_of_mem_function hs _ (value_mem_range hs hi)))
    suffices range s = A from this ▸ W.ultra.range_mem W.well seq
    apply subset_antisymm (range_subset_of_mem_function hs)
    intro y hy
    obtain ⟨i,hi,rfl⟩ := cover y hy
    rw [sel i hi hy]
    exact value_mem_range hs hi
  · have emp : A = ∅ := by
      ext a
      simp [show a ∉ A from fun h => ne ⟨a,h⟩]
    rw [emp]
    exact (W.ultra.collapse_onto W.well _).mpr
      ⟨W.ultra.j ∅,W.fixed _ (W.first.1.toIsTransitive.mem_trans empty_mem_ω W.first.2.1)⟩

/-- Internal membership induction. At each stage the original list
covers the members of the node being reconstructed. -/
theorem hereditary_mem (cover : ∀ a ∈ X, ∃ i ∈ n, e ‘ i = a)
    (down : ∀ i ∈ X, ∀ z ∈ f ‘ i, ∃ j ∈ X, f ‘ j = z)
    (hx : ∃ i ∈ X, f ‘ i = x) : x ∈ W.ultra.target W.well := by
  refine set_induction (fun y => (∃ i ∈ X, f ‘ i = y) → y ∈ W.ultra.target W.well)
    (by definability) ?_ x hx
  rintro _ ih ⟨i,hi,rfl⟩
  apply W.covered_mem (fun j => f ‘ (e ‘ j)) (by definability)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := down i hi z hz
    obtain ⟨j,hj,rfl⟩ := cover a ha
    exact ⟨j,hj,rfl⟩
  exact fun z hz => ih z hz (down i hi z hz)

/-- The index set can be the last source cardinal itself. -/
theorem small_mem (small : ∃ f, (∀ i ∈ n, ∀ z ∈ f ‘ i, ∃ j ∈ n, f ‘ j = z) ∧
    ∃ i ∈ n, f ‘ i = x) : x ∈ W.ultra.target W.well := by
  obtain ⟨f,down,hx⟩ := small
  obtain ⟨e,he⟩ := Graph.exists_of_def n (fun a => a) (by definability)
  exact W.hereditary_mem (e := e.code) (fun i hi => ⟨i,hi,he i hi⟩) down hx

theorem graph_covered {g : V} (cover : ∀ a ∈ A, ∃ i ∈ n, e ‘ i = a)
    (args : ∀ a ∈ A, a ∈ W.ultra.target W.well)
    (funG : IsFunction g) (dom : domain g = A)
    (vals : ∀ a ∈ A, g ‘ a ∈ W.ultra.target W.well) :
    g ∈ W.ultra.target W.well := by
  have graph : g ∈ range g ^ A := dom ▸ isFunction_iff.mp funG
  apply W.covered_mem (fun i => ⟨e ‘ i,g ‘ (e ‘ i)⟩ₖ) (by definability)
  · intro z hz
    obtain ⟨a,ha,b,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp graph).1 z hz)
    obtain ⟨i,hi,rfl⟩ := cover a ha
    exact ⟨i,hi,by rw [value_eq graph hz]⟩
  intro z hz
  obtain ⟨a,ha,b,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp graph).1 z hz)
  rw [← value_eq graph hz]
  exact W.ultra.pair_mem W.well (args _ ha) (vals _ ha)

/-- The embedding graph on a covered family. There is no size
restriction on the individual images or their transitive closures. -/
theorem image_graph_covered (cover : ∀ a ∈ A, ∃ i ∈ n, e ‘ i = a)
    (args : ∀ a ∈ A, a ∈ W.ultra.target W.well) :
    ∃ g ∈ W.ultra.target W.well, IsFunction g ∧ domain g = A ∧ ∀ a ∈ A, g ‘ a = W.J a := by
  obtain ⟨g,hg,dom,eq⟩ := W.ultra.image_graph W.well A
  refine ⟨g,W.graph_covered cover args hg dom ?_,hg,dom,eq⟩
  intro a ha
  rw [eq _ ha]
  exact (W.ultra.collapse_onto W.well _).mpr ⟨W.ultra.j a,rfl⟩

/-- Both the old family and G* are in the target. The same address
space X can be reused with a different downward closed list at each label. -/
theorem family_and_graph {d : V} (indices : ∀ a ∈ X, ∃ i ∈ n, d ‘ i = a)
    (cover : ∀ a ∈ A, ∃ i ∈ n, e ‘ i = a)
    (small : ∀ x ∈ A, ∃ f, (∀ i ∈ X, ∀ z ∈ f ‘ i, ∃ j ∈ X, f ‘ j = z) ∧
      ∃ i ∈ X, f ‘ i = x) :
    A ∈ W.ultra.target W.well ∧
      ∃ g ∈ W.ultra.target W.well, IsFunction g ∧ domain g = A ∧ ∀ a ∈ A, g ‘ a = W.J a := by
  have args (x : V) (hx : x ∈ A) : x ∈ W.ultra.target W.well := by
    obtain ⟨_,down,hit⟩ := small x hx
    exact W.hereditary_mem indices down hit
  exact ⟨W.covered_mem (fun i => e ‘ i) (by definability) cover args,
    W.image_graph_covered cover args⟩

end Cardinals.Triples.Huge.Witness
end
