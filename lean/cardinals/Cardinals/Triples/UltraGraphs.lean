module

public import Cardinals.Triples.UltraSequences

/-! The graph required for the last row of the upper construction.
A source enumeration of the domain gives a sequence of ordered pairs in
the target. Closure places this sequence, hence its range, in the target.
The individual image values need no size bound. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k l n A e g : V}

namespace Ultra
variable (h : Ultra I U) (well : IsWellFoundedRel (fun _ => True) (Below U))
include h well

theorem pair_mem {x y : V} (hx : x ∈ h.target well) (hy : y ∈ h.target well) :
    ⟨x,y⟩ₖ ∈ h.target well := by
  obtain ⟨a,rfl⟩ := (h.collapse_onto well _).mp hx
  obtain ⟨b,rfl⟩ := (h.collapse_onto well _).mp hy
  exact (h.collapse_onto well _).mpr ⟨_,h.collapse_kpair well a b⟩

theorem range_mem {f : V} (hf : f ∈ h.target well) : range f ∈ h.target well := by
  obtain ⟨F,rfl⟩ := (h.collapse_onto well _).mp hf
  apply (h.collapse_onto well _).mpr
  refine ⟨range F,mem_ext_iff.mpr ?_⟩
  intro y
  rw [h.collapse_down,mem_range_iff]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,ha⟩ := mem_range_iff.mp hb
    exact ⟨h.collapse well a, by rw [← h.collapse_kpair,h.collapse_mem]; exact ha⟩
  · rintro ⟨x,hx⟩
    have pair := h.transitive well hf hx
    have xy := h.transitive well pair (show ({x,y} : V) ∈ ⟨x,y⟩ₖ by simp [kpair])
    obtain ⟨a,rfl⟩ := (h.collapse_onto well x).mp (h.transitive well xy (by simp))
    obtain ⟨b,rfl⟩ := (h.collapse_onto well y).mp (h.transitive well xy (by simp))
    rw [← h.collapse_kpair,h.collapse_mem] at hx
    exact ⟨b,mem_range_iff.mpr ⟨a,hx⟩,rfl⟩

end Ultra

namespace Witness
variable (W : Witness k l n U)
include W

/-- A function on a domain enumerated by n belongs to the target if both
the arguments and the values belong individually to the target. -/
theorem graph_mem (enum : Bij e n A) (args : ∀ a ∈ A, a ∈ W.ultra.target W.well)
    (funG : IsFunction g) (dom : domain g = A)
    (vals : ∀ a ∈ A, g ‘ a ∈ W.ultra.target W.well) :
    g ∈ W.ultra.target W.well := by
  let p (i : V) := ⟨e ‘ i,g ‘ (e ‘ i)⟩ₖ
  obtain ⟨s,hs⟩ := Graph.exists_of_def n p (by unfold p; definability)
  obtain ⟨Y,seq⟩ := s.total
  have tgt : s.code ∈ W.ultra.target W.well := by
    apply W.sequence_closed seq
    intro i hi
    change s.read i ∈ _
    rw [hs _ hi]
    exact W.ultra.pair_mem W.well (args _ (enum.into hi)) (vals _ (enum.into hi))
  have hg : g ∈ range g ^ A := dom ▸ isFunction_iff.mp funG
  suffices range s.code = g from this ▸ W.ultra.range_mem W.well tgt
  ext z
  rw [mem_range_iff]
  constructor
  · rintro ⟨i,hi⟩
    have ind := (mem_of_mem_functions seq hi).1
    have eq := (hs _ ind).symm.trans (value_eq seq hi)
    exact eq ▸ (Cardinals.Triples.Positive.at_argument hg (enum.into ind)).1
  · intro hz
    obtain ⟨a,ha,b,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hg).1 z hz)
    obtain ⟨i,hi,rfl⟩ := enum.onto ha
    have eq : s.code ‘ i = ⟨e ‘ i,b⟩ₖ := by
      change s.read i = _
      rw [hs _ hi]
      unfold p
      rw [value_eq hg hz]
    exact ⟨i,eq ▸ (Cardinals.Triples.Positive.at_argument seq hi).1⟩

/-- The entire restriction of the embedding to A is a single set of the
target. This is the graph G* in the upper argument when A is the family
at width n+1. -/
theorem image_graph_mem (enum : Bij e n A) (args : ∀ a ∈ A, a ∈ W.ultra.target W.well) :
    ∃ g ∈ W.ultra.target W.well, IsFunction g ∧ domain g = A ∧ ∀ a ∈ A, g ‘ a = W.J a := by
  obtain ⟨g,hg,dom,eq⟩ := W.ultra.image_graph W.well A
  refine ⟨g,W.graph_mem enum args hg dom ?_,hg,dom,eq⟩
  intro a ha
  rw [eq _ ha]
  exact (W.ultra.collapse_onto W.well _).mpr ⟨W.ultra.j a,rfl⟩

end Witness
end Cardinals.Triples.Huge
end
