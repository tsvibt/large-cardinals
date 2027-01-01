module

public import Cardinals.Triples.UltraImages

/-! Closure under every source-model sequence of length ν with values in
the collapsed target. Collection and choice produce a source set of codes
for the representatives. The increasing enumeration of the seed then puts
the sequence in its original order. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge
open Collapse

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k l n : V}

theorem graphs_equal {f g X Y : V} (hf : f ∈ X ^ n) (hg : g ∈ Y ^ n)
    (eq : ∀ a ∈ n, f ‘ a = g ‘ a) : f = g := by
  have sub {p q R S : V} (hp : p ∈ R ^ n) (hq : q ∈ S ^ n)
      (e : ∀ a ∈ n, p ‘ a = q ‘ a) : p ⊆ q := by
    intro z hz
    obtain ⟨a,ha,b,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hp).1 z hz)
    rw [← value_eq hp hz,e _ ha]
    exact (Cardinals.Triples.Positive.at_argument hq ha).1
  exact subset_antisymm (sub hf hg eq) (sub hg hf (fun a ha => (eq a ha).symm))

namespace Witness
variable (W : Witness k l n U)
include W

/-- The actual sequence graph belongs to the collapsed target. The range
bound X need only be a source set. -/
theorem sequence_closed {f X : V} (hf : f ∈ X ^ n)
    (values : ∀ a ∈ n, f ‘ a ∈ W.ultra.target W.well) :
    f ∈ W.ultra.target W.well := by
  let h := W.ultra
  let c := h.collapse W.well
  let R (a z : V) := Maps (℘ n) U z (f ‘ a)
  obtain ⟨_,F,_,pick⟩ := internal_choice n R (by unfold R; definability)
  have codes (a : V) (ha : a ∈ n) : ∃ r : Graph (℘ n), F ‘ a = r.code ∧ c (h.mk r) = f ‘ a := by
    have m : Maps (℘ n) U (F ‘ a) (f ‘ a) := pick _ ha (values a ha)
    obtain ⟨T,_,v,_⟩ := id m
    let r : Graph (℘ n) := ⟨F ‘ a,T,v⟩
    exact ⟨r,rfl,(maps_eq h W.well (h.collapse_maps W.well r) m).mpr
      (h.all_large (fun _ _ => rfl))⟩
  obtain ⟨e,bij,inc,assemble⟩ := W.closure
  obtain ⟨g,p⟩ := assemble F
  obtain ⟨Y,hg⟩ := g.total
  have dom : c (h.j l) = n := W.image_middle
  have graph : c g.code ∈ (c Y) ^ n := by
    have a : c g.code ∈ (c Y) ^ (c (h.j l)) := h.collapse_fun W.well hg
    rwa [dom] at a
  apply (h.collapse_onto W.well f).mpr
  refine ⟨g.code,graphs_equal graph hf ?_⟩
  intro a ha
  obtain ⟨r,er,cr⟩ := codes a ha
  obtain ⟨x,hx,ex⟩ := bij.onto ((W.seed_iff _).mpr ⟨a,ha,rfl⟩)
  have ca := h.enum_eq W.well W.last.1 W.middle_image.1 bij inc W.seed_iff a ha x hx ex
  calc
    (c g.code) ‘ a = (c g.code) ‘ (c x) := congrArg (value (c g.code)) ca.symm
    _ = c (g.read x) := h.collapse_eval W.well hg hx
    _ = c (h.mk r) := congrArg c (p x hx a ha ex r er)
    _ = f ‘ a := cr

/-- Equivalent formulation with the domain condition on a function graph. -/
theorem sequence_mem {f : V} (hf : IsFunction f) (dom : domain f = n)
    (values : ∀ a ∈ n, f ‘ a ∈ W.ultra.target W.well) :
    f ∈ W.ultra.target W.well :=
  W.sequence_closed (X := range f) (dom ▸ isFunction_iff.mp hf) values

end Witness
end Cardinals.Triples.Huge
end
