module

public import Cardinals.Triples.ConstructOp

/-! Selecting the first sequence entry in each set by Separation. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {x f u t v p : V}

/-- A value rather than a position is returned. The sequence may repeat
values, and families may overlap. -/
def FirstValue (f u t : V) :=
  Seq f ∧ t ∈ u ∧ ∃ d ∈ lh f, f ‘ d = t ∧ ∀ b ∈ d, f ‘ b ∉ u

theorem FirstValue.in_range (h : FirstValue f u t) : t ∈ range f := by
  obtain ⟨s,_,d,hd,rfl,_⟩ := h
  exact mem_range_iff.mpr ⟨d,OrdinalRun.value_mem s hd⟩

theorem FirstValue.unique (ht : FirstValue f u t) (hv : FirstValue f u v) : t = v := by
  obtain ⟨_,tu,d,hd,rfl,first⟩ := ht
  obtain ⟨_,vu,e,he,rfl,least⟩ := hv
  rcases (isOrdinal_lh f).trichotomy d hd e he with lt | rfl | gt
  · exact (least d lt tu).elim
  · rfl
  exact (first e gt vu).elim

theorem firstValue_exists (s : Seq f) (hit : ∃ a ∈ u, a ∈ range f) :
    ∃ t, FirstValue f u t := by
  obtain ⟨d,hd⟩ := separation_exists (lh f) (fun b => f ‘ b ∈ u) (by definability)
  obtain ⟨a,ha,h⟩ := hit
  obtain ⟨b,hb⟩ := mem_range_iff.mp h
  have ne : IsNonempty d := ⟨b,(hd b).mpr ⟨s.lt_lh_iff.mpr (mem_domain_of_kpair_mem hb),
    by rw [OrdinalRun.value_of_mem s hb]; exact ha⟩⟩
  obtain ⟨i,hi,least⟩ := foundation d
  obtain ⟨len,entry⟩ := (hd i).mp hi
  exact ⟨_,s,entry,i,len,rfl,fun j hj e =>
    least j ((hd j).mpr ⟨(isOrdinal_lh f).transitive _ len _ hj,e⟩) hj⟩

def choiceGraph (x f : V) :=
  SetTheory.sep (x ×ˢ range f) (fun p => FirstValue f (kpair.π₁ p) (kpair.π₂ p))
    (by unfold FirstValue; definability)

theorem mem_choiceGraph_iff :
    p ∈ choiceGraph x f ↔ ∃ u ∈ x, ∃ t, p = ⟨u,t⟩ₖ ∧ FirstValue f u t := by
  rw [choiceGraph,mem_sep_iff,mem_prod_iff]
  constructor
  · rintro ⟨⟨u,hu,t,_,rfl⟩,h⟩
    exact ⟨u,hu,t,rfl,by simpa using h⟩
  rintro ⟨u,hu,t,rfl,h⟩
  exact ⟨⟨u,hu,t,h.in_range,rfl⟩,by simpa using h⟩

@[simp] theorem pair_choiceGraph_iff :
    ⟨u,t⟩ₖ ∈ choiceGraph x f ↔ u ∈ x ∧ FirstValue f u t := by
  rw [mem_choiceGraph_iff]
  constructor
  · rintro ⟨a,ha,b,e,first⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj e
    exact ⟨ha,first⟩
  exact fun h => ⟨u,h.1,t,rfl,h.2⟩

theorem choiceGraph_empty (s : ¬Seq f) : choiceGraph x f = ∅ := by
  apply mem_ext_iff.mpr
  intro p
  exact iff_of_false (fun h => by
    obtain ⟨_,_,_,_,first⟩ := mem_choiceGraph_iff.mp h
    exact s first.1) not_mem_empty

theorem choiceGraph_unique (s : Seq f) (hu : u ∈ x) (hit : ∃ a ∈ u, a ∈ range f) :
    ∃! t, ⟨u,t⟩ₖ ∈ choiceGraph x f := by
  obtain ⟨a,h⟩ := firstValue_exists s hit
  exact ⟨a,pair_choiceGraph_iff.mpr ⟨hu,h⟩,fun _ e => (pair_choiceGraph_iff.mp e).2.unique h⟩

theorem choiceGraph_spec (s : Seq f) (hits : ∀ u ∈ x, ∃ t ∈ u, t ∈ range f) :
    choiceGraph x f ∈ (⋃ˢ x) ^ x ∧
    (∀ u ∈ x, ∃! t, ⟨u,t⟩ₖ ∈ choiceGraph x f ∧ t ∈ u) ∧
    (∀ u ∈ x, (choiceGraph x f) ‘ u ∈ u) ∧
    ∀ p ∈ choiceGraph x f, ∃ u ∈ x, ∃ t ∈ u, p = ⟨u,t⟩ₖ := by
  have all (p) (h : p ∈ choiceGraph x f) : ∃ u ∈ x, ∃ t ∈ u, p = ⟨u,t⟩ₖ := by
    obtain ⟨u,hu,t,e,first⟩ := mem_choiceGraph_iff.mp h
    exact ⟨u,hu,t,first.2.1,e⟩
  have graph : choiceGraph x f ∈ (⋃ˢ x) ^ x := by
    apply mem_function.intro _ (fun u hu => choiceGraph_unique s hu (hits u hu))
    intro p h
    obtain ⟨u,hu,t,ht,rfl⟩ := all p h
    exact kpair_mem_iff.mpr ⟨hu,mem_sUnion_iff.mpr ⟨u,hu,ht⟩⟩
  refine ⟨graph,?_,?_,all⟩
  · intro u hu
    obtain ⟨t,ht,unique⟩ := choiceGraph_unique s hu (hits u hu)
    exact ⟨t,⟨ht,(pair_choiceGraph_iff.mp ht).2.2.1⟩,fun _ h => unique _ h.1⟩
  intro u hu
  exact (pair_choiceGraph_iff.mp (Positive.at_argument graph hu).1).2.2.1

end Cardinals.Triples.Construct
end
