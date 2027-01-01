module

public import Cardinals.Triples.ConstructHeredity

/-! Hereditary closure under the basic operations and under graphs of earlier values. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {C : V → Prop} {x y z s : V}

namespace Hered

theorem ordinal (ord : ∀ a : V, IsOrdinal a → C a) (o : IsOrdinal x) : Hered C x := by
  refine ⟨succ x,inferInstance,by simp,fun a ha => ?_⟩
  exact ord a (IsOrdinal.of_mem ha)

theorem seq (defC : ℒₛₑₜ-predicate C) (ord : ∀ a : V, IsOrdinal a → C a)
    (dbl : ∀ a b : V, C a → C b → C (doubleton a b)) (hs : Seq s)
    (cs : C s) (values : ∀ a ∈ lh s, Hered C (s ‘ a)) : Hered C s := by
  refine of_mem defC cs ?_
  intro p hp
  have := hs.IsFunction
  obtain ⟨a,b,rfl⟩ := IsFunction.mem_eq_kpair hp
  have ha := hs.lt_lh_iff.mpr (mem_domain_of_kpair_mem hp)
  have hb := values a ha
  rw [OrdinalRun.value_of_mem hs hp] at hb
  exact pair defC dbl (ordinal ord (Seq.isOrdinal_of_mem_lh ha)) hb

theorem range (defC : ℒₛₑₜ-predicate C) (hs : Seq s) (cs : C (SetTheory.range s))
    (values : ∀ a ∈ lh s, Hered C (s ‘ a)) : Hered C (SetTheory.range s) := by
  refine of_mem defC cs ?_
  intro b hb
  obtain ⟨a,hit⟩ := mem_range_iff.mp hb
  have ha := hs.lt_lh_iff.mpr (mem_domain_of_kpair_mem hit)
  rw [← OrdinalRun.value_of_mem hs hit]
  exact values a ha

end Hered

/-- The only extra requirement on C in this lemma is closure under
doubletons. Ordinal closure is used separately for history graphs. -/
theorem hered_basicOps (defC : ℒₛₑₜ-predicate C)
    (dbl : ∀ a b : V, C a → C b → C (doubleton a b))
    (hx : Hered C x) (hy : Hered C y) (hz : C z) {o : Operation}
    (ho : o ∈ basicOps) (hit : V ⊧/![x,y,z] o.form) : Hered C z := by
  simp only [basicOps,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [doubletonOp_iff] at hit
    rw [hit]
    exact Hered.two defC dbl hx hy
  · refine Hered.of_mem defC hz ?_
    intro t ht
    rw [(sUnionOp_iff _ _ _).mp hit] at ht
    obtain ⟨u,hu,h⟩ := mem_sUnion_iff.mp ht
    exact (hx.mem hu).mem h
  · refine Hered.of_mem defC hz ?_
    intro t ht
    rw [(prodOp_iff _ _ _).mp hit] at ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp ht
    exact Hered.pair defC dbl (hx.mem ha) (hy.mem hb)
  · refine Hered.of_mem defC hz ?_
    intro t ht
    rw [(diffOp_iff _ _ _).mp hit] at ht
    exact hx.mem (mem_sdiff_iff.mp ht).1
  · refine Hered.of_mem defC hz ?_
    intro t ht
    rw [(domainOp_iff _ _ _).mp hit] at ht
    obtain ⟨b,hb⟩ := mem_domain_iff.mp ht
    exact (hx.mem hb).left
  refine Hered.of_mem defC hz ?_
  intro t ht
  rw [(memOp_iff _ _ _).mp hit] at ht
  obtain ⟨a,ha,b,hb,rfl,_⟩ := mem_memRel_iff.mp ht
  exact Hered.pair defC dbl (hx.mem ha) (hx.mem hb)

end Cardinals.Triples.Construct
end
