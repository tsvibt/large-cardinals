module

public import Cardinals.Triples.RunAbsolutePairs

/-! Absoluteness of sequence operations under the initial inclusion. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.AmbientPair

set_option maxHeartbeats 2500000

variable {U W : Type} {Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

theorem empty_eq : i ∅ = (∅ : Q) := by
  apply mem_ext_iff.mpr
  intro t
  refine iff_of_false (fun h => ?_) not_mem_empty
  obtain ⟨x,hx,_⟩ := p.initial _ h
  exact not_mem_empty hx

theorem succ_eq (x : W) : i (SetTheory.succ x) = SetTheory.succ (i x) := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_succ_iff]
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := p.initial _ h
    exact (mem_succ_iff.mp hy).imp (congrArg i) (p.membership _ _).mpr
  rintro (rfl | hx)
  · exact (p.membership _ _).mpr (mem_succ_self x)
  obtain ⟨y,hy,rfl⟩ := p.initial _ hx
  exact (p.membership _ _).mpr (mem_succ_iff.mpr (.inr hy))

theorem inductive_iff (x : W) : IsInductive (i x) ↔ IsInductive x := by
  unfold IsInductive
  rw [← p.empty_eq,p.membership]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro g u hu
    rw [← p.membership,p.succ_eq]
    exact g _ ((p.membership _ _).mpr hu)
  intro g y hy
  obtain ⟨u,hu,rfl⟩ := p.initial _ hy
  rw [← p.succ_eq,p.membership]
  exact g u hu

theorem omega_eq : i ω = (ω : Q) := by
  have hd : (ω : Q) ∈ D := p.regions.larger_transitive.transitive _
    p.regions.below _ p.regions.infinity
  obtain ⟨o,e⟩ := (p.code _).mp hd
  apply subset_antisymm _ ((p.inductive_iff _).mpr ω_isInductive).ω_subset
  rw [← e,p.subset_iff]
  exact ((p.inductive_iff o).mp (by rw [e]; exact ω_isInductive)).ω_subset

theorem function_mem (f X Y : W) : i f ∈ i Y ^ i X ↔ f ∈ Y ^ X := by
  rw [mem_function_iff,mem_function_iff,← p.map_prod,p.subset_iff]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro total x hx
    obtain ⟨y,hy,un⟩ := total _ ((p.membership _ _).mpr hx)
    obtain ⟨v,rfl⟩ := (p.components hy).2
    exact ⟨v,(p.pair_mem _ _ _).mp hy,fun z hz => p.injective (un _ ((p.pair_mem _ _ _).mpr hz))⟩
  intro total x hx
  obtain ⟨u,hu,rfl⟩ := p.initial _ hx
  obtain ⟨v,hv,un⟩ := total _ hu
  refine ⟨i v,(p.pair_mem _ _ _).mpr hv,?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := (p.components hz).2
  exact congrArg i (un t ((p.pair_mem _ _ _).mp hz))

theorem function_iff (f : W) : IsFunction (i f) ↔ IsFunction f := by
  rw [isFunction_iff,isFunction_iff,← p.domain_eq,← p.range_eq,p.function_mem]

theorem seq_iff (f : W) : Seq (i f) ↔ Seq f := by
  rw [Seq.seq_iff,Seq.seq_iff,p.function_iff,← p.domain_eq,Higher.ordinal_iff p]

theorem lh_eq (f : W) : i (lh f) = lh (i f) := by
  by_cases h : Seq f
  · rw [← h.domain_eq,p.domain_eq,((p.seq_iff _).mpr h).domain_eq]
  rw [lh_prop_of_not_seq h,lh_prop_of_not_seq (mt (p.seq_iff f).mp h)]
  exact p.empty_eq

theorem inter_eq (x y : W) : i (x ∩ y) = i x ∩ i y := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_inter_iff]
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := p.initial _ h
    rw [p.membership,p.membership]
    exact mem_inter_iff.mp hu
  rintro ⟨hx,hy⟩
  obtain ⟨v,hv,rfl⟩ := p.initial _ hx
  exact (p.membership _ _).mpr (mem_inter_iff.mpr ⟨hv,(p.membership _ _).mp hy⟩)

theorem restrict_eq (f b : W) : i (f ↾ b) = ((i f) ↾ (i b)) := by
  unfold restrict
  rw [p.inter_eq,p.map_prod,p.range_eq]

theorem value_eq (f b : W) : i (f ‘ b) = (i f) ‘ (i b) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro hit
    obtain ⟨x,hx,rfl⟩ := p.initial _ hit
    simp only [value,mem_sep_iff,mem_sUnion_iff,mem_range_iff] at hx ⊢
    obtain ⟨_,y,hy,hyf⟩ := hx
    have hit := (p.pair_mem _ _ _).mpr hyf
    have sub := (p.membership _ _).mpr hy
    exact ⟨⟨i y,⟨i b,hit⟩,sub⟩,i y,sub,hit⟩
  intro hit
  simp only [value,mem_sep_iff] at hit
  obtain ⟨_,y,hy,hyf⟩ := hit
  obtain ⟨v,rfl⟩ := (p.components hyf).2
  obtain ⟨u,hu,rfl⟩ := p.initial v hy
  have h := (p.pair_mem _ _ _).mp hyf
  apply (p.membership _ _).mpr
  simp only [value,mem_sep_iff,mem_sUnion_iff,mem_range_iff]
  exact ⟨⟨v,⟨b,h⟩,hu⟩,v,hu,h⟩

end Cardinals.Triples.AmbientPair
end
