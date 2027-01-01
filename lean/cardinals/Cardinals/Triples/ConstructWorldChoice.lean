module

public import Cardinals.Triples.ConstructWorldBST
public import Cardinals.Triples.ConstructChoice

/-! Internal choice via the range of first-occurrence selectors. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} (h : ClosedList V ops)

local notation "𝒲" => World (Member (V := V) ops)

theorem choiceOp_preserves : Preserves V choiceOp := by
  intro _ defC dbl _ _ _ hx hy hz hit
  exact hered_choiceOp defC dbl hx hy hz hit

include h

theorem listed_range {g : V} (hg : Member ops g) : Member ops (range g) := by
  have hswap : Member ops (swapPair g) :=
    operate (h.perm _ swapPairOp_mem) hg hg ((swapPairOp_iff ..).mpr rfl)
  have eq : range g = domain (swapPair g) := by
    apply mem_ext_iff.mpr
    intro t
    simp only [mem_range_iff,mem_domain_iff,pair_mem_swapPair]
  rw [eq]
  exact operate (h.basic _ domainOp_mem) hswap hswap ((domainOp_iff ..).mpr rfl)

/-- A single listed sequence meets every nonempty member of the family. -/
theorem listed_selector (hc : choiceOp ∈ ops) (x : 𝒲)
    (ne : ∀ u ∈ x, IsNonempty u) :
    ∃ g : V, Member ops g ∧ g ∈ (⋃ˢ x.val) ^ x.val ∧
      (∀ u ∈ x.val, ∃! t, ⟨u,t⟩ₖ ∈ g ∧ t ∈ u) ∧
      (∀ u ∈ x.val, g ‘ u ∈ u) ∧ ∀ p ∈ g, ∃ u ∈ x.val, ∃ t ∈ u, p = ⟨u,t⟩ₖ := by
  obtain ⟨f,run,hf,_,cov⟩ := cover ops (⋃ˢ x.val)
  have hits (u : V) (hu : u ∈ x.val) : ∃ t ∈ u, t ∈ range f := by
    have cu := down h x.property hu
    obtain ⟨t,ht⟩ := (ne ⟨u,cu⟩ hu).nonempty
    exact ⟨t.val,ht,cov t.val (mem_sUnion_iff.mpr ⟨u,hu,ht⟩) t.property⟩
  obtain ⟨g,hg,_⟩ := choiceOp.total x.val f
  exact ⟨g,operate hc x.property hf hg,choiceOp_spec run.1 hits hg⟩

theorem world_choice (hc : choiceOp ∈ ops) : 𝒲↓[ℒₛₑₜ] ⊧ Axiom.choice := by
  simp [Axiom.choice]
  intro x ne disj
  obtain ⟨g,hg,_,spec,_,all⟩ := listed_selector h hc x ne
  refine ⟨⟨range g,listed_range h hg⟩,?_⟩
  intro u hu
  obtain ⟨t,⟨pair,ht⟩,unique⟩ := spec u.val hu
  refine ⟨⟨t,down h u.property ht⟩,⟨mem_range_iff.mpr ⟨u.val,pair⟩,ht⟩,?_⟩
  rintro s ⟨hs,su⟩
  obtain ⟨v,hv⟩ := mem_range_iff.mp (show s.val ∈ range g from hs)
  obtain ⟨a,ha,b,hb,e⟩ := all _ hv
  obtain ⟨rfl,rfl⟩ := kpair_inj e
  have eq : u = (⟨v,down h x.property ha⟩ : 𝒲) := disj u hu _ ha s su hb
  have eu : u.val = v := congrArg Subtype.val eq
  apply Subtype.ext
  exact unique s.val ⟨by rw [eu]; exact hv,su⟩

theorem world_ac (hc : choiceOp ∈ ops) : 𝒲↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := by
  constructor
  intro φ hφ
  have e : φ = Axiom.choice := hφ
  rw [e]
  exact world_choice h hc

end Cardinals.Triples.Construct
end
