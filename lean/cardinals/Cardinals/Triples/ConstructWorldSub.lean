module

public import Cardinals.Triples.ConstructClass

/-! Bounded power sets as an absolute binary operation. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

def subForm : SetTheorySemisentence 3 :=
  “x B z. ∀ t, t ∈ z ↔ t ∈ B ∧ t ⊆ x”

@[simp] theorem subForm_iff {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (x B z : V) : (V ⊧/![x,B,z] subForm) ↔ ∀ t, t ∈ z ↔ t ∈ B ∧ t ⊆ x := by
  simp [subForm]

/-- Select the subsets of the first argument that belong to the second. -/
def subOp : Operation where
  form := subForm
  total := by
    intro V _ _ _ x B
    obtain ⟨z,hz⟩ := separation_exists B (fun t => t ⊆ x) (by definability)
    refine ⟨z,(subForm_iff ..).mpr hz,fun t h => mem_ext_iff.mpr fun u => ?_⟩
    exact ((subForm_iff ..).mp h u).trans (hz u).symm
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x B z hz
    rw [subForm_iff] at hz ⊢
    intro t
    constructor
    · intro ht
      obtain ⟨u,hu,rfl⟩ := p.initial _ ht
      rw [p.membership,p.subset_iff]
      exact (hz u).mp hu
    rintro ⟨ht,hsub⟩
    obtain ⟨u,hu,rfl⟩ := p.initial _ ht
    exact (p.membership _ _).mpr ((hz u).mpr ⟨hu,(p.subset_iff _ _).mp hsub⟩)

@[simp] theorem subOp_iff {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (x B z : V) : (V ⊧/![x,B,z] subOp.form) ↔ ∀ t, t ∈ z ↔ t ∈ B ∧ t ⊆ x :=
  subForm_iff _ _ _

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem hered_subOp {C : V → Prop} {x y z : V} (defC : ℒₛₑₜ-predicate C)
    (_dbl : ∀ a b : V, C a → C b → C (doubleton a b))
    (_hx : Hered C x) (hy : Hered C y) (hz : C z) (hit : V ⊧/![x,y,z] subOp.form) :
    Hered C z := by
  refine Hered.of_mem defC hz ?_
  exact fun t ht => hy.mem (((subOp_iff ..).mp hit t).mp ht).1

theorem subOp_preserves : Preserves V subOp := by
  intro _ defC dbl _ _ _ hx hy hz hit
  exact hered_subOp defC dbl hx hy hz hit

/-- Every ambient set bounds its listed members inside a listed set. Taking
the bound for the power set and filtering gives the exact relative power set. -/
theorem relative_power {ops : List Operation} (h : ClosedList V ops) (hs : subOp ∈ ops)
    {x : V} (hx : Member ops x) :
    ∃ z : V, Member ops z ∧ ∀ t, t ∈ z ↔ Member ops t ∧ t ⊆ x := by
  obtain ⟨f,_,_,hr,cov⟩ := cover ops (℘ x)
  obtain ⟨z,hz,_⟩ := subOp.total x (range f)
  refine ⟨z,operate hs hx hr hz,fun t => ?_⟩
  rw [(subOp_iff ..).mp hz]
  exact ⟨fun u => ⟨down h hr u.1,u.2⟩,
    fun u => ⟨cov _ (mem_power_iff.mpr u.2) u.1,u.2⟩⟩

end Cardinals.Triples.Construct
end
