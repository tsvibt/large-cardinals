module

public import Cardinals.Triples.ConstructFilter
public import Cardinals.Triples.ConstructHeredity

/-! Hereditary closure for projections and atomic tests. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {C : V → Prop} {x y z : V}

/-- Projections require only pairing in the class. Both atomic tests return
subsets of the domain of their first argument. -/
theorem hered_filterOps (defC : ℒₛₑₜ-predicate C)
    (dbl : ∀ x y : V, C x → C y → C (doubleton x y))
    (hx : Hered C x) (_hy : Hered C y) (hz : C z)
    {o : Operation} (ho : o ∈ filterOps) (hit : V ⊧/![x,y,z] o.form) : Hered C z := by
  apply Hered.of_mem defC hz
  intro t ht
  simp only [filterOps,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · rw [(leftOp_iff x y z).mp hit] at ht
    obtain ⟨a,b,c,h,rfl⟩ := mem_leftGraph_iff.mp ht
    have hp := hx.mem h
    exact Hered.pair defC dbl hp.left hp.right.left
  · rw [(rightOp_iff x y z).mp hit] at ht
    obtain ⟨a,b,c,h,rfl⟩ := mem_rightGraph_iff.mp ht
    have hp := hx.mem h
    exact Hered.pair defC dbl hp.left hp.right.right
  · rw [(filterMemOp_iff x y z).mp hit] at ht
    obtain ⟨a,b,h,_⟩ := mem_filterMem.mp ht
    exact (hx.mem h).left
  rw [(filterEqOp_iff x y z).mp hit] at ht
  obtain ⟨a,h,_⟩ := mem_filterEq_single.mp ht
  exact (hx.mem h).left

end Cardinals.Triples.Construct
end
