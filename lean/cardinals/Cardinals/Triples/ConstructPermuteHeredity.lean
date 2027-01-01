module

public import Cardinals.Triples.ConstructPermute
public import Cardinals.Triples.ConstructHeredity

/-! Hereditary closure for the pair and triple permutations. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {C : V → Prop} {x y z : V}

/-- Permuting the coordinates of a relation preserves hereditary membership
once the class itself contains the resulting relation and is closed under pairing. -/
theorem hered_permOps (defC : ℒₛₑₜ-predicate C)
    (dbl : ∀ x y : V, C x → C y → C (doubleton x y))
    (hx : Hered C x) (_hy : Hered C y) (hz : C z)
    {o : Operation} (ho : o ∈ permOps) (hit : V ⊧/![x,y,z] o.form) : Hered C z := by
  apply Hered.of_mem defC hz
  intro t ht
  simp only [permOps,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl
  · rw [(swapPairOp_iff x y z).mp hit] at ht
    obtain ⟨a,b,h,rfl⟩ := mem_swapPair_iff.mp ht
    have hp := hx.mem h
    exact Hered.pair defC dbl hp.right hp.left
  · rw [(rotateTripleOp_iff x y z).mp hit] at ht
    obtain ⟨a,b,c,h,rfl⟩ := mem_rotateTriple_iff.mp ht
    have hp := hx.mem h
    exact Hered.pair defC dbl hp.right.right (Hered.pair defC dbl hp.left hp.right.left)
  rw [(swapTripleOp_iff x y z).mp hit] at ht
  obtain ⟨a,b,c,h,rfl⟩ := mem_swapTriple_iff.mp ht
  have hp := hx.mem h
  exact Hered.pair defC dbl hp.left (Hered.pair defC dbl hp.right.right hp.right.left)

end Cardinals.Triples.Construct
end
