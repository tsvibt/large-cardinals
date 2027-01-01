module

public import Cardinals.Triples.ConstructPermuteMaps

/-! Three Gödel permutation operations. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def swapPairOp : Operation where
  form := swapPairForm
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact map_swapPair p x

@[simp] theorem swapPairOp_iff (x y z : V) :
    (V ⊧/![x,y,z] swapPairOp.form) ↔ z = swapPair x := by
  simp [swapPairOp]

def rotateTripleOp : Operation where
  form := rotateTripleForm
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact map_rotateTriple p x

@[simp] theorem rotateTripleOp_iff (x y z : V) :
    (V ⊧/![x,y,z] rotateTripleOp.form) ↔ z = rotateTriple x := by
  simp [rotateTripleOp]

def swapTripleOp : Operation where
  form := swapTripleForm
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact map_swapTriple p x

@[simp] theorem swapTripleOp_iff (x y z : V) :
    (V ⊧/![x,y,z] swapTripleOp.form) ↔ z = swapTriple x := by
  simp [swapTripleOp]

def permOps : List Operation := [swapPairOp,rotateTripleOp,swapTripleOp]

@[simp] theorem swapPairOp_mem : swapPairOp ∈ permOps := by simp [permOps]

@[simp] theorem rotateTripleOp_mem : rotateTripleOp ∈ permOps := by simp [permOps]

@[simp] theorem swapTripleOp_mem : swapTripleOp ∈ permOps := by simp [permOps]

end Cardinals.Triples.Construct
end
