module

public import Cardinals.Triples.ConstructFilterMaps

/-! Four operations for evaluating atomic predicates over nested assignments. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def leftOp : Operation where
  form := leftGraphForm
  total := by
    intro V _ _ _ r s
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p r s t ht
    simp at ht ⊢
    rw [ht]
    exact map_leftGraph p r

@[simp] theorem leftOp_iff (r s t : V) :
    (V ⊧/![r,s,t] leftOp.form) ↔ t = leftGraph r := by
  simp [leftOp]

def rightOp : Operation where
  form := rightGraphForm
  total := by
    intro V _ _ _ r s
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p r s t ht
    simp at ht ⊢
    rw [ht]
    exact map_rightGraph p r

@[simp] theorem rightOp_iff (r s t : V) :
    (V ⊧/![r,s,t] rightOp.form) ↔ t = rightGraph r := by
  simp [rightOp]

def filterMemOp : Operation where
  form := filterMemForm
  total := by
    intro V _ _ _ r s
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p r s t ht
    simp at ht ⊢
    rw [ht]
    exact map_filterMem p r s

@[simp] theorem filterMemOp_iff (r s t : V) :
    (V ⊧/![r,s,t] filterMemOp.form) ↔ t = filterMem r s := by
  simp [filterMemOp]

def filterEqOp : Operation where
  form := filterEqForm
  total := by
    intro V _ _ _ r s
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p r s t ht
    simp at ht ⊢
    rw [ht]
    exact map_filterEq p r s

@[simp] theorem filterEqOp_iff (r s t : V) :
    (V ⊧/![r,s,t] filterEqOp.form) ↔ t = filterEq r s := by
  simp [filterEqOp]

/-- The first two operations project pair-valued outputs and ignore the
second input. The other two test outputs of both graphs at a common input. -/
def filterOps : List Operation := [leftOp,rightOp,filterMemOp,filterEqOp]

@[simp] theorem leftOp_mem : leftOp ∈ filterOps := by simp [filterOps]

@[simp] theorem rightOp_mem : rightOp ∈ filterOps := by simp [filterOps]

@[simp] theorem filterMemOp_mem : filterMemOp ∈ filterOps := by simp [filterOps]

@[simp] theorem filterEqOp_mem : filterEqOp ∈ filterOps := by simp [filterOps]

end Cardinals.Triples.Construct
end
