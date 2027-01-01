module

public import Cardinals.Triples.ConstructBasic

/-! A list of six parameter-free Gödel operations. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def doubletonOp : Operation where
  form := “x y z. !doubleton.dfn z x y”
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact p.map_doubleton x y

@[simp] theorem doubletonOp_iff (x y z : V) :
    (V ⊧/![x,y,z] doubletonOp.form) ↔ z = doubleton x y := by
  simp [doubletonOp]

def sUnionOp : Operation where
  form := “x y z. !sUnion.dfn z x”
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact map_union p x

@[simp] theorem sUnionOp_iff (x y z : V) :
    (V ⊧/![x,y,z] sUnionOp.form) ↔ z = ⋃ˢ x := by
  simp [sUnionOp]

def prodOp : Operation where
  form := “x y z. !prod.dfn z x y”
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact p.map_prod x y

@[simp] theorem prodOp_iff (x y z : V) :
    (V ⊧/![x,y,z] prodOp.form) ↔ z = x ×ˢ y := by
  simp [prodOp]

def diffOp : Operation where
  form := “x y z. !sdiff.dfn z x y”
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact map_difference p x y

@[simp] theorem diffOp_iff (x y z : V) :
    (V ⊧/![x,y,z] diffOp.form) ↔ z = x \ y := by
  simp [diffOp]

def domainOp : Operation where
  form := “x y z. !domain.dfn z x”
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact p.domain_eq x

@[simp] theorem domainOp_iff (x y z : V) :
    (V ⊧/![x,y,z] domainOp.form) ↔ z = domain x := by
  simp [domainOp]

def memOp : Operation where
  form := memRelForm
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact map_memRel p x

@[simp] theorem memOp_iff (x y z : V) :
    (V ⊧/![x,y,z] memOp.form) ↔ z = memRel x := by
  simp [memOp]

/-- Doubleton, union, product, difference, domain and membership.
Unary operations ignore their second argument. -/
def basicOps : List Operation :=
  [doubletonOp,sUnionOp,prodOp,diffOp,domainOp,memOp]

@[simp] theorem doubletonOp_mem : doubletonOp ∈ basicOps := by
  simp [basicOps]

@[simp] theorem sUnionOp_mem : sUnionOp ∈ basicOps := by
  simp [basicOps]

@[simp] theorem prodOp_mem : prodOp ∈ basicOps := by
  simp [basicOps]

@[simp] theorem diffOp_mem : diffOp ∈ basicOps := by
  simp [basicOps]

@[simp] theorem domainOp_mem : domainOp ∈ basicOps := by
  simp [basicOps]

@[simp] theorem memOp_mem : memOp ∈ basicOps := by
  simp [basicOps]

end Cardinals.Triples.Construct
end
