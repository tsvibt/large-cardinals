module

public import Cardinals.Triples.ConstructHeredity

/-! Identity graph for assignments in the constructible class. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def idGraph (x : V) : V := SetTheory.sep (x ×ˢ x) (fun t => ∃ a ∈ x, t = ⟨a,a⟩ₖ)

theorem mem_idGraph_iff {x t : V} : t ∈ idGraph x ↔ ∃ a ∈ x, t = ⟨a,a⟩ₖ := by
  rw [idGraph,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨a,ha,rfl⟩
  exact kpair_mem_iff.mpr ⟨ha,ha⟩

@[simp] theorem pair_mem_idGraph {x a b : V} : ⟨a,b⟩ₖ ∈ idGraph x ↔ a ∈ x ∧ a = b := by
  rw [mem_idGraph_iff]
  constructor
  · rintro ⟨t,ht,e⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
    exact ⟨ht,rfl⟩
  rintro ⟨ha,rfl⟩
  exact ⟨a,ha,rfl⟩

def idGraphForm : SetTheorySemisentence 3 :=
  f“x y z. ∀ t, t ∈ z ↔ ∃ a ∈ x, t = !kpair.dfn a a”

@[simp] theorem idGraphForm_iff (x y z : V) :
    (V ⊧/![x,y,z] idGraphForm) ↔ z = idGraph x := by
  rw [mem_ext_iff (x := z) (y := idGraph x)]
  simp [idGraphForm,mem_idGraph_iff]

theorem map_idGraph {U W : Type} {Q : Type*} [SetStructure U] [SetStructure W] [SetStructure Q]
    [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
    {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
    (x : W) : i (idGraph x) = idGraph (i x) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := p.initial _ ht
    obtain ⟨a,ha,rfl⟩ := mem_idGraph_iff.mp hu
    rw [p.map_pair]
    exact mem_idGraph_iff.mpr ⟨i a,(p.membership _ _).mpr ha,rfl⟩
  intro ht
  obtain ⟨a,ha,rfl⟩ := mem_idGraph_iff.mp ht
  obtain ⟨a,hx,rfl⟩ := p.initial _ ha
  exact (p.pair_mem _ _ _).mpr (pair_mem_idGraph.mpr ⟨hx,rfl⟩)

def idOp : Operation where
  form := idGraphForm
  total := by
    intro V _ _ _ x y
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x y z hz
    simp at hz ⊢
    rw [hz]
    exact map_idGraph p x

@[simp] theorem idOp_iff (x y z : V) :
    (V ⊧/![x,y,z] idOp.form) ↔ z = idGraph x := by
  simp [idOp]

theorem hered_idOp {A : Type} [SetStructure A] [Nonempty A] [A↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {C : A → Prop} {x y z : A} (defC : ℒₛₑₜ-predicate C)
    (dbl : ∀ a b : A, C a → C b → C (doubleton a b))
    (hx : Hered C x) (_hy : Hered C y) (hz : C z)
    (hit : A ⊧/![x,y,z] idOp.form) : Hered C z := by
  apply Hered.of_mem defC hz
  intro t ht
  rw [(idOp_iff _ _ _).mp hit] at ht
  obtain ⟨a,ha,rfl⟩ := mem_idGraph_iff.mp ht
  exact Hered.pair defC dbl (hx.mem ha) (hx.mem ha)

end Cardinals.Triples.Construct
end
