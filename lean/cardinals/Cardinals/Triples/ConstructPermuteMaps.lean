module

public import Cardinals.Triples.ConstructPermuteSets

/-! Parameter-free permutation graphs and their absoluteness in the ambient model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def swapPairForm : SetTheorySemisentence 3 :=
  f“x y z. ∀ t, t ∈ z ↔ ∃ a b, !kpair.dfn a b ∈ x ∧ t = !kpair.dfn b a”

@[simp] theorem swapPairForm_iff (x y z : V) :
    (V ⊧/![x,y,z] swapPairForm) ↔ z = swapPair x := by
  rw [mem_ext_iff (x := z) (y := swapPair x)]
  simp [swapPairForm,mem_swapPair_iff]

def rotateTripleForm : SetTheorySemisentence 3 :=
  f“x y z. ∀ t, t ∈ z ↔ ∃ a b c, !kpair.dfn a (!kpair.dfn b c) ∈ x ∧ t = !kpair.dfn c (!kpair.dfn a b)”

@[simp] theorem rotateTripleForm_iff (x y z : V) :
    (V ⊧/![x,y,z] rotateTripleForm) ↔ z = rotateTriple x := by
  rw [mem_ext_iff (x := z) (y := rotateTriple x)]
  simp [rotateTripleForm,mem_rotateTriple_iff]

def swapTripleForm : SetTheorySemisentence 3 :=
  f“x y z. ∀ t, t ∈ z ↔ ∃ a b c, !kpair.dfn a (!kpair.dfn b c) ∈ x ∧ t = !kpair.dfn a (!kpair.dfn c b)”

@[simp] theorem swapTripleForm_iff (x y z : V) :
    (V ⊧/![x,y,z] swapTripleForm) ↔ z = swapTriple x := by
  rw [mem_ext_iff (x := z) (y := swapTriple x)]
  simp [swapTripleForm,mem_swapTriple_iff]

variable {U W : Type} {Q : Type*} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem triple_components {a b c : Q} {x : W} (h : ⟨a,b,c⟩ₖ ∈ i x) :
    (∃ u, i u = a) ∧ (∃ v, i v = b) ∧ (∃ t, i t = c) := by
  obtain ⟨ha,y,eq⟩ := p.components h
  have hy : doubleton b c ∈ i y := by rw [eq]; simp [kpair,pair_eq_doubleton]
  obtain ⟨s,_,e⟩ := p.initial _ hy
  obtain ⟨v,_,eb⟩ := p.initial s (show b ∈ i s by rw [e]; simp)
  obtain ⟨t,_,ec⟩ := p.initial s (show c ∈ i s by rw [e]; simp)
  exact ⟨ha,⟨v,eb⟩,t,ec⟩

theorem triple_map_iff (a b c x : W) : ⟨i a,i b,i c⟩ₖ ∈ i x ↔ ⟨a,b,c⟩ₖ ∈ x := by
  rw [← p.map_pair,p.pair_mem]

theorem map_swapPair (x : W) : i (swapPair x) = swapPair (i x) := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := p.initial _ hz
    obtain ⟨a,b,h,rfl⟩ := mem_swapPair_iff.mp hu
    simp only [p.map_pair,pair_mem_swapPair]
    exact (p.pair_mem _ _ _).mpr h
  intro hz
  obtain ⟨a,b,h,rfl⟩ := mem_swapPair_iff.mp hz
  obtain ⟨⟨a,rfl⟩,b,rfl⟩ := p.components h
  simp only [← p.map_pair,p.membership,pair_mem_swapPair]
  exact (p.pair_mem _ _ _).mp h

theorem map_rotateTriple (x : W) : i (rotateTriple x) = rotateTriple (i x) := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := p.initial _ hz
    obtain ⟨a,b,c,h,rfl⟩ := mem_rotateTriple_iff.mp hu
    simp only [p.map_pair,triple_mem_rotateTriple]
    exact (triple_map_iff p _ _ _ _).mpr h
  intro hz
  obtain ⟨a,b,c,h,rfl⟩ := mem_rotateTriple_iff.mp hz
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,c,rfl⟩ := triple_components p h
  simp only [← p.map_pair,p.membership,triple_mem_rotateTriple]
  exact (triple_map_iff p _ _ _ _).mp h

theorem map_swapTriple (x : W) : i (swapTriple x) = swapTriple (i x) := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := p.initial _ hz
    obtain ⟨a,b,c,h,rfl⟩ := mem_swapTriple_iff.mp hu
    simp only [p.map_pair,triple_mem_swapTriple]
    exact (triple_map_iff p _ _ _ _).mpr h
  intro hz
  obtain ⟨a,b,c,h,rfl⟩ := mem_swapTriple_iff.mp hz
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,c,rfl⟩ := triple_components p h
  simp only [← p.map_pair,p.membership,triple_mem_swapTriple]
  exact (triple_map_iff p _ _ _ _).mp h

end Cardinals.Triples.Construct
end
