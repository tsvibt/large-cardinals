module

public import Cardinals.Triples.ConstructFilterSets
public import Cardinals.Triples.ConstructPermuteMaps

/-! Parameter-free graphs and absoluteness for projections and atomic tests. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def leftGraphForm : SetTheorySemisentence 3 :=
  f“r s w. ∀ t, t ∈ w ↔ ∃ x y z, !kpair.dfn x (!kpair.dfn y z) ∈ r ∧ t = !kpair.dfn x y”

@[simp] theorem leftGraphForm_iff (r s w : V) :
    (V ⊧/![r,s,w] leftGraphForm) ↔ w = leftGraph r := by
  rw [mem_ext_iff (x := w) (y := leftGraph r)]
  simp [leftGraphForm,mem_leftGraph_iff]

def rightGraphForm : SetTheorySemisentence 3 :=
  f“r s w. ∀ t, t ∈ w ↔ ∃ x y z, !kpair.dfn x (!kpair.dfn y z) ∈ r ∧ t = !kpair.dfn x z”

@[simp] theorem rightGraphForm_iff (r s w : V) :
    (V ⊧/![r,s,w] rightGraphForm) ↔ w = rightGraph r := by
  rw [mem_ext_iff (x := w) (y := rightGraph r)]
  simp [rightGraphForm,mem_rightGraph_iff]

def filterMemForm : SetTheorySemisentence 3 :=
  f“r s w. ∀ t, t ∈ w ↔ ∃ y z, !kpair.dfn t y ∈ r ∧ !kpair.dfn t z ∈ s ∧ y ∈ z”

@[simp] theorem filterMemForm_iff (r s w : V) :
    (V ⊧/![r,s,w] filterMemForm) ↔ w = filterMem r s := by
  rw [mem_ext_iff (x := w) (y := filterMem r s)]
  simp [filterMemForm]

def filterEqForm : SetTheorySemisentence 3 :=
  f“r s w. ∀ t, t ∈ w ↔ ∃ y, !kpair.dfn t y ∈ r ∧ !kpair.dfn t y ∈ s”

@[simp] theorem filterEqForm_iff (r s w : V) :
    (V ⊧/![r,s,w] filterEqForm) ↔ w = filterEq r s := by
  rw [mem_ext_iff (x := w) (y := filterEq r s)]
  simp [filterEqForm]

variable {U W : Type} {Q : Type*} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

theorem map_leftGraph (r : W) : i (leftGraph r) = leftGraph (i r) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := p.initial _ ht
    obtain ⟨x,y,z,h,rfl⟩ := mem_leftGraph_iff.mp hu
    rw [p.map_pair,pair_mem_leftGraph]
    exact ⟨i z,(triple_map_iff p _ _ _ _).mpr h⟩
  intro ht
  obtain ⟨x,y,z,h,rfl⟩ := mem_leftGraph_iff.mp ht
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,z,rfl⟩ := triple_components p h
  rw [p.pair_mem,pair_mem_leftGraph]
  exact ⟨z,(triple_map_iff p _ _ _ _).mp h⟩

theorem map_rightGraph (r : W) : i (rightGraph r) = rightGraph (i r) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := p.initial _ ht
    obtain ⟨x,y,z,h,rfl⟩ := mem_rightGraph_iff.mp hu
    rw [p.map_pair,pair_mem_rightGraph]
    exact ⟨i y,(triple_map_iff p _ _ _ _).mpr h⟩
  intro ht
  obtain ⟨x,y,z,h,rfl⟩ := mem_rightGraph_iff.mp ht
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,z,rfl⟩ := triple_components p h
  rw [p.pair_mem,pair_mem_rightGraph]
  exact ⟨y,(triple_map_iff p _ _ _ _).mp h⟩

theorem map_filterMem (r s : W) : i (filterMem r s) = filterMem (i r) (i s) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := p.initial _ ht
    obtain ⟨y,z,h,k,m⟩ := mem_filterMem.mp hx
    exact mem_filterMem.mpr ⟨i y,i z,(p.pair_mem _ _ _).mpr h,
      (p.pair_mem _ _ _).mpr k,(p.membership _ _).mpr m⟩
  intro ht
  obtain ⟨y,z,h,k,m⟩ := mem_filterMem.mp ht
  obtain ⟨⟨x,rfl⟩,y,rfl⟩ := p.components h
  obtain ⟨_,z,rfl⟩ := p.components k
  exact (p.membership _ _).mpr (mem_filterMem.mpr ⟨y,z,(p.pair_mem _ _ _).mp h,
    (p.pair_mem _ _ _).mp k,(p.membership _ _).mp m⟩)

theorem map_filterEq (r s : W) : i (filterEq r s) = filterEq (i r) (i s) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := p.initial _ ht
    obtain ⟨y,h,k⟩ := mem_filterEq_single.mp hx
    exact mem_filterEq_single.mpr ⟨i y,(p.pair_mem _ _ _).mpr h,(p.pair_mem _ _ _).mpr k⟩
  intro ht
  obtain ⟨y,h,k⟩ := mem_filterEq_single.mp ht
  obtain ⟨⟨x,rfl⟩,y,rfl⟩ := p.components h
  exact (p.membership _ _).mpr (mem_filterEq_single.mpr
    ⟨y,(p.pair_mem _ _ _).mp h,(p.pair_mem _ _ _).mp k⟩)

end Cardinals.Triples.Construct
end
