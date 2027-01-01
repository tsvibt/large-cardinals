module

public import Cardinals.Triples.ConstructChoiceGraph
public import Cardinals.Triples.ConstructHeredity

/-! Absolute choice from a sequence whose range meets each member of a family. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def choiceForm : SetTheorySemisentence 3 :=
  f“x f z. ∀ p, p ∈ z ↔ ∃ u ∈ x, ∃ t, p = !kpair.dfn u t ∧ !seq.dfn f ∧ t ∈ u ∧
    ∃ d ∈ !lh.dfn f, !value.dfn f d = t ∧ ∀ b ∈ d, ¬ !value.dfn f b ∈ u”

@[simp] theorem choiceForm_iff (x f z : V) :
    (V ⊧/![x,f,z] choiceForm) ↔ z = choiceGraph x f := by
  rw [mem_ext_iff]
  simp [choiceForm,mem_choiceGraph_iff,FirstValue]

end

section

variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

theorem firstValue_absolute (f u t : W) :
    FirstValue (i f) (i u) (i t) ↔ FirstValue f u t := by
  unfold FirstValue
  rw [p.seq_iff,p.membership,← p.lh_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨e,he,hit,least⟩
    obtain ⟨d,hd,rfl⟩ := p.initial _ he
    rw [← p.value_eq] at hit
    refine ⟨d,hd,p.injective hit,fun b hb h => ?_⟩
    apply least _ ((p.membership _ _).mpr hb)
    rw [← p.value_eq,p.membership]
    exact h
  rintro ⟨d,hd,hit,least⟩
  refine ⟨i d,(p.membership _ _).mpr hd,by rw [← p.value_eq,hit],?_⟩
  intro e he
  obtain ⟨b,hb,rfl⟩ := p.initial _ he
  rw [← p.value_eq,p.membership]
  exact least b hb

theorem map_choiceGraph (x f : W) : i (choiceGraph x f) = choiceGraph (i x) (i f) := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := p.initial _ hz
    obtain ⟨u,hu,t,rfl,h⟩ := mem_choiceGraph_iff.mp ha
    rw [p.map_pair,pair_choiceGraph_iff,p.membership,firstValue_absolute p]
    exact ⟨hu,h⟩
  intro hz
  obtain ⟨a,ha,b,rfl,h⟩ := mem_choiceGraph_iff.mp hz
  obtain ⟨u,hu,rfl⟩ := p.initial _ ha
  obtain ⟨t,_,rfl⟩ := p.initial _ h.2.1
  exact (p.pair_mem _ _ _).mpr (pair_choiceGraph_iff.mpr ⟨hu,(firstValue_absolute p _ _ _).mp h⟩)

end

/-- The output is empty for non-sequences. For arbitrary sequences
this graph chooses a value exactly on the family members it meets. -/
def choiceOp : Operation where
  form := choiceForm
  total := by
    intro V _ _ _ x f
    simp
  move := by
    intro U W Q _ _ _ _ _ _ _ j i w D p x f z hz
    rw [choiceForm_iff] at hz ⊢
    rw [hz,map_choiceGraph p]

section
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

@[simp] theorem choiceOp_iff (x f z : V) :
    (V ⊧/![x,f,z] choiceOp.form) ↔ z = choiceGraph x f :=
  choiceForm_iff _ _ _

theorem choiceOp_spec {x f z : V} (s : Seq f) (hits : ∀ u ∈ x, ∃ t ∈ u, t ∈ range f)
    (hit : V ⊧/![x,f,z] choiceOp.form) :
    z ∈ (⋃ˢ x) ^ x ∧ (∀ u ∈ x, ∃! t, ⟨u,t⟩ₖ ∈ z ∧ t ∈ u) ∧
    (∀ u ∈ x, z ‘ u ∈ u) ∧ ∀ p ∈ z, ∃ u ∈ x, ∃ t ∈ u, p = ⟨u,t⟩ₖ := by
  rw [(choiceOp_iff _ _ _).mp hit]
  exact choiceGraph_spec s hits

end

theorem hered_choiceOp {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {C : V → Prop} {x y z : V} (defC : ℒₛₑₜ-predicate C)
    (dbl : ∀ a b : V, C a → C b → C (doubleton a b))
    (hx : Hered C x) (_hy : Hered C y) (hz : C z) (hit : V ⊧/![x,y,z] choiceOp.form) :
    Hered C z := by
  refine Hered.of_mem defC hz ?_
  intro p hp
  rw [(choiceOp_iff _ _ _).mp hit] at hp
  obtain ⟨u,hu,t,rfl,h⟩ := mem_choiceGraph_iff.mp hp
  exact Hered.pair defC dbl (hx.mem hu) ((hx.mem hu).mem h.2.1)

end Cardinals.Triples.Construct
end
