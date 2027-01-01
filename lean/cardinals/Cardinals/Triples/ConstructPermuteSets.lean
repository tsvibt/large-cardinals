module

public import Cardinals.Triples.ConstructOp

/-! Gödel permutations by bounded Separation, ignoring malformed tuples. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {x z a b c : V}

/-- Both entries of any pair in x lie in fields x. Applying this
bound twice also covers the last two entries of a triple. -/
def fields (x : V) := ⋃ˢ ⋃ˢ x

theorem triple_fields (h : ⟨a,b,c⟩ₖ ∈ x) :
    a ∈ fields x ∧ b ∈ fields (fields x) ∧ c ∈ fields (fields x) :=
  have e := mem_sUnion_sUnion_of_kpair_mem_right h
  ⟨mem_sUnion_sUnion_of_kpair_mem_left h,mem_sUnion_sUnion_of_kpair_mem_left e,
    mem_sUnion_sUnion_of_kpair_mem_right e⟩

def swapPair (x : V) : V :=
  SetTheory.sep (fields x ×ˢ fields x)
    (fun z => ∃ a b, ⟨a,b⟩ₖ ∈ x ∧ z = ⟨b,a⟩ₖ)

theorem mem_swapPair_iff :
    z ∈ swapPair x ↔ ∃ a b, ⟨a,b⟩ₖ ∈ x ∧ z = ⟨b,a⟩ₖ := by
  rw [swapPair,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨a,b,h,rfl⟩
  exact kpair_mem_iff.mpr ⟨mem_sUnion_sUnion_of_kpair_mem_right h,
    mem_sUnion_sUnion_of_kpair_mem_left h⟩

@[simp] theorem pair_mem_swapPair :
    ⟨a,b⟩ₖ ∈ swapPair x ↔ ⟨b,a⟩ₖ ∈ x := by
  rw [mem_swapPair_iff]
  constructor
  · rintro ⟨u,v,h,e⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
    exact h
  exact fun h => ⟨b,a,h,rfl⟩

def rotateTriple (x : V) : V :=
  SetTheory.sep (fields (fields x) ×ˢ (fields x ×ˢ fields (fields x)))
    (fun z => ∃ a b c, ⟨a,b,c⟩ₖ ∈ x ∧ z = ⟨c,a,b⟩ₖ)

theorem mem_rotateTriple_iff :
    z ∈ rotateTriple x ↔ ∃ a b c, ⟨a,b,c⟩ₖ ∈ x ∧ z = ⟨c,a,b⟩ₖ := by
  rw [rotateTriple,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨a,b,c,h,rfl⟩
  obtain ⟨ha,hb,hc⟩ := triple_fields h
  exact kpair_mem_iff.mpr ⟨hc,kpair_mem_iff.mpr ⟨ha,hb⟩⟩

@[simp] theorem triple_mem_rotateTriple :
    ⟨a,b,c⟩ₖ ∈ rotateTriple x ↔ ⟨b,c,a⟩ₖ ∈ x := by
  rw [mem_rotateTriple_iff]
  constructor
  · rintro ⟨u,v,t,h,e⟩
    obtain ⟨rfl,eq⟩ := kpair_iff.mp e
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
    exact h
  exact fun h => ⟨b,c,a,h,rfl⟩

def swapTriple (x : V) : V :=
  SetTheory.sep (fields x ×ˢ (fields (fields x) ×ˢ fields (fields x)))
    (fun z => ∃ a b c, ⟨a,b,c⟩ₖ ∈ x ∧ z = ⟨a,c,b⟩ₖ)

theorem mem_swapTriple_iff :
    z ∈ swapTriple x ↔ ∃ a b c, ⟨a,b,c⟩ₖ ∈ x ∧ z = ⟨a,c,b⟩ₖ := by
  rw [swapTriple,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨a,b,c,h,rfl⟩
  obtain ⟨ha,hb,hc⟩ := triple_fields h
  exact kpair_mem_iff.mpr ⟨ha,kpair_mem_iff.mpr ⟨hc,hb⟩⟩

@[simp] theorem triple_mem_swapTriple :
    ⟨a,b,c⟩ₖ ∈ swapTriple x ↔ ⟨a,c,b⟩ₖ ∈ x := by
  rw [mem_swapTriple_iff]
  constructor
  · rintro ⟨u,v,t,h,e⟩
    obtain ⟨rfl,eq⟩ := kpair_iff.mp e
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
    exact h
  exact fun h => ⟨a,c,b,h,rfl⟩

end Cardinals.Triples.Construct
end
