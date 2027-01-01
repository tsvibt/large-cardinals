module

public import Cardinals.Triples.LabelMetadata

/-!
# A concrete code for a bottom number

The second bit is on, the left boundary is the base, and the last
field is a number. There are no stored reading entries.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Ground

variable {w x a n : V}

structure Payload (w o : V) : Prop where
  addr : ⟪(4 : V),base w⟫ ∈ o
  one : ∀ z, ⟪(4 : V),z⟫ ∈ o → z = base w
  blank : ∀ i z, (i = 2 ∨ i = 3) → ⟪i,z⟫ ∉ o
  bound : ∀ S i, i ∈ o → i ≤ cap (size w S)

def numeral (w n : V) : V :=
  {⟪(1 : V),(0 : V)⟫,⟪(4 : V),base w⟫,⟪(5 : V),n⟫}

theorem payload (hb : base w ∈ carrier w) (hn : n ≤ carrier w) :
    Payload w (numeral w n) where
  addr := by simp [numeral]
  one := by
    intro z
    norm_num [numeral,pair_ext_iff]
  blank := by
    rintro i z (rfl|rfl) <;> norm_num [numeral,pair_ext_iff]
  bound := by
    intro S i hi
    have small : carrier w ≤ size w S := le_self_add.trans le_self_add
    have tags : (16 : V) ≤ size w S := by unfold size; rw [add_comm]; exact le_self_add
    have pairBound (j k : V) (hj : j ≤ 16) (hk : k ≤ carrier w) :
        ⟪j,k⟫ ≤ cap (size w S) := by
      apply pair_le_pair (hj.trans tags)
      exact (hk.trans small).trans (le_pair_left _ _)
    simp only [numeral,mem_bitInsert_iff,mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl
    · exact pairBound _ _ (by norm_num) zero_le
    · exact pairBound _ _ (by rw [show (16 : V) = 4 + 12 by norm_num]; exact le_self_add) (lt_of_mem hb).le
    exact pairBound _ _ (by rw [show (16 : V) = 5 + 11 by norm_num]; exact le_self_add) hn

theorem decode (e : data a = numeral w n) :
    ¬Flagged 0 a ∧ Flagged 1 a ∧ fieldAt a 5 = n := by
  refine ⟨?_,?_,field_eq ?_⟩
  · norm_num [Flagged,e,numeral,pair_ext_iff]
  · simp [Flagged,e,numeral]
  norm_num [Sole,e,numeral,pair_ext_iff]

end Ground

end Cardinals.Triples.Code.Internal.LabelsPA
end
