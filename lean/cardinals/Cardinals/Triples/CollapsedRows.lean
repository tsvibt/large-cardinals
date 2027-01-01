module

public import Cardinals.Triples.UltraPadding
public import Cardinals.Triples.UltraImages

/-!
# The remaining upper-bound obligations in the transitive target

At the larger width it is enough to realize each old row trajectory on
the same four ordinals and to supply one new trajectory. The old positions
have these literal values after the collapse, by the seed enumeration.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
namespace Huge.Witness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U : V} (H : Witness k l d U)

abbrev Target := H.ultra.target H.well

/-- A row exists in the target on exactly the specified source ordinals.
The first argument D is the last ordinary level, so the width is succ D. -/
def RowAt (Row : SetTheorySemisentence 6) (D a b c t : V) : Prop :=
  ∃ D' a' b' c' t' z : ↥H.Target,
    D'.val = D ∧ a'.val = a ∧ b'.val = b ∧ c'.val = c ∧ t'.val = t ∧
    (↥H.Target) ⊧/![D',z,a',b',c',t'] Row

include H

theorem placed {p : H.ultra.Model} (q : H.Placement p) (x : V) (hx : x ∈ succ d) :
    H.ultra.collapse H.well (p ‘ (H.ultra.j x)) = x := by
  rcases mem_succ_iff.mp hx with rfl | lt
  · rw [q.last]
    exact H.image_middle
  obtain ⟨f,bij,inc,bounds⟩ := q.inverse
  exact H.ultra.enum_eq H.well H.last.1 H.middle_image.1 bij inc H.seed_iff
    x lt _ (bounds x lt).1 (bounds x lt).2

theorem seed_cut :
    H.ultra.collapse H.well (H.ultra.seed ∩ H.ultra.j k) = k := by
  obtain ⟨p,q⟩ := H.placement
  rw [← q.first]
  exact H.placed q k (mem_subset_refl _ _ (H.middle_sub _ H.step₁))

theorem row_at_iff (Row : SetTheorySemisentence 6) (D a b c t : H.ultra.Model) :
    H.RowAt Row (H.ultra.collapse H.well D) (H.ultra.collapse H.well a)
      (H.ultra.collapse H.well b) (H.ultra.collapse H.well c) (H.ultra.collapse H.well t) ↔
    ∃ z, H.ultra.Model ⊧/![D,z,a,b,c,t] Row := by
  let i := H.ultra.iso H.well
  have eval (z : H.ultra.Model) :
      (H.ultra.Model ⊧/![D,z,a,b,c,t] Row) ↔
        ((↥H.Target) ⊧/![i D,i z,i a,i b,i c,i t] Row) := by
    have h := H.ultra.iso_elementary H.well Row ![D,z,a,b,c,t]
    simpa [i,Matrix.comp_vecCons',Matrix.constant_eq_singleton] using h
  constructor
  · rintro ⟨D',a',b',c',t',z,e₀,e₁,e₂,e₃,e₄,h⟩
    obtain ⟨y,rfl⟩ := i.surjective z
    refine ⟨y,(eval y).mpr ?_⟩
    rwa [← (show D' = i D from Subtype.ext e₀),← (show a' = i a from Subtype.ext e₁),
      ← (show b' = i b from Subtype.ext e₂),← (show c' = i c from Subtype.ext e₃),
      ← (show t' = i t from Subtype.ext e₄)]
  · rintro ⟨z,h⟩
    exact ⟨i D,i a,i b,i c,i t,i z,rfl,rfl,rfl,rfl,rfl,(eval z).mp h⟩

/-- Per-row existence suffices. Padding may change the witness. -/
def PreservesRows (Row : SetTheorySemisentence 6) : Prop :=
  ∀ x a b c t : V, a ∈ succ d → b ∈ succ d → c ∈ succ d → t ∈ succ d →
    (V ⊧/![d,x,a,b,c,t] Row) → H.RowAt Row (H.J d) a b c t

theorem pads_of_preserves {Row : SetTheorySemisentence 6} (copy : H.PreservesRows Row)
    (p : H.ultra.Model) (q : H.Placement p) : H.Pads Row p := by
  intro x a b c t ha hb hc ht h
  apply (H.row_at_iff _ _ _ _ _ _).mp
  rw [H.placed q _ ha,H.placed q _ hb,H.placed q _ hc,H.placed q _ ht]
  exact copy _ _ _ _ _ ha hb hc ht h

theorem new_iff (Row : SetTheorySemisentence 6) :
    H.NewRow Row ↔ H.RowAt Row (H.J d) k l d (H.J d) := by
  unfold NewRow
  rw [← H.row_at_iff,H.seed_cut]
  change H.RowAt Row (H.J d) k (H.J k) (H.J l) (H.J d) ↔ _
  rw [H.image_first,H.image_middle]

end Huge.Witness

/-- There is no request size or sequence of rows in the hypotheses.
For each witness the hierarchy is needed at the old width, and padding
and the single new trajectory are statements about the collapsed target. -/
theorem upper_of_collapsed_rows (Row : SetTheorySemisentence 6)
    (build : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l d U : V, ∀ H : Huge.Witness k l d U,
        Nonempty (Internal.Hierarchy Row d) ∧ H.PreservesRows Row ∧
          H.RowAt Row (H.J d) k l d (H.J d)) :
    twoHuge ⊢ Omega.translation.translate F := by
  apply Internal.upper_of_rows Row
  intro V _ _ _ k l d U H
  obtain ⟨family,pad,new⟩ := build V k l d U H
  exact ⟨family,H.pads_of_preserves pad,(H.new_iff Row).mpr new⟩

end Cardinals.Triples
end

