module

public import Cardinals.Triples.TreeCritical
public import Cardinals.Triples.TreeEnumeration
public import Cardinals.Triples.TreeComparison

/-!
# Size hypotheses for the old-width comparison

This specializes the two inductions to the concrete forest used by
upper_of_tree_agreement. The fixed-point field and equality of levels
through κ only require the size estimates strictly below κ. The bound on
the last family supplies the exact enumeration needed for the new row.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U E I s x : V}

theorem Trees.Forest.limit_iff {A : V → V → Prop} (a : Forest I E A) (stable : Stable A)
    (h : Iteration.Inaccessible s) (hi : s ∈ I)
    (small : ∀ r ∈ s, ∃ b ∈ s, CardLE (E ‘ r) b) :
    x ∈ E ‘ s ↔ ∃ u ∈ s, x ∈ E ‘ u :=
  ⟨a.occurs_earlier h hi small,fun ⟨_,hu,m⟩ => a.pad stable hi hu _ m⟩

namespace Huge.Witness
variable (H : Witness k l d U) (f : Forest (succ (succ d)) E Interaction)
    (small : ∀ r ∈ k, ∃ b ∈ k, CardLE (E ‘ r) b)
include H f small

/-- The actual fixed field of Agreement, before any comparison at d+1. -/
theorem fixed_at_gap : ∀ b ∈ (H.J' E) ‘ H.gap, H.J' b.val = b := by
  have src := mem_subset_refl _ _ (mem_subset_refl _ _ (H.middle_sub _ H.step₁))
  have tgt := mem_subset_refl _ _ (H.old_sub _ H.gap_mem)
  exact H.fixed_on_critical_level f src (H.target_forest f) tgt rfl small

theorem levels_through_gap :
    ∀ q ∈ succ H.gap, ((H.J' E) ‘ q).val = E ‘ q.val := by
  have src := mem_subset_refl _ _ (mem_subset_refl _ _ (H.middle_sub _ H.step₁))
  have tgt := mem_subset_refl _ _ (H.old_sub _ H.gap_mem)
  intro q hq
  rcases mem_succ_iff.mp hq with rfl|m
  · exact H.critical_level_eq f src (H.target_forest f) tgt rfl small
      interaction_stable interaction_stable
  have rk : q.val ∈ k := m
  have same : H.J' q.val = q := Subtype.ext (H.fixed _ rk)
  have ev : (H.J' E) ‘ (H.J' q.val) = H.J' (E ‘ q.val) := by
    simpa [Function.comp_def,eq_comm] using H.elem value.dfn ![E ‘ q.val,E,q.val]
  rw [same] at ev
  rw [ev]
  obtain ⟨b,hb,bd⟩ := small _ rk
  obtain ⟨e,enum⟩ := cover_of_cardLE bd
  exact H.short_fixed hb enum (fun i hi =>
    H.critical_label_fixed small (f.pad interaction_stable src rk _ hi) f src)

omit small in
/-- The old level and restricted graph belong to the target by a bound
on the top alone, before identifying the target's own forest at d+1. -/
theorem old_level_and_graph (size : CardLE (E ‘ (succ d)) d) :
    E ‘ (succ d) ∈ H.Target ∧ ∃ g ∈ H.Target, IsFunction g ∧ domain g = E ‘ (succ d) ∧
      ∀ i ∈ E ‘ (succ d), g ‘ i = H.J i := by
  obtain ⟨e,enum⟩ := cover_of_cardLE size
  apply f.last_graph H (mem_succ_self _)
  intro r hr
  rcases mem_succ_iff.mp hr with rfl|m
  · exact ⟨e,enum⟩
  exact ⟨e,fun _ hi => enum _ (f.pad interaction_stable (mem_succ_self _) m _ hi)⟩

omit small in
theorem old_level_mem (size : CardLE (E ‘ (succ d)) d)
    {q : ↥H.Target} (hq : q ∈ succ H.oldWidth) : E ‘ q.val ∈ H.Target := by
  have top := mem_succ_self (succ d)
  have o := H.old_ordinal
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have oq := IsOrdinal.of_mem hq
  have u := H.val_ordinal oq
  have sub := H.val_subset (IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hq))
  rw [H.val_old] at sub
  obtain ⟨e,enum⟩ := cover_of_cardLE size
  have old := (H.old_level_and_graph f size).1
  have pad := f.pad_le interaction_stable top sub
  exact H.covered_mem (fun i => e ‘ i) (by definability)
    (fun _ m => enum _ (pad _ m)) (fun _ m => H.ultra.transitive H.well old (pad _ m))

/-- The missing comparison is confined to widths strictly above the
critical point. The old level at each such width already belongs to M. -/
theorem same_above_gap (size : CardLE (E ‘ (succ d)) d)
    (above : ∀ t ∈ succ H.oldWidth, H.gap ∈ t → E ‘ t.val ∈ H.Target →
      ((H.J' E) ‘ t).val = E ‘ t.val) : H.SameFamilies E := by
  intro t ht
  have o := H.old_ordinal
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have ot := IsOrdinal.of_mem ht
  have kg := IsOrdinal.of_mem H.gap_mem
  rcases IsOrdinal.mem_trichotomy t H.gap with lt|rfl|gt
  · exact H.levels_through_gap f small _ (mem_subset_refl _ _ lt)
  · exact H.levels_through_gap f small _ (mem_succ_self _)
  exact above _ ht gt (H.old_level_mem f size ht)

end Huge.Witness

/-- All remaining obligations are about cardinal bounds or equality of
families strictly above κ and at most ν+1. -/
theorem upper_of_tree_sizes
    (compare : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l d U : V, ∀ H : Huge.Witness k l d U, ∀ E : V,
        Forest (succ (succ d)) E Interaction →
          (∀ r ∈ k, ∃ b ∈ k, CardLE (E ‘ r) b) ∧ CardLE (E ‘ (succ d)) d ∧
          (∀ t ∈ succ H.oldWidth, H.gap ∈ t → E ‘ t.val ∈ H.Target →
            ((H.J' E) ‘ t).val = E ‘ t.val)) :
    twoHuge ⊢ Omega.translation.translate F := by
  apply upper_of_tree_families
  intro V _ _ _ k l d U H E f
  obtain ⟨small,top,above⟩ := compare V k l d U H E f
  have src := mem_subset_refl _ _ (mem_subset_refl _ _ (H.middle_sub _ H.step₁))
  exact ⟨H.same_above_gap f small top above,
    fun _ m => H.critical_label_fixed small m f src, f.last_bij (mem_succ_self _) top⟩

end Cardinals.Triples
end
