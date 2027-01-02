module

public import Mathlib.Order.WellFounded

/-! Greedy assignment on a well-order. No symmetry or transitivity of matching is needed. -/

@[expose] public section

namespace Cardinals.GreedyWords

variable {W : Type*} [LinearOrder W] [WellFoundedLT W]

structure Scan (W : Type*) where
  dict : Set W
  hit : W → W → Prop

namespace Scan

variable (s : Scan W)

/-- Recursion consults earlier decisions only, in dictionary order. -/
def kept : W → Prop :=
  wellFounded_lt.fix (C := fun _ : W => Prop) fun w prior =>
    w ∈ s.dict ∧ ¬ ∃ v, ∃ h : v < w, prior v h ∧ s.hit w v

def blockers (w : W) : Set W := {v | v < w ∧ s.kept v ∧ s.hit w v}

theorem step (w : W) : s.kept w ↔ w ∈ s.dict ∧ ¬ (s.blockers w).Nonempty := by
  unfold kept
  rw [WellFounded.fix_eq]
  simp only [blockers, Set.Nonempty, Set.mem_ofPred_eq, kept, exists_prop]

theorem mem {w : W} (h : s.kept w) : w ∈ s.dict := ((s.step w).mp h).1

open Classical in
noncomputable def rep (w : W) : W :=
  if h : (s.blockers w).Nonempty then wellFounded_lt.min _ h else w

theorem first {w : W} (h : (s.blockers w).Nonempty) :
    s.rep w ∈ s.blockers w ∧ ∀ v ∈ s.blockers w, s.rep w ≤ v := by
  rw [rep, dite_eq_left h]
  exact ⟨wellFounded_lt.min_mem _ h, fun _ hv => le_of_not_gt (wellFounded_lt.not_lt_min _ hv)⟩

theorem self {w : W} (h : s.kept w) : s.rep w = w := by
  rw [rep, dite_eq_right ((s.step w).mp h).2]

theorem blocks {w : W} (hw : w ∈ s.dict) (h : ¬s.kept w) :
    s.rep w ∈ s.blockers w := by
  exact (s.first (Classical.byContradiction fun hn => h ((s.step w).mpr ⟨hw, hn⟩))).1

theorem rep_kept {w : W} (hw : w ∈ s.dict) : s.kept (s.rep w) := by
  by_cases h : s.kept w
  · rwa [s.self h]
  exact (s.blocks hw h).2.1

theorem kept_iff {w : W} (hw : w ∈ s.dict) : s.kept w ↔ s.rep w = w := by
  refine ⟨s.self, fun e => ?_⟩
  exact e ▸ s.rep_kept hw

theorem first_iff {w v : W} (hv : v < w) :
    s.rep w = v ↔ v ∈ s.blockers w ∧ ∀ u ∈ s.blockers w, v ≤ u := by
  constructor
  · rintro rfl
    by_cases h : (s.blockers w).Nonempty
    · exact s.first h
    rw [rep, dite_eq_right h] at hv
    exact (lt_irrefl _ hv).elim
  · rintro ⟨h, least⟩
    have f := s.first ⟨v, h⟩
    exact le_antisymm (f.2 _ h) (least _ f.1)

/-- Restriction may also change the test, provided retained comparisons agree. -/
theorem restrict (t : Scan W) (sub : t.dict ⊆ s.dict)
    (closed : ∀ w ∈ t.dict, s.rep w ∈ t.dict)
    (agree : ∀ w ∈ t.dict, ∀ v ∈ t.dict, t.hit w v ↔ s.hit w v) :
    ∀ w ∈ t.dict, (t.kept w ↔ s.kept w) ∧ t.rep w = s.rep w := by
  intro w
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    intro hw
    have down : ∀ v ∈ t.blockers w, v ∈ s.blockers w := by
      rintro v ⟨lt, k, a⟩
      have hv := t.mem k
      exact ⟨lt, (ih v lt hv).1.mp k, (agree w hw v hv).mp a⟩
    by_cases k : s.kept w
    · have l := (t.step w).mpr ⟨hw, fun ⟨v, h⟩ =>
        ((s.step w).mp k).2 ⟨v, down v h⟩⟩
      exact ⟨iff_of_true l k, (t.self l).trans (s.self k).symm⟩
    · obtain ⟨lt, keep, a⟩ := s.blocks (sub hw) k
      have hv := closed w hw
      have b : s.rep w ∈ t.blockers w :=
        ⟨lt, (ih _ lt hv).1.mpr keep, (agree w hw _ hv).mpr a⟩
      have f := (s.first ⟨_, down _ b⟩).2
      exact ⟨iff_of_false (fun l => ((t.step w).mp l).2 ⟨_, b⟩) k,
        (t.first_iff lt).mpr ⟨b, fun v h => f v (down v h)⟩⟩

/-- Only one layer of representatives is required. -/
noncomputable def shrink (U : Set W) : Set W := U ∪ s.rep '' U

theorem shrink_sub {U : Set W} (h : U ⊆ s.dict) : s.shrink U ⊆ s.dict := by
  rintro _ (hw | ⟨w, hw, rfl⟩)
  · exact h hw
  · exact s.mem (s.rep_kept (h hw))

theorem shrink_closed {U : Set W} (h : U ⊆ s.dict) :
    ∀ w ∈ s.shrink U, s.rep w ∈ s.shrink U := by
  rintro w (hw | ⟨v, hv, rfl⟩)
  · exact Or.inr ⟨w, hw, rfl⟩
  · rw [s.self (s.rep_kept (h hv))]
    exact Or.inr ⟨v, hv, rfl⟩

end Scan
end Cardinals.GreedyWords
