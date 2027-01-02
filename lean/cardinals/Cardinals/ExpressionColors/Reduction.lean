module

public import Cardinals.ExpressionColors.Forward
public import Cardinals.ExpressionColors.Reverse
public import Mathlib.Data.Fintype.Pi

/-! Part A §7. The equivalence is for arbitrarily many marks. -/
@[expose] public section
namespace Cardinals.ExpressionColors

theorem fc_iff_f : (∀ k, FC k) ↔ ∀ k, F k := by
  refine ⟨fun h k => ?_, fun h k => (h k).toFC⟩
  by_cases hk : 3 ≤ k
  · exact (h (k+1)).toF hk
  · exact (h 4).small (by omega)

variable {k s : Nat}

theorem Stage.restrict {M : Marks k s} {L : Listing k} {N n : Nat} (h : Stage L M N)
    (le : n ≤ N) : Stage L M n := by
  obtain ⟨f, ok⟩ := h
  refine ⟨fun t => extend f t, fun i hi => Probe.agree _ (ok i (Nat.lt_of_lt_of_le hi le)) ?_⟩
  intro t ht
  have mem : t ∈ mentioned L M n := Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ht⟩
  unfold extend
  rw [dite_eq_left mem]

instance : Finite (Marks k s) := by
  let code (M : Marks k s) (i : Fin k) : Fin s := ⟨M.c i, M.below i⟩
  apply Finite.of_injective code
  rintro ⟨a, ha, ba⟩ ⟨b, hb, bb⟩ eq
  have e : a = b := funext fun i => congrArg Fin.val (congrFun eq i)
  cases e
  rfl

open Filter in
/-- Corollary 4. No uniformity in the palette size and no effective cutoff claimed. -/
theorem finite_cutoff (hk : 3 ≤ k) (s : Nat) (L : Listing (k+1)) :
    ∃ N, (∃ M : Marks (k+1) s, Stage L M N) → BoundedF k (B s ((k+1).choose 4)) := by
  by_cases h : ∀ N, ∃ M : Marks (k+1) s, Stage L M N
  · have freq : ∃ᶠ N in atTop, ∃ M : Marks (k+1) s, Stage L M N :=
      (Eventually.of_forall h).frequently
    obtain ⟨M, often⟩ := frequently_exists.mp freq
    refine ⟨0, fun _ => bounded_reduction (M := M) (L := L) hk (fun n => ?_)⟩
    obtain ⟨N, le, ok⟩ := frequently_atTop.mp often n
    exact ok.restrict le
  · obtain ⟨N, no⟩ := not_forall.mp h
    exact ⟨N, fun H => False.elim (no H)⟩

end Cardinals.ExpressionColors
