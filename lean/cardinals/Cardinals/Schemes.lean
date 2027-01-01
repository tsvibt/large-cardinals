module

public import Foundation.FirstOrder.LK.Basic

@[expose] public section

/-! External unions of theories. No internal quantification over the naturals of a model. -/
open FFL FFL.FirstOrder FFL.Entailment

namespace Cardinals.Schemes

variable {L : Language} {T : ℕ → Theory L} {φ : Sentence L}

private theorem bounded (mono : Monotone T) {s : Theory L} (fin : s.Finite)
    (sub : s ⊆ ⋃ n, T n) : ∃ n, s ⊆ T n := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨ha, hs⟩ := Set.insert_subset_iff.mp sub
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := ih hs
    exact ⟨max i j, Set.insert_subset_iff.mpr
      ⟨mono (le_max_left i j) hi, hj.trans (mono (le_max_right i j))⟩⟩

/-- Every derivation in the union uses a bounded stage, possibly depending on the proof. -/
theorem provable_iff (mono : Monotone T) : (⋃ n, T n) ⊢ φ ↔ ∃ n, T n ⊢ φ := by
  constructor
  · intro h
    obtain ⟨s, sub, fin, hs⟩ := Entailment.Compact.finite_provable h
    obtain ⟨n, hn⟩ := bounded mono ((Set.adjunctiveSet_finite_iff s).mp fin) sub
    exact ⟨n, Entailment.Axiomatized.weakening hn hs⟩
  · rintro ⟨n, hn⟩
    exact Entailment.Axiomatized.weakening (Set.subset_iUnion T n) hn

theorem consistent_iff (mono : Monotone T) :
    Consistent (⋃ n, T n) ↔ ∀ n, Consistent (T n) := by
  simp only [consistent_iff_unprovable_bot]
  change (¬ ((⋃ n, T n) ⊢ ⊥)) ↔ ∀ n, ¬ (T n ⊢ ⊥)
  rw [provable_iff mono, not_exists]

/-- Start with B and add the first n members of a family of sentences. -/
def stage (B : Theory L) (A : ℕ → Sentence L) (n : ℕ) : Theory L :=
  B ∪ A '' Set.Iio n

theorem stage_mono (B : Theory L) (A : ℕ → Sentence L) : Monotone (stage B A) :=
  fun _ _ h => Set.union_subset_union_right _ (Set.image_mono (Set.Iio_subset_Iio h))

theorem union_stage (B : Theory L) (A : ℕ → Sentence L) :
    (⋃ n, stage B A n) = B ∪ Set.range A := by
  ext ψ
  simp only [Set.mem_iUnion, stage, Set.mem_union, Set.mem_image, Set.mem_Iio, Set.mem_range]
  constructor
  · rintro ⟨n, h | ⟨k, _, eq⟩⟩
    · exact .inl h
    · exact .inr ⟨k, eq⟩
  · rintro (h | ⟨k, eq⟩)
    · exact ⟨0, .inl h⟩
    · exact ⟨k+1, .inr ⟨k, Nat.lt_succ_self k, eq⟩⟩

end Cardinals.Schemes
