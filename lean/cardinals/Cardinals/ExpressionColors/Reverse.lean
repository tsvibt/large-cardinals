module

public import Cardinals.ExpressionColors.Evaluation
public import Cardinals.ExpressionColors.Stages

/-! Part A §7, reverse direction. The palette may have unused colors. -/
@[expose] public section
namespace Cardinals.ExpressionColors

open Triples
open scoped Classical

namespace Ranking
variable {n : Nat} (T : Table (Fin n) 3)

noncomputable def lower (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun z => T.le z x

noncomputable def rank (x : Fin n) : Nat := (lower T x).card

theorem mem (x z : Fin n) : z ∈ lower T x ↔ T.le z x := by
  simp [lower]

theorem subset {x y : Fin n} (h : T.le x y) : lower T x ⊆ lower T y :=
  fun z hz => (mem T y z).mpr (T.trans ((mem T x z).mp hz) h)

theorem le (x y : Fin n) : T.le x y ↔ rank T x ≤ rank T y := by
  refine ⟨fun h => Finset.card_le_card (subset T h), fun h => ?_⟩
  by_contra hn
  have hy := (T.total x y).resolve_left hn
  have proper : lower T y ⊂ lower T x :=
    ⟨subset T hy, fun sub => hn ((mem T y x).mp (sub ((mem T x x).mpr (T.refl x))))⟩
  exact Nat.not_le_of_gt (Finset.card_lt_card proper) h

theorem bound (x : Fin n) : rank T x ≤ rank T T.e := by
  apply (le T _ _).mp
  change T.op x (T.op x (T.op x T.e)) = T.e
  rw [T.zero_right, T.zero_right, T.zero_right]

/-- Review repair (b4). The cube of left translation by e is the identity. -/
theorem top (x : Fin n) : rank T x = rank T T.e ↔ x = T.e := by
  refine ⟨fun eq => ?_, fun eq => congrArg (rank T) eq⟩
  have h := (le T T.e x).mpr eq.ge
  change T.op T.e (T.op T.e (T.op T.e x)) = T.e at h
  rwa [T.unit_left, T.unit_left, T.unit_left] at h

theorem lt (x y : Fin n) : T.lt x y ↔ rank T x < rank T y :=
  (not_congr (le T y x)).trans Nat.not_le

theorem tie {x y : Fin n} (h : T.tie x y) : rank T x = rank T y :=
  Nat.le_antisymm ((le T _ _).mp h.1) ((le T _ _).mp h.2)

noncomputable def ranked : Ranked (Fin n) (rank T T.e) :=
  rankedOfTest T.e T.op (rank T) T.unit_left T.zero_right T.ld
    (bound T) (top T) (le T)

end Ranking

variable {k : Nat}

theorem F.global (H : F k) : ∃ s, ∃ M : Marks k s, Global M := by
  obtain ⟨n, T, m, marked, _, live⟩ := H
  let M : Marks k (Ranking.rank T T.e) :=
    ⟨fun i => Ranking.rank T (m i),
      fun i j ij => (Ranking.lt T _ _).mp (marked.2 i j ij),
      fun i => (Ranking.lt T _ _).mp (marked.1 i)⟩
  have rows (q : Quad k) := live (idx q 0) (idx q 1) (idx q 2) (idx q 3)
    ((idx q).strictMono (by decide)) ((idx q).strictMono (by decide))
    ((idx q).strictMono (by decide))
  let g := fun q => (rows q).choose
  refine ⟨_, M, _, evaluation (Ranking.ranked T) g, fun q y => ?_⟩
  obtain ⟨⟨a,b,c⟩,d⟩ := (rows q).choose_spec
  exact ⟨Ranking.tie T a, Ranking.tie T b, Ranking.tie T c,
    fun hy => (Ranking.lt T _ _).mp (d (y.eval T g) ((Ranking.lt T _ _).mpr hy))⟩

theorem F.toFC (H : F k) : FC k := by
  obtain ⟨s, M, h⟩ := H.global
  exact ⟨s, M, h.stage _⟩

end Cardinals.ExpressionColors
