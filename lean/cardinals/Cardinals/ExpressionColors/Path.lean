module

public import Cardinals.ExpressionColors.Projection

/-! Part A §5, Lemma 1. The index counts edges, so there are n + 1 vertices. -/
@[expose] public section
namespace Cardinals.ExpressionColors.Ranked.Domain

variable {α : Type} {s : Nat} {A : Ranked α s} (D : A.Domain)

inductive Path (a : α) : Nat → α → Prop
  | start (ha : D.mem a) (ne : a ≠ A.e) : Path a 0 a
  | step {n x} (prev : Path a n x) (y : α) (hy : D.mem y) (ne : A.op x y ≠ A.e) :
      Path a (n + 1) (A.op x y)

variable {D} {a x p : α} {n : Nat}

theorem Path.last (h : D.Path a n x) : D.mem x ∧ x ≠ A.e := by
  induction h with
  | start ha ne => exact ⟨ha, ne⟩
  | step _ _ hy ne ih => exact ⟨D.mul ih.1 hy, ne⟩

/-- Either the projection survives, or record the first killed vertex, the
number of earlier vertices and the remaining path in its row image. -/
theorem Path.split (h : D.Path a n x) (hp : D.Highest p) {b : Nat}
    (bound : ∀ i z, (D.project p).Path (A.op p a) i z → i + 1 < b) (pos : 0 < b) :
    (D.project p).Path (A.op p a) n (A.op p x) ∨
    ∃ t i, D.Highest t ∧ i < b ∧ ((x = t ∧ n = i) ∨
      ∃ u j, (D.project t).Path u j x ∧ n = i + 1 + j) := by
  induction h with
  | start ha ne =>
    by_cases e : A.op p a = A.e
    · exact .inr ⟨a, 0, D.highest_of_killed hp ha ne e, pos, .inl ⟨rfl, rfl⟩⟩
    · exact .inl (.start ⟨a, ha, rfl⟩ e)
  | @step n z prev y hy ne ih =>
    rcases ih with h | ⟨t, i, ht, hi, h⟩
    · by_cases e : A.op p (A.op z y) = A.e
      · exact .inr ⟨_, _, D.highest_of_killed hp (D.mul prev.last.1 hy) ne e,
          bound _ _ h, .inl ⟨rfl, rfl⟩⟩
      · rw [A.ld] at e ⊢
        exact .inl (.step h _ ⟨y, hy, rfl⟩ e)
    · right
      refine ⟨t, i, ht, hi, .inr ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨u, j, tail, rfl⟩
      · exact ⟨_, 0, .start ⟨y, hy, rfl⟩ ne, rfl⟩
      · have eq : A.op z (A.op t y) = A.op z y := by
          rw [A.ld, D.kill_highest ht prev.last.1 prev.last.2, A.unit_left]
        exact ⟨u, j + 1, eq ▸ tail.step (A.op t y) ⟨y, hy, rfl⟩ (eq.symm ▸ ne), rfl⟩

theorem Path.bound (h : D.Path a n x) {r : Nat} (hr : D.levels.card ≤ r) :
    n + 1 < 2 ^ r := by
  induction r generalizing D a n x with
  | zero => exact False.elim (Nat.not_lt_of_ge hr
      (Finset.card_pos.mpr ⟨_, D.mem_levels.mpr ⟨_, h.last.1, h.last.2, rfl⟩⟩))
  | succ r ih =>
    obtain ⟨p, hp⟩ := D.get_highest h.last.1 h.last.2
    have small {t : α} (ht : D.Highest t) : (D.project t).levels.card ≤ r :=
      Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (D.drop ht.1 ht.2.1) hr)
    have pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    rcases h.split hp (fun _ _ path => ih path (small hp)) pos with path | ⟨t, i, ht, hi, tail⟩
    · have := ih path (small hp)
      omega
    · rcases tail with ⟨_, rfl⟩ | ⟨u, j, path, rfl⟩
      · omega
      · have := ih path (small ht)
        omega

theorem Path.length_le (h : D.Path a n x) {r : Nat} (hr : D.levels.card ≤ r) :
    n + 1 ≤ 2 ^ r - 1 := by
  have := h.bound hr
  omega

end Cardinals.ExpressionColors.Ranked.Domain
