module

public import Cardinals.ExpressionColors.Transport
public import Cardinals.ExpressionColors.Size
public import Cardinals.ExpressionColors.Stages

/-! Theorem 3 and the forward implication of Theorem A, Part A §§6–7. -/
@[expose] public section
namespace Cardinals.ExpressionColors

variable {α : Type} {s k n : Nat}

theorem Rules.extract {ι : Type} [Fintype ι] {h : Term ι → Nat} (R : Rules s h) :
    ∃ n ≤ B s (Fintype.card ι), ∃ A : Ranked (Fin n) s, ∃ v : Term ι → Fin n,
      Function.Surjective v ∧ (∀ x, A.level (v x) = h x) ∧
      (∀ x y, A.op (v x) (v y) = v (x.mul y)) ∧ v .e = A.e := by
  obtain ⟨n, hn, ⟨f⟩⟩ := Ranked.finite_table (A := R.algebra) R.generated
  refine ⟨n, hn, R.algebra.relabel f, fun t => f (val h t), ?_,
    fun t => R.algebra.relabel_level f (val h t),
    fun x y => R.algebra.relabel_op f (val h x) (val h y), rfl⟩
  intro i
  obtain ⟨⟨t⟩, rfl⟩ := f.surjective i
  exact ⟨t, rfl⟩

def Rows (A : Ranked α s) (M : Marks k s) : Prop :=
  ∀ i j l r, i < j → j < l → l < r →
    ∃ x, A.level x = M.c i ∧ A.level (A.op x x) = M.c j ∧
      A.level (A.op x (A.op x x)) = M.c l ∧
      ∀ y, A.level y < M.c l → A.level (A.op x y) < M.c r

theorem Global.rows {M : Marks k s} (H : Global M) :
    ∃ n ≤ B s (k.choose 4), ∃ A : Ranked (Fin n) s, Rows A M := by
  obtain ⟨h, R, letters⟩ := H
  obtain ⟨n, hn, A, v, onto, level, op, _⟩ := R.extract
  rw [card_quad] at hn
  refine ⟨n, hn, A, fun i j l r ij jl lr => ?_⟩
  obtain ⟨q, rfl, rfl, rfl, rfl⟩ := quad_exists ij jl lr
  refine ⟨v (.letter q), ?_⟩
  simp only [op, level]
  obtain ⟨a,b,c,_⟩ := letters q .e
  refine ⟨a,b,c, fun y => ?_⟩
  obtain ⟨t, rfl⟩ := onto y
  rw [level, op, level]
  exact (letters q t).2.2.2

/-- Each index below the last occurs in one of the first three positions. -/
theorem Rows.realized {A : Ranked α s} {M : Marks (k+1) s} (R : Rows A M)
    (hk : 3 ≤ k) (i : Fin k) : ∃ x, A.level x = M.c i.castSucc := by
  let a : Fin (k+1) := ⟨0, by omega⟩
  let b : Fin (k+1) := ⟨1, by omega⟩
  let c : Fin (k+1) := ⟨2, by omega⟩
  have ab : a < b := Nat.lt_succ_self 0
  by_cases hi : b < i.castSucc
  · obtain ⟨x, _, _, eq, _⟩ := R a b i.castSucc (Fin.last k) ab hi i.isLt
    exact ⟨_, eq⟩
  · obtain ⟨x, ha, hb, _⟩ := R a b c (Fin.last k) ab (Nat.lt_succ_self 1) hk
    have : i.castSucc = a ∨ i.castSucc = b := by
      change ¬ 1 < i.val at hi
      rw [Fin.ext_iff, Fin.ext_iff]
      change i.val = 0 ∨ i.val = 1
      omega
    rcases this with eq | eq
    · rw [eq]; exact ⟨_, ha⟩
    · rw [eq]; exact ⟨_, hb⟩

theorem Rows.isF {A : Ranked α s} {M : Marks (k+1) s} (R : Rows A M)
    (hk : 3 ≤ k) : ∃ m : Fin k → α, A.toTable.IsF m := by
  let m := fun i => (R.realized hk i).choose
  have level (i) : A.level (m i) = M.c i.castSucc := (R.realized hk i).choose_spec
  have three (i j l : Fin k) (x : α) (a : A.level x = M.c i.castSucc)
      (b : A.level (A.op x x) = M.c j.castSucc)
      (c : A.level (A.op x (A.op x x)) = M.c l.castSucc) :
      A.toTable.three x (m i) (m j) (m l) :=
    ⟨A.tie_of_eq (a.trans (level i).symm), A.tie_of_eq (b.trans (level j).symm),
      A.tie_of_eq (c.trans (level l).symm)⟩
  refine ⟨m, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    rw [A.lt_iff, level, (A.top _).mpr rfl]
    exact M.below _
  · intro i j ij
    rw [A.lt_iff, level, level]
    exact M.inc ij
  · intro i j l ij jl
    obtain ⟨x,a,b,c,_⟩ := R i.castSucc j.castSucc l.castSucc (Fin.last k) ij jl l.isLt
    exact ⟨x, three i j l x a b c⟩
  · intro i j l r ij jl lr
    obtain ⟨x,a,b,c,d⟩ := R i.castSucc j.castSucc l.castSucc r.castSucc ij jl lr
    refine ⟨x, three i j l x a b c, fun y hy => ?_⟩
    rw [A.lt_iff, level] at hy ⊢
    exact d y hy

theorem bounded_reduction {M : Marks (k+1) s} {L : Listing (k+1)} (hk : 3 ≤ k)
    (H : ∀ N, Stage L M N) : BoundedF k (B s ((k+1).choose 4)) := by
  obtain ⟨n, hn, A, R⟩ := (compact H).rows
  exact ⟨n, hn, A.toTable, R.isF hk⟩

theorem BoundedF.restrict {l b : Nat} (H : BoundedF k b) (le : l ≤ k) : BoundedF l b := by
  obtain ⟨n, hn, T, m, ⟨h, inc⟩, tr, live⟩ := H
  let f := Fin.castLE le
  exact ⟨n, hn, T, fun i => m (f i), ⟨fun i => h _, fun i j ij => inc (f i) (f j) ij⟩,
    fun i j l ij jl => tr (f i) (f j) (f l) ij jl,
    fun i j l r ij jl lr => live (f i) (f j) (f l) (f r) ij jl lr⟩

theorem bounded_small {M : Marks 4 s} {L : Listing 4} (hk : k ≤ 3)
    (H : ∀ N, Stage L M N) : BoundedF k (B s (Nat.choose 4 4)) :=
  (bounded_reduction (k := 3) (by decide) H).restrict hk

theorem FC.toF (hk : 3 ≤ k) (H : FC (k+1)) : F k := by
  obtain ⟨_, _, stages⟩ := H
  exact (bounded_reduction hk stages).forget

theorem FC.small (hk : k ≤ 3) (H : FC 4) : F k := by
  obtain ⟨_, _, stages⟩ := H
  exact (bounded_small hk stages).forget

end Cardinals.ExpressionColors
