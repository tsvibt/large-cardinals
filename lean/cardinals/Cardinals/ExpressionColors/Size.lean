module

public import Cardinals.ExpressionColors.Path
public import Cardinals.ExpressionColors.Terms
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin

/-! Part A §6. Count endpoints by depth using finite unions of successor
sets. This gives the same bound as coding a path by successor ranks. -/
@[expose] public section
namespace Cardinals.ExpressionColors

def B : Nat → Nat → Nat
  | 0, _ => 1
  | r + 1, m => 1 + m * ∑ j ∈ Finset.range (2 ^ (r+1)), B r m ^ j

namespace Ranked
variable {α ι : Type} {s : Nat} {A : Ranked α s}

def whole (A : Ranked α s) : A.Domain where
  mem _ := True
  unit := trivial
  mul _ _ := trivial

namespace Domain
variable {D : A.Domain} {g : ι → α}

structure Generates (D : A.Domain) (g : ι → α) : Prop where
  mem : ∀ i, D.mem (g i)
  hit : ∀ x, D.mem x → ∃ t : Term ι, t.eval A.toTable g = x

theorem Generates.eval_mem (G : D.Generates g) (t : Term ι) :
    D.mem (t.eval A.toTable g) := by
  induction t with
  | e => exact D.unit
  | letter i => exact G.mem i
  | mul _ _ ih jh => exact D.mul ih jh

theorem Generates.project (G : D.Generates g) (p : α) :
    (D.project p).Generates (fun i => A.op p (g i)) := by
  refine ⟨fun i => ⟨_, G.mem i, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, rfl⟩ := G.hit _ hx
  refine ⟨t, ?_⟩
  clear hx
  induction t with
  | e => exact (A.zero_right p).symm
  | letter => rfl
  | mul x y ih jh => rw [Term.eval, ih, jh, Term.eval]; exact (A.ld _ _ _).symm

theorem Generates.reach (G : D.Generates g) (x : α) (hx : D.mem x) (ne : x ≠ A.e) :
    ∃ i j, D.Path (g i) j x := by
  obtain ⟨t, rfl⟩ := G.hit _ hx
  clear hx
  induction t with
  | e => exact False.elim (ne rfl)
  | letter i => exact ⟨i, 0, .start (G.mem i) ne⟩
  | mul u v ih jh =>
    by_cases eq : u.eval A.toTable g = A.e
    · rw [Term.eval, eq, A.unit_left] at ne ⊢
      exact jh ne
    · obtain ⟨i, j, path⟩ := ih eq
      exact ⟨i, j+1, path.step _ (G.eval_mem v) ne⟩

variable [Fintype ι]

/-- A finite cover suffices. It need not be a subset of the domain. -/
def Covered (D : A.Domain) (b : Nat) : Prop :=
  ∃ F : Finset α, F.card ≤ b ∧ ∀ x, D.mem x → x ∈ F

theorem Generates.cover (G : D.Generates g) {r : Nat} (hr : D.levels.card ≤ r) :
    D.Covered (B r (Fintype.card ι)) := by
  classical
  induction r generalizing D g with
  | zero =>
    refine ⟨{A.e}, by simp [B], fun x hx => Finset.mem_singleton.mpr ?_⟩
    by_contra hn
    exact Nat.not_lt_of_ge hr (Finset.card_pos.mpr
      ⟨_, D.mem_levels.mpr ⟨x, hx, hn, rfl⟩⟩)
  | succ r ih =>
    let m := Fintype.card ι
    let b := B r m
    have rows (x : α) : ∃ F : Finset α, F.card ≤ b ∧
        (D.mem x → x ≠ A.e → ∀ y, D.mem y → A.op x y ∈ F) := by
      by_cases cond : D.mem x ∧ x ≠ A.e
      · obtain ⟨F, size, hit⟩ := ih (G.project x)
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (D.drop cond.1 cond.2) hr))
        exact ⟨F, size, fun _ _ y hy => hit _ ⟨y, hy, rfl⟩⟩
      · exact ⟨∅, Nat.zero_le _, fun hx ne => False.elim (cond ⟨hx, ne⟩)⟩
    let row := fun x => (rows x).choose
    let layer : Nat → Finset α := Nat.rec (Finset.univ.image g) (fun _ F => F.biUnion row)
    have size (j : Nat) : (layer j).card ≤ m * b ^ j := by
      induction j with
      | zero =>
        rw [Nat.pow_zero, Nat.mul_one]
        exact Finset.card_image_le
      | succ j hj =>
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        exact (Finset.card_biUnion_le_card_mul (layer j) row b
          (fun x _ => (rows x).choose_spec.1)).trans (Nat.mul_le_mul_right b hj)
    have hit {a x : α} {j : Nat} (h : D.Path a j x) (ha : a ∈ layer 0) :
        x ∈ layer j := by
      induction h with
      | start => exact ha
      | step prev y hy _ hp =>
        exact Finset.mem_biUnion.mpr
          ⟨_, hp, (rows _).choose_spec.2 prev.last.1 prev.last.2 y hy⟩
    let J := Finset.range (2 ^ (r+1))
    let U := J.biUnion layer
    refine ⟨insert A.e U, ?_, fun x hx => ?_⟩
    · have hU : U.card ≤ m * ∑ j ∈ J, b ^ j := by
        have dist (l : Nat) :
            m * ∑ j ∈ Finset.range l, b ^ j = ∑ j ∈ Finset.range l, m * b ^ j := by
          induction l with
          | zero => simp
          | succ l ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_add, ih]
        unfold J
        rw [dist]
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => size j)
      rw [B, Nat.add_comm 1]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hU 1)
    · by_cases ne : x = A.e
      · exact Finset.mem_insert.mpr (.inl ne)
      obtain ⟨i, j, path⟩ := G.reach x hx ne
      have hj := path.bound hr
      exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self _) hj),
          hit path (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩))

theorem Generates.distinct_bound (G : D.Generates g) {r : Nat} (hr : D.levels.card ≤ r)
    (xs : List α) (hd : xs.Nodup) (hx : ∀ x ∈ xs, D.mem x) :
    xs.length ≤ B r (Fintype.card ι) := by
  classical
  obtain ⟨F, size, hit⟩ := G.cover hr
  rw [← List.toFinset_card_of_nodup hd]
  exact (Finset.card_le_card (fun _ h => hit _ (hx _ (List.mem_toFinset.mp h)))).trans size

end Domain

theorem finite_table [Fintype ι] {g : ι → α} (hg : Function.Surjective (Term.eval A.toTable g)) :
    ∃ n ≤ B s (Fintype.card ι), Nonempty (α ≃ Fin n) := by
  have G : A.whole.Generates g := ⟨fun _ => trivial, fun x _ => hg x⟩
  obtain ⟨F, size, hit⟩ := G.cover A.whole.levels_bound
  let _ : Fintype α := ⟨F, fun x => hit x trivial⟩
  exact ⟨_, size, ⟨Fintype.equivFin α⟩⟩

end Ranked
end Cardinals.ExpressionColors
