module

public import Cardinals.FourthMark.Statement
public import Mathlib.Data.Nat.Find

/-! A pure strategy in response form, as a causal map from the opponent's moves.
The first player's output in round i depends only on earlier rounds.
The second player may also use the first player's move in round i. -/

@[expose] public section
namespace Cardinals.FourthMark

variable {n : ℕ} {s : Bool}

structure Strategy (s : Bool) (n : ℕ) where
  play : (Fin n → Bool) → Fin n → Bool
  causal : ∀ u v i, (∀ j, pos (!s) j < pos s i → u j = v j) → play u i = play v i

def Strategy.row (σ : Strategy s n) (u : Fin n → Bool) : Row n :=
  fun t => if t = s then σ.play u else u

theorem Strategy.free (σ : Strategy s n) (u : Fin n → Bool) : σ.row u (!s) = u := by
  cases s <;> simp [row]

theorem Strategy.injective (σ : Strategy s n) : Function.Injective σ.row := by
  intro u v h
  exact (σ.free u).symm.trans ((congrFun h (!s)).trans (σ.free v))

noncomputable def Strategy.rows (σ : Strategy s n) : Finset (Row n) := by
  classical
  exact Finset.univ.image σ.row

theorem Strategy.count (σ : Strategy s n) : σ.rows.card = 2^n := by
  classical
  unfold rows
  rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fun]
  simp

theorem first_exists {x y : Row n} (ne : x ≠ y) : ∃ j, First x y j := by
  classical
  have diff : ∃ j, ∃ t i, pos t i = j ∧ x t i ≠ y t i := by
    by_contra h
    apply ne
    funext t i
    by_contra bad
    exact h ⟨_,t,i,rfl,bad⟩
  refine ⟨Nat.find diff, Nat.find_spec diff, ?_⟩
  intro t i le
  have hp : 0 < pos t i := by unfold pos; split <;> omega
  by_contra bad
  exact Nat.find_min diff (show pos t i < Nat.find diff by omega) ⟨t,i,rfl,bad⟩

/-- Parity of the fourth mark needed by a winner playing s. -/
def winning (s : Bool) : ℕ := if s then 1 else 0

theorem Strategy.parity (σ : Strategy s n) {x y : Row n}
    (hx : x ∈ σ.rows) (hy : y ∈ σ.rows) {j : ℕ} (first : First x y j) :
    j % 2 = winning s := by
  classical
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨t,i,rfl,ne⟩,agree⟩ := first
  have other : t ≠ s := by
    intro e
    subst t
    apply ne
    simp only [row, ite_true]
    apply σ.causal
    intro l lt
    have h := agree (!s) l (by omega)
    rwa [σ.free, σ.free] at h
  cases s <;> cases t <;> first | exact (other rfl).elim | simp [pos, winning]

end Cardinals.FourthMark
