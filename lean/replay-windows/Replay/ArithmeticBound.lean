module
public import Replay.ArithmeticGame
public import Replay.ArithmeticMatrix
public import Replay.HostDomination

@[expose] public section

/-! A first-order witness bound for every certified win at a given
budget. The game depth and the height of the exponential tower are
external natural numbers. All comparisons take place inside the host. -/
set_option autoImplicit false
namespace Replay.Host.Arith
open Product.Family
variable {P X : Type} [LinearOrder X] {R : Probe X}

def towerTerm : ℕ → Tm P → Tm P
  | 0, t => t
  | r+1, t => .power (towerTerm r t)

@[simp] theorem eval_towerTerm (B : Binary R) (c : P → X) (ρ : ℕ → X) (r : ℕ) (t : Tm P) :
    Tm.eval B c ρ (towerTerm r t) = tower R r (Tm.eval B c ρ t) := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg R.exp ih

/-- The free variable is the budget K. Under the first three binders
the environment starts with V, cap, N, K. Under the witness binder
it starts with b, a, V, cap, N, K. -/
def bounded (d r : ℕ) (φ : ArForm) : Fm Empty :=
  let win := valid d (.var 2) (.var 1) (.var 3) (.var 0)
  let input : Fm Empty := .neg (.lt (towerTerm r (.var 4)) (.var 0))
  let witness : Fm Empty := .conj (.lt (towerTerm r (.var 0)) (.var 4))
    (arForm [.var 0,.var 1] φ)
  .all (.all (.all (.imp win (.all (.imp input (.ex witness))))))

theorem eval_bounded (B : Binary R) (ρ : ℕ → X) (d r : ℕ) (φ : ArForm) :
    Fm.eval B Empty.elim ρ (bounded d r φ) ↔
      ∀ N cap V, (Format.mk (B := B) N cap d).valid (ρ 0) V →
        ∀ a, a ≤ tower R r (ρ 0) → ∃ b, tower R r b < N ∧ φ.sat R.ops [b,a] := by
  simp only [bounded,Fm.eval,eval_valid,eval_towerTerm,eval_arForm,
    List.map_cons,List.map_nil,Tm.eval,push,not_lt]

theorem bounded_congr (B : Binary R) {ρ σ : ℕ → X} (e : ρ 0 = σ 0) (d r : ℕ) (φ : ArForm) :
    Fm.eval B Empty.elim ρ (bounded d r φ) ↔ Fm.eval B Empty.elim σ (bounded d r φ) := by
  rw [eval_bounded,eval_bounded,e]

/-- At a nonstandard budget a single certificate produces the required
bound, even for inputs that are themselves nonstandard. -/
theorem holds_bounded [Countable X] {B : Binary R} {ρ : ℕ → X} {d : ℕ}
    (h : R.Laws) (ind : B.Induction) (big : h.fuel.Large (ρ 0))
    (φ : ArForm) (hp : Logic.Two.Provable (TheoryAt d) φ.piTwo) (r : ℕ) :
    Fm.eval B Empty.elim ρ (bounded d r φ) := by
  rw [eval_bounded]
  exact fun _ _ _ hv => certificate_bound h ind big hv φ hp r

end Replay.Host.Arith
