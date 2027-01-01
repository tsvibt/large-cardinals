module
public import Replay.UniformSentence
public import Replay.RelayFormula

@[expose] public section

/-! Exact-depth feedback in binary arithmetic. A single budget
variable supplies both the depth and the clock budget, including
when that variable denotes a nonstandard number. -/
set_option autoImplicit false
namespace Replay.Host.Arith.Relay
open Product.Family
variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (ρ : ℕ → X)

def test (K N : Tm Empty) : Fm Empty := win K K N

theorem eval_test (K N : Tm Empty) :
    Fm.eval B Empty.elim ρ (test K N) ↔
      Host.Relay.Full.win B (Tm.eval B Empty.elim ρ K) (Tm.eval B Empty.elim ρ K)
        (Tm.eval B Empty.elim ρ N) :=
  eval_win B ρ K K N

def success : Fm Empty :=
  .ex (.conj (.lt (.var 1) (.var 0)) (test (.var 1) (.var 0)))

def every : Fm Empty := .all (.imp (.lt .zero (.var 0)) success)

def often : Fm Empty := .all (.ex (.conj (.lt (.var 1) (.var 0)) success))

theorem eval_success : Fm.eval B Empty.elim ρ success ↔
    ∃ N, ρ 0 < N ∧ Host.Relay.Full.win B (ρ 0) (ρ 0) N := by
  simp only [success,Fm.eval,eval_test,Tm.eval,push]

theorem eval_every : Fm.eval B Empty.elim ρ every ↔
    ∀ K, R.ops.base < K → ∃ N, K < N ∧ Host.Relay.Full.win B K K N := by
  simp only [every,Fm.eval,eval_success,Tm.eval,push]

theorem eval_often : Fm.eval B Empty.elim ρ often ↔
    ∀ a, ∃ K, a < K ∧ ∃ N, K < N ∧ Host.Relay.Full.win B K K N := by
  simp only [often,Fm.eval,eval_success,Tm.eval,push]

/-- The only free variable is the budget. The input height r and
the witness height s can be chosen independently. -/
def bound (r s : ℕ) (φ : ArForm) : Fm Empty :=
  let input : Fm Empty := .neg (.lt (towerTerm r (.var 2)) (.var 0))
  let result := Fm.conj (.lt (towerTerm s (.var 0)) (.var 2))
    (arForm [.var 0,.var 1] φ)
  .all (.imp (test (.var 1) (.var 0)) (.all (.imp input (.ex result))))

theorem eval_bound (r s : ℕ) (φ : ArForm) :
    Fm.eval B Empty.elim ρ (bound r s φ) ↔
      ∀ N, Host.Relay.Full.win B (ρ 0) (ρ 0) N →
        ∀ a, a ≤ tower R r (ρ 0) → ∃ b, tower R s b < N ∧ φ.sat R.ops [b,a] := by
  simp only [bound,Fm.eval,eval_test,eval_towerTerm,eval_arForm,
    List.map_cons,List.map_nil,Tm.eval,push,not_lt]

theorem every_closed : every.arity = 0 := by
  simp only [every,success,test,Fm.arity,Tm.arity,test_arity]
  rfl

theorem often_closed : often.arity = 0 := by
  simp only [often,success,test,Fm.arity,Tm.arity,test_arity]
  rfl

end Replay.Host.Arith.Relay
