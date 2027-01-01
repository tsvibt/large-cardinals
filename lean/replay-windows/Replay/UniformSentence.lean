module
public import Replay.UniformGame
public import Replay.UniformFormula
public import Replay.InternalBounds

@[expose] public section

/-! One sentence for all depths. At a given budget K, one horizon
serves every depth through K. The challenger chooses that depth first.
Every quantity is an arithmetic variable, including the depth. -/
set_option autoImplicit false
namespace Replay.Host.Arith.Uniform
open Product.Family
variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (ρ : ℕ → X)

def win (D K N : Tm Empty) : Fm Empty :=
  let ok := valid N.up.up.up.up.up (.var 4) D.up.up.up.up.up
    (.var 3) (.var 2) (.var 1) K.up.up.up.up.up (.var 0)
  .ex (.ex (.ex (.ex (.ex ok))))

theorem eval_win (D K N : Tm Empty) :
    Fm.eval B Empty.elim ρ (win D K N) ↔
      Host.Uniform.win B (Tm.eval B Empty.elim ρ D) (Tm.eval B Empty.elim ρ K)
        (Tm.eval B Empty.elim ρ N) := by
  simp only [win,Host.Uniform.win,Fm.eval,eval_valid,Tm.eval_up,Tm.eval,push]

def test (K N : Tm Empty) : Fm Empty :=
  .all (.imp (.neg (.lt K.up (.var 0))) (win (.var 0) K.up N.up))

theorem eval_test (K N : Tm Empty) :
    Fm.eval B Empty.elim ρ (test K N) ↔
      Host.Uniform.test B (Tm.eval B Empty.elim ρ K) (Tm.eval B Empty.elim ρ N) := by
  simp only [test,Host.Uniform.test,Fm.eval,eval_win,Tm.eval_up,Tm.eval,push,not_lt]

def success : Fm Empty :=
  .ex (.conj (.lt (.var 1) (.var 0)) (test (.var 1) (.var 0)))

def every : Fm Empty := .all (.imp (.lt .zero (.var 0)) success)

def often : Fm Empty := .all (.ex (.conj (.lt (.var 1) (.var 0)) success))

theorem eval_every : Fm.eval B Empty.elim ρ every ↔ Host.Uniform.every B := by
  simp only [every,success,Host.Uniform.every,Fm.eval,eval_test,Tm.eval,push]

theorem eval_often : Fm.eval B Empty.elim ρ often ↔ Host.Uniform.often B := by
  simp only [often,success,Host.Uniform.often,Fm.eval,eval_test,Tm.eval,push]

/-- The only free variable is the budget. The input height r and
the witness height s can be chosen independently. -/
def bound (r s : ℕ) (φ : ArForm) : Fm Empty :=
  let input : Fm Empty := .neg (.lt (towerTerm r (.var 2)) (.var 0))
  let result := Fm.conj (.lt (towerTerm s (.var 0)) (.var 2))
    (arForm [.var 0,.var 1] φ)
  .all (.imp (test (.var 1) (.var 0)) (.all (.imp input (.ex result))))

theorem eval_bound (r s : ℕ) (φ : ArForm) :
    Fm.eval B Empty.elim ρ (bound r s φ) ↔
      ∀ N, Host.Uniform.test B (ρ 0) N →
        ∀ a, a ≤ tower R r (ρ 0) → ∃ b, tower R s b < N ∧ φ.sat R.ops [b,a] := by
  simp only [bound,Fm.eval,eval_test,eval_towerTerm,eval_arForm,
    List.map_cons,List.map_nil,Tm.eval,push,not_lt]

end Replay.Host.Arith.Uniform
namespace Replay.Host.Arith.Uniform

/- Direct syntactic closure checks, before elimination of the binary
function symbols. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_arity : (test (.var 1) (.var 0)).arity = 2 := by decide +kernel

theorem every_closed : every.arity = 0 := by
  simp only [every,success,Fm.arity,Tm.arity,test_arity]
  rfl

theorem often_closed : often.arity = 0 := by
  simp only [often,success,Fm.arity,Tm.arity,test_arity]
  rfl

end Replay.Host.Arith.Uniform
