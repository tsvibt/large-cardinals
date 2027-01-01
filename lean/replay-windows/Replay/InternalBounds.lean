module
public import Replay.ArithmeticBound
public import Replay.Internalization
public import Replay.Threshold

@[expose] public section

/-! A single sufficiently late certified win already forces bounded
witnesses, provably in binary arithmetic. The proof uses only the
nonstandard case of the game construction. -/
set_option autoImplicit false
namespace Replay.Host.Arith
open Logic Product.Family
variable {X : Type} [LinearOrder X] {R : Probe X} {d : ℕ}

/-- The threshold is independent of all arithmetic inputs, horizons,
and certificate codes. No unbounded existence hypothesis is needed. -/
theorem fixed_bound (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) (r : ℕ) :
    ∃ m, Derivable (eventuallyAbove m (bounded d r φ)) := by
  apply threshold
  intro X order count R B h scheme K big
  exact holds_bounded h scheme.induction big φ hp r

theorem proof_bound (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, ∀ r, ∃ m, Derivable (eventuallyAbove m (bounded d r φ)) := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fixed_bound φ hd⟩

/-- Arbitrarily large successful budgets. -/
def cofinal (d : ℕ) : Fm Empty :=
  .all (.ex (.conj (.lt (.var 1) (.var 0))
    (.ex (.ex (.ex (.conj (.lt (.var 3) (.var 2))
      (valid d (.var 2) (.var 1) (.var 3) (.var 0))))))))

theorem eval_cofinal (B : Binary R) (ρ : ℕ → X) (d : ℕ) :
    Fm.eval B Empty.elim ρ (cofinal d) ↔
      ∀ a : X, ∃ K > a, ∃ N cap V, K < N ∧ (Format.mk (B := B) N cap d).valid K V := by
  simp only [cofinal,Fm.eval,eval_valid,Tm.eval,push]

theorem cofinal_standard (ρ : ℕ → ℕ) (d : ℕ) :
    Fm.eval standardBinary Empty.elim ρ (cofinal d) ↔ RWd d := by
  rw [eval_cofinal,fixed_equiv]
  constructor
  · intro h k _
    obtain ⟨K,hk,N,_,_,hn,hv⟩ := h k
    exact ⟨N,hk.trans hn,q_weaken le_rfl hk.le (standard_q hv)⟩
  · intro h a
    exact ⟨a+1,Nat.lt_succ_self a,(standard_cert_iff d).mpr h _ (Nat.zero_lt_succ a)⟩

/-- Only cofinally many successful budgets are needed. Instantiate the
zero-height bound at a budget exceeding both the threshold and the
input. This also works when the input dominates every numeral. -/
theorem cofinal_proof (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) :
    Derivable (.imp (cofinal d) (total φ)) := by
  obtain ⟨m,deriv⟩ := fixed_bound φ hp 0
  apply complete
  intro X order count R B h scheme
  rw [Fm.eval,eval_cofinal,eval_total]
  intro wins a
  obtain ⟨K,hk,N,cap,V,_,hv⟩ := wins (max a (h.fuel.numeral m))
  have ht := deriv.sound B h scheme
  rw [eventuallyAbove,Fm.eval] at ht
  specialize ht K
  rw [Fm.eval,eval_above B h,eval_bounded] at ht
  obtain ⟨b,_,hb⟩ := ht (lt_of_le_of_lt (le_max_right _ _) hk) N cap V hv a
    ((le_max_left _ _).trans hk.le)
  exact ⟨b,hb⟩

theorem cofinal_lower (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, Derivable (.imp (cofinal d) (total φ)) := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,cofinal_proof φ hd⟩

end Replay.Host.Arith
