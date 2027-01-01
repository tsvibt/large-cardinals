module
public import Replay.DiagonalLower

@[expose] public section

/-! Comparison of the two registration sentences. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith Product.Family

theorem diagonal_standard (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ diagonal ↔ RW := by
  rw [diagonal,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Diagonal.eval_every,replay_equiv]
  constructor
  · intro h k hk
    obtain ⟨n,hn,ht⟩ := h k hk
    exact ⟨n,hn,(Host.Uniform.win_iff hn.le).mp ht⟩
  intro h k hk
  obtain ⟨n,hn,ht⟩ := h k hk
  exact ⟨n,hn,(Host.Uniform.win_iff hn.le).mpr ht⟩

theorem diagonalOften_standard (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ diagonalOften ↔ RW := by
  rw [diagonalOften,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Diagonal.eval_often,replay_equiv]
  constructor
  · intro h k _
    obtain ⟨K,hk,N,hn,ht⟩ := h k
    exact ⟨N,hk.trans hn,q_weaken hk.le hk.le ((Host.Uniform.win_iff hn.le).mp ht)⟩
  intro h a
  obtain ⟨n,hn,ht⟩ := h (a+1) (Nat.zero_lt_succ a)
  exact ⟨_,Nat.lt_succ_self a,n,hn,(Host.Uniform.win_iff hn.le).mpr ht⟩

theorem diagonal_often : Derivable (.imp diagonal diagonalOften) := by
  apply (translate_iff (.imp Arith.Diagonal.every Arith.Diagonal.often)).mpr
  apply Arith.complete
  intro Y ord count A C laws ind
  rw [Fm.eval,Arith.Diagonal.eval_every,Arith.Diagonal.eval_often]
  intro hw a
  have ha : a < A.ops.next a := Binary.current laws _
  exact ⟨_,ha,hw _ ((laws.basic.least _).trans_lt ha)⟩

theorem diagonal_bound_closed (r s m : ℕ) (φ : ArForm) :
    (translate (eventuallyAbove m (Arith.Diagonal.bound r s φ))).arity = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (arity_translate _).trans
  have := matrix_two φ
  simp only [eventuallyAbove,above,Arith.Diagonal.bound,Fm.arity,Arith.Diagonal.test_arity,
    arity_num,arity_tower,Tm.arity]
  omega

theorem diagonal_of_all : Derivable (.imp registrationAll diagonal) := by
  apply (translate_iff (.imp Arith.Uniform.every Arith.Diagonal.every)).mpr
  apply Arith.complete
  intro Y ord count A C laws ind
  rw [Fm.eval,Arith.Uniform.eval_every,Arith.Diagonal.eval_every]
  intro h K hk
  obtain ⟨N,hn,ht⟩ := h K hk
  exact ⟨N,hn,ht K le_rfl⟩

end Replay.Host.PA
