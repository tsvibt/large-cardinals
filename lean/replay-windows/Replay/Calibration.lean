module
public import Replay.Domination
public import Replay.Upper

@[expose] public section

/-! Matching the upper and lower hypotheses. A fixed number of rounds
begun at arbitrary times suffices for each individual arithmetic proof.
All results concern the concrete calculus in Reflection. -/
set_option autoImplicit false
open Filter
namespace Replay
open Product.Family Logic Upper Universal

/-- One particular board, started at K, with L physical rounds. -/
def boardWin (d L K n : ℕ) : Prop :=
  ∃ p, Feedback (board d n) L K [cardAt d (zero n) p] [] []

/-- Arbitrarily large successful horizons for every choice of these
parameters. The infinite-game input does not depend on K or L. -/
theorem board_upper {d : ℕ} (det : Det d) (L K B : ℕ) :
    ∃ n > B, boardWin d L K n := by
  have hw := uniform det L K [] [] [] (by simp) (by simp) (by simp)
  obtain ⟨n,hn,h⟩ := ((large B).and hw).exists
  exact ⟨n,hn,feedback_of_win (board d n) h (zero n)⟩

/-- The depth only depends on the proof, the round count may additionally
depend on the tower height. The board family itself is fixed. -/
theorem board_calibration (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, ∀ r, ∃ L, (Det d → ∀ K B, ∃ n > B, boardWin d L K n) ∧
      ∀ K n, max d L ≤ K → boardWin d L K n →
        ∀ a ≤ expStack r K, ∃ b, expStack r b < n ∧ φ.sat natOps [b,a] := by
  obtain ⟨d,hd⟩ := proof_depth hp
  refine ⟨d,fun r => ?_⟩
  obtain ⟨m,_,hm⟩ := board_domination φ hd r
  exact ⟨8*m+2,fun det => board_upper det _,hm⟩

/-- At the same depth, determinacy gives RWd. Under RWd the bounded
fragment cannot prove totality of any sound certificate format for RWd. -/
theorem fixed_separation {d : ℕ} (hr : RWd d) (φ : ArForm)
    (hs : ∀ k b, 0 < k → φ.sat natOps [b,k] →
      ∃ n, k < n ∧ n ≤ b ∧ Verifier.rwTest d k n = true) :
    ¬ Two.Provable (TheoryAt d) φ.piTwo := by
  classical
  intro hp
  obtain ⟨M,hM⟩ := fixed_domination φ hp 0
  let k := M+1
  have hk : 0 < k := Nat.succ_pos _
  have h := hr k hk
  obtain ⟨b,hb,hφ⟩ := hM d k (Nat.find h) le_rfl (Nat.le_succ M)
    (Nat.find_spec h).2 k le_rfl
  obtain ⟨n,hn,hle,hw⟩ := hs k b hk hφ
  have le := Nat.find_min' h (m := n) ⟨hn,(Verifier.rwTest_iff _ _ _).mp hw⟩
  exact (not_le_of_gt hb) (le_trans le hle)

theorem calibration_of_PD (pd : PD) :
    RW ∧ Two.Consistent Theory ∧
    (∀ φ : ArForm, Two.Provable Theory φ.piTwo → ∀ a : ℕ, ∃ b : ℕ, φ.sat natOps [b,a]) ∧
    ∀ d (φ : ArForm), (∀ k b, 0 < k → φ.sat natOps [b,k] →
      ∃ n, k < n ∧ n ≤ b ∧ Verifier.rwTest d k n = true) →
      ¬ Two.Provable (TheoryAt d) φ.piTwo := by
  have hr := RW_of_PD pd
  exact ⟨hr,replay_consistent hr,replay_reflection hr,fun d =>
    fixed_separation (diagonal_RW.mp hr d)⟩

end Replay
