module
public import Replay.ArithmeticGame
public import Replay.ArithmeticMatrix
public import Replay.BinaryPA
public import Replay.EncodeGame
public import Replay.Verifier

@[expose] public section

/-! Proof-by-proof arithmetic transfer. The depth depends on a given
two-sorted derivation. The conclusion is existence of a finite tableau
in binary arithmetic, with a single fixed-depth registration premise.
It does not quantify over proof codes inside that arithmetic. -/
set_option autoImplicit false
namespace Replay.Host.Arith
open Logic Product.Family

/-- In the standard model, the arithmetic sentence tests precisely
the successful horizons of the executable registration verifier. -/
theorem certQ_standard (d : ℕ) (ρ : ℕ → ℕ) :
    Fm.eval standardBinary Empty.elim ρ (certQ d) ↔
      ∀ k : ℕ, 0 < k → ∃ n > k, Verifier.qTest d k n = true := by
  rw [eval_certQ,standard_cert_iff]
  simp only [Verifier.qTest_iff,Qd]

theorem replay_standard (ρ : ℕ → ℕ) :
    RW ↔ ∀ d, Fm.eval standardBinary Empty.elim ρ (certQ d) := by
  simp only [eval_certQ,standard_replay_iff]

/-- Soundness for all arithmetic hosts together with the converse
from only countable hosts. -/
theorem derivable_iff (p : Fm Empty) :
    Derivable p ↔ ∀ (X : Type) [LinearOrder X] [Countable X] {R : Probe X} (B : Binary R),
      R.Laws → Scheme B → Fm.eval B Empty.elim (fun _ => R.ops.base) p :=
  ⟨fun hp _ _ _ _ B => hp.sound B,complete p⟩

theorem fixed_proof {d : ℕ} (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) :
    Derivable (.imp (certQ d) (total φ)) := by
  apply complete
  intro X order count R B laws scheme
  rw [Fm.eval,eval_certQ,eval_total]
  exact fun hq => all_hosts_fixed laws scheme.induction hq φ hp

/-- Arithmetic derivability with no determinacy, replay, or consistency
assumption in the metatheory. -/
theorem lower (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, Derivable (.imp (certQ d) (total φ)) := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fixed_proof φ hd⟩

/-- A consistency check on the proof system. Even a derivation
obtained nonconstructively by completeness reflects back to standard truth. -/
theorem reflect {d : ℕ} {φ : ArForm} (hp : Derivable (.imp (certQ d) (total φ)))
    (hr : RWd d) : ∀ a : ℕ, ∃ b : ℕ, φ.sat natOps [b,a] := by
  have h := hp.sound standardBinary standardLaws (standardScheme standardBinary rfl rfl)
  rw [Fm.eval,eval_certQ,eval_total] at h
  exact h ((standard_cert_iff d).mpr ((fixed_equiv d).mp hr))

end Replay.Host.Arith
