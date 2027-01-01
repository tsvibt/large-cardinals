module
public import Replay.PAConservative
public import Replay.InternalBounds

@[expose] public section

/-! Lower bounds in ordinary first-order PA with order. The translated
game premises use only arithmetic. The arithmetic conclusion of the
original two-sorted proof is kept literally unchanged. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith Logic Product.Family

def registration (d : ℕ) : Fm Empty := translate (certQ d)
def unbounded (d : ℕ) : Fm Empty := translate (cofinal d)

theorem registration_standard (ρ : ℕ → ℕ) (d : ℕ) :
    Fm.raw standard standardBinary.key ρ (registration d) ↔ RWd d := by
  rw [registration,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    eval_certQ,standard_cert_iff,fixed_equiv]

theorem unbounded_standard (ρ : ℕ → ℕ) (d : ℕ) :
    Fm.raw standard standardBinary.key ρ (unbounded d) ↔ RWd d := by
  rw [unbounded,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    cofinal_standard]

theorem replay_standard (ρ : ℕ → ℕ) :
    RW ↔ ∀ d, Fm.raw standard standardBinary.key ρ (registration d) := by
  simp only [registration,raw_translate standardLaws (standardScheme standardBinary rfl rfl)]
  exact Arith.replay_standard ρ

variable {d : ℕ} (φ : ArForm)

theorem fixed_proof (hp : Two.Provable (TheoryAt d) φ.piTwo) :
    Derivable (.imp (registration d) (total φ)) :=
  transfer_imp (pure_total φ) (Arith.fixed_proof φ hp)

theorem cofinal_proof (hp : Two.Provable (TheoryAt d) φ.piTwo) :
    Derivable (.imp (unbounded d) (total φ)) :=
  transfer_imp (pure_total φ) (Arith.cofinal_proof φ hp)

theorem fixed_bound (hp : Two.Provable (TheoryAt d) φ.piTwo) (r : ℕ) :
    ∃ m, Derivable (translate (eventuallyAbove m (bounded d r φ))) := by
  obtain ⟨m,h⟩ := Arith.fixed_bound φ hp r
  exact ⟨m,(translate_iff _).mpr h⟩

/-- One external depth works for both transfer results and for every
fixed height of the eventual witness bound. -/
theorem lower_bounds (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, Derivable (.imp (registration d) (total φ)) ∧
      Derivable (.imp (unbounded d) (total φ)) ∧
      ∀ r, ∃ m, Derivable (translate (eventuallyAbove m (bounded d r φ))) := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fixed_proof φ hd,cofinal_proof φ hd,fixed_bound φ hd⟩

theorem lower (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, Derivable (.imp (registration d) (total φ)) := by
  obtain ⟨d,h,_⟩ := lower_bounds φ hp
  exact ⟨d,h⟩

theorem reflect {ψ : ArForm} (hp : Derivable (.imp (registration d) (total ψ)))
    (hr : RWd d) : ∀ a : ℕ, ∃ b : ℕ, ψ.sat natOps [b,a] := by
  obtain ⟨b,s⟩ := reduct standardLaws (standardScheme standardBinary rfl rfl)
  have h := hp.sound b s
  rw [Fm.raw,registration_standard,raw_total] at h
  exact h hr

end Replay.Host.PA
