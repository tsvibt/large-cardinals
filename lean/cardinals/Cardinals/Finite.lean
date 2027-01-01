module

public import Mathlib.Computability.Primrec.Basic

@[expose] public section

/-! Numerical witnesses for finite questions. This layer has no models or proof codes. -/
namespace Cardinals

/-- A coded check with an actual primitive recursiveness proof.
The coding of the intended finite objects is the responsibility of the application. -/
structure Problem where
  check : ℕ → ℕ → Prop
  primitive : PrimrecRel check

namespace Problem

def Total (P : Problem) : Prop := ∀ n, ∃ w, P.check n w

/-- To solve P, ask Q one question and convert *any* successful answer. -/
structure Reduction (P Q : Problem) where
  ask : ℕ → ℕ
  decode : ℕ → ℕ → ℕ
  ask_pr : Primrec ask
  decode_pr : Primrec₂ decode
  correct : ∀ n w, Q.check (ask n) w → P.check n (decode n w)

namespace Reduction
variable {P Q R : Problem}

def refl (P : Problem) : Reduction P P :=
  ⟨id, fun _ w => w, .id, .right, fun _ _ h => h⟩

def trans (f : Reduction P Q) (g : Reduction Q R) : Reduction P R where
  ask n := g.ask (f.ask n)
  decode n w := f.decode n (g.decode (f.ask n) w)
  ask_pr := g.ask_pr.comp f.ask_pr
  decode_pr := f.decode_pr.comp₂ .left (g.decode_pr.comp₂ (f.ask_pr.comp₂ .left) .right)
  correct n w h := f.correct n _ (g.correct _ w h)

theorem total (f : Reduction P Q) (h : Q.Total) : P.Total := by
  intro n
  obtain ⟨w, hw⟩ := h (f.ask n)
  exact ⟨_, f.correct n w hw⟩

end Reduction
end Problem
end Cardinals
