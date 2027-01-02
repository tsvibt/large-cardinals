module
public import ReplaySteel.OmegaPA
public import ReplaySteel.FullBridge

@[expose] public section
/-! Satisfaction of the PA feedback sentence in the model's own arithmetic. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host Replay.Host.Arith
namespace ReplaySteel.Internal.Numerals
variable {V : Type} [L.Structure V] [IsZFC V]

theorem internal_feedback {f : V} (hf : WoodinSequence f) (ρ : ℕ → NatObj V) :
    Fm.raw (probe V) (binary V).key ρ PA.feedback :=
  (feedback_iff_every ρ).2 (internal_every hf ρ)

end ReplaySteel.Internal.Numerals
