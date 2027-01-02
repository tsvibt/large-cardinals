module
public import ReplaySteel.OmegaLaws
public import ReplaySteel.OmegaScheme
public import ReplaySteel.RawTranslation
public import Replay.RelayLower

@[expose] public section
open FirstOrder FirstOrder.Language SetModel Replay.Host Replay.Host.Arith
namespace ReplaySteel.Internal.Numerals
variable {V : Type} [L.Structure V] [IsZFC V]

theorem omega_translate (ρ : ℕ → NatObj V) (p : Fm Empty) :
    Fm.raw (probe V) (binary V).key ρ (PA.translate p) ↔
      Fm.eval (binary V) Empty.elim ρ p :=
  FiniteParameters.raw_translate (probe_laws V) (binary_scheme V) ρ p

theorem feedback_iff_every (ρ : ℕ → NatObj V) :
    Fm.raw (probe V) (binary V).key ρ PA.feedback ↔
      Fm.eval (binary V) Empty.elim ρ Arith.Relay.every :=
  omega_translate ρ Arith.Relay.every

end ReplaySteel.Internal.Numerals
