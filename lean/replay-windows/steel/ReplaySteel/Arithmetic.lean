module
public import ReplaySteel
public import Replay.RelayLower

@[expose] public section

/-! The PA encoding of feedback evaluated at ordinary natural numbers. -/
open SetModel Replay.Host Replay.Host.Arith
namespace ReplaySteel
universe u

theorem feedback_of_infinitely_many_Woodins (h : Set.Infinite {δ : ZFM.{u} | IsWoodin δ})
    (ρ : ℕ → ℕ) : Fm.raw standard standardBinary.key ρ PA.feedback :=
  (PA.feedback_standard ρ).mpr (RW_of_infinitely_many_Woodins h)

end ReplaySteel
