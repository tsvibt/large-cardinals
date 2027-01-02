module
public import Replay.Upper
public import ReplaySteel.Games
public import ReplaySteel.Universe
public import ReplaySteel.Internal
public import ReplaySteel.Boards
public import ReplaySteel.Sections
public import ReplaySteel.TupleSection
public import ReplaySteel.ColumnView
public import ReplaySteel.ViewTable
public import ReplaySteel.TableClosed
public import ReplaySteel.Ledger
public import ReplaySteel.SavedNumber
public import ReplaySteel.SaveHistory
public import ReplaySteel.FullBridge
public import ReplaySteel.OmegaSentence
public import ReplaySteel.WoodinTransfer
public import ReplaySteel.Derivation
public import ReplaySteel.TailClosure
public import ReplaySteel.Certificates
public import ReplaySteel.RecordHistory

@[expose] public section

/-! A limit of Woodins in a model containing all reals suffices at all depths. -/
namespace ReplaySteel
open FirstOrder FirstOrder.Language SetModel
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {l : V}

theorem inside (h : DerivedModel.IsLimWoodin l) : DerivedModel.PD V :=
  DerivedModel.pd_of_isLimWoodin h

theorem projective_determinacy (H : FullOmega V) (h : DerivedModel.IsLimWoodin l) :
    Replay.PD := pd H (inside h)

theorem upper (H : FullOmega V) (h : DerivedModel.IsLimWoodin l) :
    Replay.RW := Replay.RW_of_PD (projective_determinacy H h)

theorem registration (H : FullOmega V) (h : DerivedModel.IsLimWoodin l) :
    Replay.Q := Replay.Q_of_PD (projective_determinacy H h)

theorem upper_of_sequence (H : FullOmega V) {f : V} (h : WoodinSequence f) :
    Replay.RW := upper H h.limit

theorem PD_of_infinitely_many_Woodins (h : Set.Infinite {δ : ZFM.{u} | IsWoodin δ}) :
    Replay.PD := by
  obtain ⟨l,hl⟩ := exists_limit h
  exact projective_determinacy full_ZFM hl

/-- Replay Windows at every depth in the ordinary finite game. -/
theorem RW_of_infinitely_many_Woodins (h : Set.Infinite {δ : ZFM.{u} | IsWoodin δ}) :
    Replay.RW := Replay.RW_of_PD (PD_of_infinitely_many_Woodins h)

theorem Q_of_infinitely_many_Woodins (h : Set.Infinite {δ : ZFM.{u} | IsWoodin δ}) :
    Replay.Q := Replay.Q_of_PD (PD_of_infinitely_many_Woodins h)

theorem fixed_of_infinitely_many_Woodins (h : Set.Infinite {δ : ZFM.{u} | IsWoodin δ})
    (d : ℕ) : Replay.Qd d ∧ Replay.RWd d :=
  Replay.fixed_upper (Replay.det_of_PD (PD_of_infinitely_many_Woodins h) d)

end ReplaySteel
