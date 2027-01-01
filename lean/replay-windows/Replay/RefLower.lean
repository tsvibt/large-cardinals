module
public import Replay.RefSound
public import Replay.RefStandard

@[expose] public section

/-! From a proof of local closure in the two-sorted source calculus
to a proof of arithmetic consistency in PA with feedback. -/
set_option autoImplicit false
namespace Replay.Refutation
open Logic Product.Family Host Host.Arith

/-- A fixed fragment provides a closed set of admissible lines. -/
def Supported (p : ArForm) : Prop :=
  ∃ d, ∀ {X S : Type} [LinearOrder X] (M : Model X S), M.Basic →
    (∀ q, TheoryAt d q → ∀ ns ss, M.eval q ns ss) → M.eval (invariant p) [] []

variable {p : ArForm}

theorem of_invariant (hp : Two.Provable Theory (invariant p)) : Supported p := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fun M _ hm => M.sound hd hm [] []⟩

theorem of_guard {f : Two} (hp : Two.Provable Theory (guard p f)) : Supported p := by
  obtain ⟨d,hd⟩ := guard_depth _ _ hp
  exact ⟨d,fun M _ hm => hd M hm [] []⟩

theorem Supported.excludes (h : Supported p) : Arith.Relay.excludes (refutes p) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨max d before.depth,?_⟩
  intro X S ord M basic hm
  have inv := hd M basic (fun q hq => hm q (hq.mono (le_max_left _ _)))
  have ind := hm _ ⟨.induction before,le_max_right d before.depth,rfl⟩
  exact (M.noCode_eval _ [] []).mp (no_refutation M basic ind p inv [] [])

/-- Even one sufficiently late win excludes all refutations whose
codes lie below the prescribed tower, without any existence premise. -/
theorem Supported.bound (h : Supported p) (r : ℕ) :
    ∃ m, PA.Derivable (PA.translate (eventuallyAbove m (Arith.Relay.exclude r (refutes p)))) := by
  obtain ⟨m,proof⟩ := Arith.Relay.fragment_exclusion _ h.excludes r
  exact ⟨m,(PA.translate_iff _).mpr proof⟩

theorem Supported.cofinal (h : Supported p) :
    PA.Derivable (.imp PA.feedbackOften (consistency p)) :=
  PA.transfer_imp (consistency_closed p).1 (Arith.Relay.fragment_often _ h.excludes)

theorem Supported.lower (h : Supported p) :
    PA.Derivable (.imp PA.feedback (consistency p)) := by
  refine PA.complete ⟨PA.feedback_closed.1,(consistency_closed p).1⟩ ?_
  intro Y ord count A k laws ind
  exact fun w => h.cofinal.sound laws ind (PA.feedback_often.sound laws ind w)

/-- The external coding is used to identify the standard conclusion.
The two-sorted proof supplies the closure needed for internal codes. -/
theorem consistency_transfer {A : Type} {ax : A → Prop} {step : A → A → A → Prop}
    {bot : A} (C : Coding ax step (rule p natOps)) (e : C.code bot = 1)
    (h : Supported p) :
    PA.Pure (consistency p) ∧ (consistency p).arity = 0 ∧
    (∀ ρ, Fm.raw standard standardBinary.key ρ (consistency p) ↔ ¬ Proof ax step bot) ∧
    PA.Derivable (.imp PA.feedback (consistency p)) ∧
    PA.Derivable (.imp PA.feedbackOften (consistency p)) :=
  ⟨(consistency_closed p).1,(consistency_closed p).2,coding_standard C e,h.lower,h.cofinal⟩

end Replay.Refutation
