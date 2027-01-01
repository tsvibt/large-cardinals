module
public import Replay.RelaySentence
public import Replay.RelayCut
public import Replay.RelayStandard
public import Replay.UniformClosure
public import Replay.Upper

@[expose] public section

/-! The original feedback game as a single arithmetic premise.
The proof uses the direct feedback cut in the nonstandard host. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

namespace Arith.Relay

variable (φ : ArForm) (hp : Two.Provable Theory φ.piTwo)
include hp

/-- The point of the countermodel construction is that the only
budget to treat in this argument exceeds every standard numeral.
In particular it exceeds the depth chosen from the derivation. -/
theorem quantitative (r s : ℕ) :
    ∃ m, Derivable (eventuallyAbove m (bound r s φ)) := by
  apply threshold
  intro Y ord count A C laws ind K big
  rw [eval_bound]
  intro N ht a ha
  obtain ⟨b,hb,e⟩ := Host.Relay.all_bounds laws ind big ht φ hp r a ha
  exact ⟨b,hb s,e⟩

/-- A single sufficiently late success works even for an input
outside the standard part. -/
theorem often_lower : Derivable (.imp often (total φ)) := by
  obtain ⟨m,proof⟩ := quantitative φ hp 0 0
  apply complete
  intro Y ord count A C laws ind
  rw [Fm.eval,eval_often,eval_total]
  intro hw a
  obtain ⟨K,hk,N,_,ht⟩ := hw (max a (laws.fuel.numeral m))
  have h := proof.sound C laws ind
  rw [eventuallyAbove,Fm.eval] at h
  specialize h K
  rw [Fm.eval,eval_above C laws,eval_bound] at h
  obtain ⟨b,_,hb⟩ := h (lt_of_le_of_lt (le_max_right _ _) hk) N ht a
    ((le_max_left _ _).trans hk.le)
  exact ⟨b,hb⟩

theorem every_lower : Derivable (.imp every (total φ)) := by
  apply complete
  intro Y ord count A C laws ind
  have h := (often_lower φ hp).sound C laws ind
  rw [Fm.eval,eval_often] at h
  rw [Fm.eval,eval_every]
  intro hw
  apply h
  intro a
  have ha : a < A.ops.next a := Binary.current laws _
  exact ⟨_,ha,hw _ ((laws.basic.least _).trans_lt ha)⟩

end Arith.Relay

namespace PA
open Arith

/-- One challenge at depth exactly equal to the budget. -/
def feedback : Fm Empty := translate Arith.Relay.every

/-- Request success only at cofinally many budgets. -/
def feedbackOften : Fm Empty := translate Arith.Relay.often

theorem feedback_closed : Pure feedback ∧ feedback.arity = 0 :=
  ⟨pure_translate _,Nat.eq_zero_of_le_zero
    ((arity_translate _).trans Arith.Relay.every_closed.le)⟩

theorem feedbackOften_closed : Pure feedbackOften ∧ feedbackOften.arity = 0 :=
  ⟨pure_translate _,Nat.eq_zero_of_le_zero
    ((arity_translate _).trans Arith.Relay.often_closed.le)⟩

variable (φ : ArForm) (hp : Two.Provable Theory φ.piTwo)
include hp

theorem feedbackOften_lower : Derivable (.imp feedbackOften (total φ)) :=
  transfer_imp (pure_total φ) (Arith.Relay.often_lower φ hp)

theorem feedback_lower : Derivable (.imp feedback (total φ)) :=
  transfer_imp (pure_total φ) (Arith.Relay.every_lower φ hp)

/-- No existence premise. Every sufficiently late certified horizon
bounds the witnesses. Both heights are external and arbitrary. -/
theorem feedback_bound (r s : ℕ) :
    ∃ m, Derivable (translate (eventuallyAbove m (Arith.Relay.bound r s φ))) := by
  obtain ⟨m,proof⟩ := Arith.Relay.quantitative φ hp r s
  exact ⟨m,(translate_iff _).mpr proof⟩

end PA
end Replay.Host

namespace Replay.Host.PA
open Logic Product.Family Arith

theorem feedback_standard (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ feedback ↔ RW := by
  rw [feedback,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Relay.eval_every]
  constructor
  · intro h k hk
    obtain ⟨n,hn,ht⟩ := h k hk
    exact ⟨n,hn,(Host.Relay.win_iff hn.le).mp ht⟩
  intro h k hk
  obtain ⟨n,hn,ht⟩ := h k hk
  exact ⟨n,hn,(Host.Relay.win_iff hn.le).mpr ht⟩

theorem feedbackOften_standard (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ feedbackOften ↔ RW := by
  rw [feedbackOften,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Relay.eval_often]
  constructor
  · intro h k _
    obtain ⟨K,hk,N,hn,ht⟩ := h k
    exact ⟨N,hk.trans hn,rw_weaken hk.le hk.le ((Host.Relay.win_iff hn.le).mp ht)⟩
  intro h a
  obtain ⟨n,hn,ht⟩ := h (a+1) (Nat.zero_lt_succ a)
  exact ⟨_,Nat.lt_succ_self a,n,hn,(Host.Relay.win_iff hn.le).mpr ht⟩

theorem feedback_often : Derivable (.imp feedback feedbackOften) := by
  apply (translate_iff (.imp Arith.Relay.every Arith.Relay.often)).mpr
  apply Arith.complete
  intro Y ord count A C laws ind
  rw [Fm.eval,Arith.Relay.eval_every,Arith.Relay.eval_often]
  intro hw a
  have ha : a < A.ops.next a := Binary.current laws _
  exact ⟨_,ha,hw _ ((laws.basic.least _).trans_lt ha)⟩

theorem feedback_bound_closed (r s m : ℕ) (φ : ArForm) :
    (translate (eventuallyAbove m (Arith.Relay.bound r s φ))).arity = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (arity_translate _).trans
  have := matrix_two φ
  simp only [eventuallyAbove,above,Arith.Relay.bound,Arith.Relay.test,Fm.arity,Arith.Relay.test_arity,
    arity_num,arity_tower,Tm.arity]
  omega

theorem feedback_of_PD (pd : PD) (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ feedback :=
  (feedback_standard ρ).mpr (RW_of_PD pd)

/-- One fixed pure PA sentence, chosen before the source derivation. -/
theorem feedback_transfer :
    Pure feedback ∧ feedback.arity = 0 ∧
      (∀ ρ, Fm.raw standard standardBinary.key ρ feedback ↔ RW) ∧
      ∀ φ : ArForm, Two.Provable Theory φ.piTwo →
        (Fm.imp feedback (total φ)).arity = 0 ∧ Derivable (.imp feedback (total φ)) := by
  refine ⟨feedback_closed.1,feedback_closed.2,feedback_standard,
    fun φ hp => ⟨?_,feedback_lower φ hp⟩⟩
  rw [Fm.arity,feedback_closed.2,total_closed,max_self]

end Replay.Host.PA
