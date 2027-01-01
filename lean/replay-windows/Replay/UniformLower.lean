module
public import Replay.UniformSentence
public import Replay.PALower
public import Replay.PAArity

@[expose] public section

/-! Ordinary PA lower bounds from a single arithmetic sentence. The
certificate test and both existence premises are independent of the
source proof and of the arithmetic matrix. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

namespace Arith.Uniform

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

theorem often_of_every (h : R.Laws) (hw : Host.Uniform.every B) :
    Host.Uniform.often B := by
  intro a
  have ha : a < R.ops.next a := (h.fuel.step _ _).mp le_rfl
  exact ⟨_,ha,hw _ ((h.basic.least _).trans_lt ha)⟩

theorem cofinal_of_often (h : R.Laws) (hw : Host.Uniform.often B)
    (ρ : ℕ → X) (d : ℕ) : Fm.eval B Empty.elim ρ (cofinal d) := by
  rw [eval_cofinal]
  intro a
  obtain ⟨K,hk,N,hn,ht⟩ := hw (max a (h.fuel.numeral d))
  obtain ⟨cap,V,hv⟩ := Host.Uniform.at_depth h d ((le_max_right _ _).trans hk.le) ht
  exact ⟨K,lt_of_le_of_lt (le_max_left _ _) hk,N,cap,V,hn,hv⟩

variable (φ : ArForm) (hp : Two.Provable Theory φ.piTwo)
include hp

/-- The point of the countermodel construction is that the only
budget to treat in this argument exceeds every standard numeral.
In particular it exceeds the depth chosen from the derivation. -/
theorem quantitative (r s : ℕ) :
    ∃ m, Derivable (eventuallyAbove m (bound r s φ)) := by
  obtain ⟨d,hd⟩ := proof_depth hp
  apply threshold
  intro Y ord count A C laws ind K big
  rw [eval_bound]
  intro N ht a ha
  obtain ⟨_,_,hv⟩ := Host.Uniform.at_depth laws d (big d).le ht
  obtain ⟨b,hb,hw⟩ := certificate_all_bounds laws ind.induction big hv φ hd r a ha
  exact ⟨b,hb s,hw⟩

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
  exact fun hw => h (often_of_every laws hw)

end Arith.Uniform

namespace PA
open Arith

/-- One common horizon for every challenge depth up to the budget. -/
def registrationAll : Fm Empty := translate Arith.Uniform.every

/-- Request success only at cofinally many budgets. -/
def registrationOften : Fm Empty := translate Arith.Uniform.often

theorem registrationAll_closed : Pure registrationAll ∧ registrationAll.arity = 0 :=
  ⟨pure_translate _,Nat.eq_zero_of_le_zero
    ((arity_translate _).trans Arith.Uniform.every_closed.le)⟩

theorem registrationOften_closed : Pure registrationOften ∧ registrationOften.arity = 0 :=
  ⟨pure_translate _,Nat.eq_zero_of_le_zero
    ((arity_translate _).trans Arith.Uniform.often_closed.le)⟩

theorem registrationAll_standard (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ registrationAll ↔ RW := by
  rw [registrationAll,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Uniform.eval_every,Host.Uniform.every_iff]

theorem registrationOften_standard (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ registrationOften ↔ RW := by
  rw [registrationOften,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Uniform.eval_often,Host.Uniform.often_iff]

theorem often_of_all : Derivable (.imp registrationAll registrationOften) := by
  apply (translate_iff (.imp Arith.Uniform.every Arith.Uniform.often)).mpr
  apply Arith.complete
  intro Y ord count A C laws ind
  rw [Fm.eval,Arith.Uniform.eval_every,Arith.Uniform.eval_often]
  exact Arith.Uniform.often_of_every laws

theorem unbounded_of_often (d : ℕ) :
    Derivable (.imp registrationOften (unbounded d)) := by
  apply (translate_iff (.imp Arith.Uniform.often (cofinal d))).mpr
  apply Arith.complete
  intro Y ord count A C laws ind
  rw [Fm.eval,Arith.Uniform.eval_often]
  exact fun hw => Arith.Uniform.cofinal_of_often laws hw _ d

variable (φ : ArForm) (hp : Two.Provable Theory φ.piTwo)
include hp

theorem often_lower : Derivable (.imp registrationOften (total φ)) :=
  transfer_imp (pure_total φ) (Arith.Uniform.often_lower φ hp)

theorem uniform_lower : Derivable (.imp registrationAll (total φ)) :=
  transfer_imp (pure_total φ) (Arith.Uniform.every_lower φ hp)

/-- No existence premise. Every sufficiently late certified horizon
bounds the witnesses. Both heights are external and arbitrary. -/
theorem uniform_bound (r s : ℕ) :
    ∃ m, Derivable (translate (eventuallyAbove m (Arith.Uniform.bound r s φ))) := by
  obtain ⟨m,proof⟩ := Arith.Uniform.quantitative φ hp r s
  exact ⟨m,(translate_iff _).mpr proof⟩

end PA
end Replay.Host
