module
public import Replay.RelayLower

@[expose] public section

/-! One successful feedback test in a nonstandard model of ordinary
PA. The expanded model is fixed before choosing the depth or proof.
Each depth may require its own cut. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Logic Product.Family Arith

/-- The horizon is at index 0 and the budget at index 1. -/
def feedbackTest : Fm Empty := translate (Arith.Relay.test (.var 1) (.var 0))

theorem feedbackTest_slots : Pure feedbackTest ∧ feedbackTest.arity ≤ 2 :=
  ⟨pure_translate _,(arity_translate _).trans Arith.Relay.test_arity.le⟩

theorem feedbackTest_standard (ρ : ℕ → ℕ) (h : ρ 1 ≤ ρ 0) :
    Fm.raw standard standardBinary.key ρ feedbackTest ↔
      Verifier.rwTest (ρ 1) (ρ 1) (ρ 0) = true := by
  rw [feedbackTest,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Relay.eval_test]
  exact Host.Relay.verifier h

variable {X : Type} [LinearOrder X] [Countable X] {A : Probe X} {a : X → X → X}
  {ρ : ℕ → X}

omit [LinearOrder X] [Countable X] in
private theorem numeral_ops {R : Probe X} (same : A.ops = R.ops) (d : ℕ) :
    Format.num A d = Format.num R d := by
  induction d with
  | zero => rw [Format.num,Format.num,same]
  | succ d ih => rw [Format.num,Format.num,same,ih]

/-- A single nonstandard win gives models of every standard fragment,
on cuts in the given PA model. There is no standardness condition on
the horizon or on any of the numerical codes. -/
theorem feedback_cuts (laws : Basic A.ops) (ind : Scheme A a)
    (big : ∀ i, Format.num A i < ρ 1) (ok : Fm.raw A a ρ feedbackTest) :
    ∃ R : Probe X, A.ops = R.ops ∧ R.Laws ∧ ∀ d : ℕ,
      ∃ (I : X → Prop) (C : R.Cut I), I (ρ 1) ∧ (∀ j, I j → j < ρ 0) ∧
        ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss := by
  obtain ⟨R,B,h,s,j⟩ := expand laws ind
  have ht : Host.Relay.Full.win B (ρ 1) (ρ 1) (ρ 0) :=
    (Arith.Relay.eval_test B ρ (.var 1) (.var 0)).mp ((j.eval ρ _).mp ok)
  have large : h.fuel.Large (ρ 1) := by
    intro i
    rw [← Host.Uniform.num_eq h,← numeral_ops j.same]
    exact big i
  refine ⟨R,j.same,h,fun d => ?_⟩
  exact Host.Relay.cuts h s large ht d

/-- For each proof the same witness beats every standard output
height. The arithmetic matrix is evaluated in the original model. -/
theorem feedback_reflection (laws : Basic A.ops) (ind : Scheme A a)
    (big : ∀ i, Format.num A i < ρ 1) (ok : Fm.raw A a ρ feedbackTest) :
    ∃ R : Probe X, A.ops = R.ops ∧ R.Laws ∧
      ∀ φ : ArForm, Two.Provable Theory φ.piTwo → ∀ r : ℕ, ∀ x, x ≤ tower R r (ρ 1) →
        ∃ y, (∀ s : ℕ, tower R s y < ρ 0) ∧ φ.sat A.ops [y,x] := by
  obtain ⟨R,e,h,cuts⟩ := feedback_cuts laws ind big ok
  refine ⟨R,e,h,?_⟩
  intro φ hp r x hx
  obtain ⟨d,hd⟩ := proof_depth hp
  obtain ⟨I,C,hk,hn,hm⟩ := cuts d
  obtain ⟨b,hb⟩ := C.model.transfer C.inclusion φ hd hm x ⟨_,C.tower_mem hk r⟩ hx
  exact ⟨b.val,fun s => hn _ (C.tower_mem b.property s),by rw [e]; exact hb⟩

end Replay.Host.PA
