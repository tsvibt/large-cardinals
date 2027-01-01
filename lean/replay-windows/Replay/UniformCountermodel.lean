module
public import Replay.UniformLower

@[expose] public section

/-! One successful arithmetic test in a nonstandard model of ordinary
PA. The expanded model is fixed before choosing the depth or proof.
Each depth may require its own cut. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Logic Product.Family Arith

/-- The horizon is at index 0 and the budget at index 1. -/
def registrationTest : Fm Empty := translate (Arith.Uniform.test (.var 1) (.var 0))

theorem registrationTest_slots : Pure registrationTest ∧ registrationTest.arity ≤ 2 :=
  ⟨pure_translate _,(arity_translate _).trans Arith.Uniform.test_arity.le⟩

theorem registrationTest_standard (ρ : ℕ → ℕ) (h : ρ 1 ≤ ρ 0) :
    Fm.raw standard standardBinary.key ρ registrationTest ↔
      Verifier.qTest (ρ 1) (ρ 1) (ρ 0) = true := by
  rw [registrationTest,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.Uniform.eval_test]
  exact Host.Uniform.test_verifier h

variable {X : Type} [LinearOrder X] [Countable X] {A : Probe X} {a : X → X → X}
  {ρ : ℕ → X}

omit [LinearOrder X] [Countable X] in
private theorem num_congr {R : Probe X} (same : A.ops = R.ops) (d : ℕ) :
    Format.num A d = Format.num R d := by
  induction d with
  | zero => rw [Format.num,Format.num,same]
  | succ d ih => rw [Format.num,Format.num,same,ih]

/-- A single nonstandard win gives models of every standard fragment,
on cuts in the given PA model. There is no standardness condition on
the horizon or on any of the numerical codes. -/
theorem test_cuts (laws : Basic A.ops) (ind : Scheme A a)
    (big : ∀ i, Format.num A i < ρ 1) (ok : Fm.raw A a ρ registrationTest) :
    ∃ R : Probe X, A.ops = R.ops ∧ R.Laws ∧ ∀ d : ℕ,
      ∃ (I : X → Prop) (C : R.Cut I), I (ρ 1) ∧ (∀ j, I j → j < ρ 0) ∧
        ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss := by
  obtain ⟨R,B,h,s,j⟩ := expand laws ind
  have ht : Host.Uniform.test B (ρ 1) (ρ 0) :=
    (Arith.Uniform.eval_test B ρ (.var 1) (.var 0)).mp ((j.eval ρ _).mp ok)
  have large : h.fuel.Large (ρ 1) := by
    intro i
    rw [← Host.Uniform.num_eq h,← num_congr j.same]
    exact big i
  refine ⟨R,j.same,h,fun d => ?_⟩
  obtain ⟨_,_,hv⟩ := Host.Uniform.at_depth h d (large d).le ht
  exact certificate_cut h s.induction large hv

/-- For each proof the same witness beats every standard output
height. The arithmetic matrix is evaluated in the original model. -/
theorem test_reflection (laws : Basic A.ops) (ind : Scheme A a)
    (big : ∀ i, Format.num A i < ρ 1) (ok : Fm.raw A a ρ registrationTest) :
    ∃ R : Probe X, A.ops = R.ops ∧ R.Laws ∧
      ∀ φ : ArForm, Two.Provable Theory φ.piTwo → ∀ r : ℕ, ∀ x, x ≤ tower R r (ρ 1) →
        ∃ y, (∀ s : ℕ, tower R s y < ρ 0) ∧ φ.sat A.ops [y,x] := by
  obtain ⟨R,e,h,cuts⟩ := test_cuts laws ind big ok
  refine ⟨R,e,h,?_⟩
  intro φ hp r x hx
  obtain ⟨d,hd⟩ := proof_depth hp
  obtain ⟨I,C,hk,hn,hm⟩ := cuts d
  obtain ⟨b,hb⟩ := C.model.transfer C.inclusion φ hd hm x ⟨_,C.tower_mem hk r⟩ hx
  exact ⟨b.val,fun s => hn _ (C.tower_mem b.property s),by rw [e]; exact hb⟩

end Replay.Host.PA
