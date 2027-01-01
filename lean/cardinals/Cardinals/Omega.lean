module

public import Cardinals.Arithmetic
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-! Interpret the first-order language of arithmetic on the internal ω.
Addition and multiplication recurse on the first argument. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.NaturalNumberRec

namespace Cardinals.Omega

def plusSpec : Blueprint 1 where
  zero := “z y. z = y”
  succ := “u z i y. !isSucc u z”

def timesSpec : Blueprint 1 where
  zero := “z y. !isEmpty z”
  succ := “u z i y. !plusSpec.resultDef u z y”

section Model
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def plusRec : Construction V plusSpec where
  zero v := v 0
  succ _ _ z := SetTheory.succ z
  zero_defined := ⟨by intro v; simp [plusSpec]⟩
  succ_defined := ⟨by intro v; simp [plusSpec]⟩

def plus (x y : V) : V := plusRec.result ![y] x

instance plus_defined : ℒₛₑₜ-function₂[V] plus via plusSpec.resultDef := by
  constructor
  intro v
  simpa [plus, Matrix.constant_eq_singleton] using (plusRec (V := V)).result_defined.iff v

instance plus_definable : ℒₛₑₜ-function₂[V] plus := plus_defined.to_definable

def timesRec : Construction V timesSpec where
  zero _ := ∅
  succ v _ z := plus z (v 0)
  zero_defined := ⟨by intro v; simp [timesSpec]⟩
  succ_defined := ⟨by intro v; simp [timesSpec]⟩

def times (x y : V) : V := timesRec.result ![y] x

instance times_defined : ℒₛₑₜ-function₂[V] times via timesSpec.resultDef := by
  constructor
  intro v
  simpa [times, Matrix.constant_eq_singleton] using (timesRec (V := V)).result_defined.iff v

instance times_definable : ℒₛₑₜ-function₂[V] times := times_defined.to_definable

@[simp] theorem plus_zero (y : V) : plus 0 y = y := plusRec.result_zero _
@[simp] theorem times_zero (y : V) : times 0 y = 0 := timesRec.result_zero _

theorem plus_succ {x y : V} (hx : x ∈ (ω : V)) :
    plus (succ x) y = succ (plus x y) := plusRec.result_succ _ hx

theorem times_succ {x y : V} (hx : x ∈ (ω : V)) :
    times (succ x) y = plus (times x y) y := timesRec.result_succ _ hx

theorem plus_mem {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) :
    plus x y ∈ (ω : V) := by
  revert x
  apply naturalNumber_induction
  · definability
  · simpa using hy
  · intro x hx ih
    rw [plus_succ hx]
    exact ω_succ_closed ih

theorem times_mem {x y : V} (hx : x ∈ (ω : V)) (hy : y ∈ (ω : V)) :
    times x y ∈ (ω : V) := by
  revert x
  apply naturalNumber_induction
  · definability
  · simp
  · intro x hx ih
    rw [times_succ hx]
    exact plus_mem ih hy

end Model

def domain : Semiformula.Operator ℒₛₑₜ 1 := ⟨“x. ∃ w, !isω w ∧ x ∈ w”⟩

def rel : ∀ {k}, (ℒₒᵣ).Rel k → Semiformula.Operator ℒₛₑₜ k
  | _, .eq => ⟨“x y. x = y”⟩
  | _, .lt => ⟨“x y. x ∈ y”⟩

def graph : ∀ {k}, (ℒₒᵣ).Func k → Semiformula.Operator ℒₛₑₜ (k+1)
  | _, .zero => ⟨isEmpty⟩
  | _, .one => ⟨“z. ∃ e, !isEmpty e ∧ !isSucc z e”⟩
  | _, .add => ⟨plusSpec.resultDef⟩
  | _, .mul => ⟨timesSpec.resultDef⟩

/-- The obligations are LK derivations over Zermelo set theory, obtained by completeness.
In particular, domain closure ranges over nonstandard models as well. -/
def translation : DirectTranslation 𝗭 ℒₒᵣ where
  domain := domain
  rel := rel
  func := graph
  domain_nonempty := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [domain, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    exact ⟨∅, empty_mem_ω⟩
  preserve_eq := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [rel, Semiformula.Operator.val]
  func_defined {k} f := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    cases f <;> simp [graph, domain, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq, Function.comp_def,
      Matrix.constant_eq_singleton]
    case zero => exact ⟨∅, ⟨empty_mem_ω, rfl⟩, fun _ h => h.2⟩
    case one => exact ⟨_, ⟨ω_succ_closed empty_mem_ω, rfl⟩, fun _ h => h.2⟩
    case add => exact fun _ hx hy => ⟨_, ⟨plus_mem hx hy, rfl⟩, fun _ h => h.2⟩
    case mul => exact fun _ hx hy => ⟨_, ⟨times_mem hx hy, rfl⟩, fun _ h => h.2⟩

end Cardinals.Omega
end
