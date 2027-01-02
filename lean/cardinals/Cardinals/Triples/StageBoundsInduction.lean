module

public import Cardinals.Triples.StageBoundsRead

/-! The PA induction ranges over arithmetic codes and names only.
There is no satisfaction predicate for arbitrary formulas of the set model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.StageUnion
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix
set_option maxHeartbeats 4000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {p q N : V} {j : ℕ}
open IsMapping
variable {E : V → V → Prop} {H : V → V → V → Prop} {Dom : V → Prop}
  {α : Type} [SetStructure α]

open StageSupport Construct Selection

def comparison : SetTheorySemisentence 3 :=
  “n x y. x = y ∧ !(towerDef strongThroughDef allSets) n x x”

structure Capacity (b N : V) : Prop where
  ordinal : (⌜ord⌝ : V)+(1 : ℕ) ≤ N
  compare : (⌜comparison⌝ : V)+(3 : ℕ) ≤ N
  test : ∀ i < b, testCode i+2 ≤ N
  success : ∀ i < b, successCode (testCode i)+1 ≤ N
  stage : ∀ i < b, code i ≤ N

theorem budget (b : V) : ∃ d : V, ∀ N ≥ d, Capacity b N := by
  have dt : ℒₒᵣ-function₁[V] testCode := FFL.FirstOrder.Defined.to_definable ⟨test_defined.df⟩
  have ds : ℒₒᵣ-function₁[V] successCode := FFL.FirstOrder.Defined.to_definable ⟨success_defined.df⟩
  have dc : ℒₒᵣ-function₁[V] code := FFL.FirstOrder.Defined.to_definable ⟨code_defined.df⟩
  let cost := fun i : V => (testCode i+2)+(successCode (testCode i)+1)+code i
  have df : ℒₒᵣ-function₁ cost := by unfold cost; definability
  obtain ⟨t,ht⟩ := finite_range df b
  refine ⟨((⌜ord⌝ : V)+(1 : ℕ))+((⌜comparison⌝ : V)+(3 : ℕ))+t,?_⟩
  intro N big
  have fit (i : V) (hi : i < b) : cost i ≤ N :=
    (lt_of_mem ((ht _).mpr ⟨i,hi,rfl⟩)).le.trans (le_add_self.trans big)
  exact ⟨le_self_add.trans (le_self_add.trans big),le_add_self.trans (le_self_add.trans big),
    fun i hi => le_self_add.trans (le_self_add.trans (fit i hi)),
    fun i hi => le_add_self.trans (le_self_add.trans (fit i hi)),
    fun i hi => le_add_self.trans (fit i hi)⟩

/-- The coded ordinal can depend on i. Both arguments of the test may
have different names for the same object. -/
def Invariant (Dom : V → Prop) (H : V → V → V → Prop) (i : V) :=
  ∃ u : V, Dom u ∧ H ⌜ord⌝ (1 : ℕ) (prepend u 0) ∧
    ∀ I, Dom (zget I 0) → Dom (zget I 1) →
      H ⌜comparison⌝ (3 : ℕ) (prepend u I) → H (testCode i) (2 : ℕ) I

theorem invariant_def (sat : Truth N E H Dom) (dd : ℒₒᵣ-predicate Dom) :
    ℒₒᵣ-predicate (Invariant Dom H) := by
  have dt : ℒₒᵣ-function₁[V] testCode := FFL.FirstOrder.Defined.to_definable ⟨test_defined.df⟩
  have := sat.defined
  unfold Invariant
  definability

variable [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭] {b : V}
  (W : Profile.Matrix.Presentation E Dom α) (sat : Truth N E H Dom) (cap : Capacity b N)

private theorem compare_iff (n : α) (e : Fin 2 → α) :
    (α ⊧/(n :> e) comparison) ↔ Diagonal n e := by
  rw [Matrix.fun_eq_vec_two e]
  simp [comparison,Diagonal,Full]

include W sat cap

theorem invariant_iff (i : V) (hi : i < b) : Invariant Dom H i ↔
    ∃ n : α, IsOrdinal n ∧ Valid W H N 2 (testCode i) (Diagonal n) := by
  have empty : NamesFor W 0 ![] := fun j => Fin.elim0 j
  have ord_read (u : V) (hu : Dom u) :
      H ⌜ord⌝ (1 : ℕ) (prepend u 0) ↔ IsOrdinal (W.obj u hu) := by
    rw [sat.read_standard ord (empty.push hu) cap.ordinal]
    simp [ord]
  constructor
  · rintro ⟨u,hu,o,h⟩
    refine ⟨_,(ord_read u hu).mp o,test_form i,?_⟩
    intro I e names _ r
    obtain ⟨x,_⟩ := names 0
    obtain ⟨y,_⟩ := names 1
    apply h I (by simpa using x) (by simpa using y)
    exact (sat.read_standard comparison (names.push hu) cap.compare).mpr
      ((compare_iff _ _).mpr r)
  rintro ⟨n,on',h⟩
  obtain ⟨u,hu,rfl⟩ := W.onto n
  refine ⟨u,hu,(ord_read _ hu).mpr on',?_⟩
  intro I x y t
  let e := ![W.obj _ x,W.obj _ y]
  have names : NamesFor W I e := by
    intro j
    have hj : j = 0 ∨ j = 1 := by decide +revert
    rcases hj with rfl | rfl
    · simpa only [Fin.val_zero,Nat.cast_zero] using
        (show ∃ hx, W.obj (zget I 0) hx = e 0 from ⟨x,rfl⟩)
    simpa only [Fin.val_one,Nat.cast_one] using
      (show ∃ hy, W.obj (zget I 1) hy = e 1 from ⟨y,rfl⟩)
  exact h.read names (by simpa using cap.test i hi)
    ((compare_iff _ _).mp ((sat.read_standard comparison (names.push hu) cap.compare).mp t))

theorem internal_stages (dd : ℒₒᵣ-predicate Dom) (rich : Rich α) :
    ∀ i < b, ∀ I, H (code i) 0 I := by
  have inv : ∀ i < b, Invariant Dom H i := by
    apply Descent.induction (P := fun i => i < b → Invariant Dom H i)
    · have := invariant_def sat dd
      definability
    · intro h
      exact (invariant_iff W sat cap 0 h).mpr ⟨∅,inferInstance,initial sat W _⟩
    intro i ih hi
    have lt := (lt_add_one i).trans hi
    obtain ⟨n,on',step⟩ := (invariant_iff W sat cap i lt).mp (ih lt)
    exact (invariant_iff W sat cap _ hi).mpr
      ⟨succ n,inferInstance,advance sat step (cap.test i lt)⟩
  intro i hi I
  obtain ⟨n,on',h⟩ := (invariant_iff W sat cap i hi).mp (inv i hi)
  exact read_code sat h (cap.test i hi) (cap.success i hi) (cap.stage i hi) on' rich I

end Cardinals.Triples.StageUnion
end
