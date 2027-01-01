module

public import Cardinals.Triples.RawPolicy

/-!
# Uniform arithmetic recognition of the entire admitted label domain
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

def admission (o s x a : V) :=
  ((x ∈ (carrier (worldOf o))) ∧ (((π₁ a) ∈ (carrier (worldOf o))) ∧ ((Pool (worldOf o) s a) ∧ (∀ y, ((y ∈
    (carrier (worldOf o))) → ((level (worldOf o) x y) → ((LabelsPA.Safe (worldOf o) s y a) ∧ (policy o s y
    a))))))))

instance admission_def : ℒₒᵣ-relation₄[V] admission := by
  unfold admission
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := carrier)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Pool)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := level)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := LabelsPA.Safe)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := policy) <;> infer_instance

/-- The cut only depends on the rank, shared by all the policies. -/
def priorSet (o S p : V) :=
  (plain V).scheme.cut (worldOf o) S (rank (worldOf o) p)

instance priorSet_def : ℒₒᵣ-function₃[V] priorSet := by
  have := (plain V).scheme.cut_def
  unfold priorSet
  apply DefinableFunction₃.comp (F := (plain V).scheme.cut)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := rank)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  infer_instance

def closedPool (o S : V) :=
  (∀ p, ((p ∈ S) ↔ (admission o (priorSet o S p) (π₁ p) (π₂ p))))

instance closedPool_def : ℒₒᵣ-relation[V] closedPool := by
  unfold closedPool
  apply Definable.all
  apply Definable.biconditional
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply DefinableRel₄.comp (P := admission)
  · infer_instance
  · apply DefinableFunction₃.comp (F := priorSet) <;> infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def member (o x a : V) :=
  (∃ S, ((closedPool o S) ∧ (⟪x,a⟫ ∈ S)))

instance member_def : ℒₒᵣ-relation₃[V] member := by
  unfold member
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := closedPool) <;> infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  infer_instance

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))

abbrev domainFilter := Records.Plan.pool t 5 (start o) (ht o) hb (plain V) (ht o)

theorem policy_iff (s x a : V) :
    policy o s x a ↔ (domainFilter t hb).test (worldOf o) s x a := by
  let d := Cell.shaped t 5 (plain V)
  have pos := reject_iff t hb d 2
  have neg := reject_iff t hb d 3
  simp only [policy,numberTest,presentAt_iff t,screen,good,guard_iff t hb (plain V),
    liveCol_iff t,GroundCode.chain_iff t, GroundCode.column_iff t, observed_eq t,
    pos _ _ (.inl rfl),neg _ _ (.inr rfl),shaped,GroundCode.entry_eq t]
  rw [← show (worldOf o = worldOf o) = True from propext (iff_true_intro rfl)]
  rfl

theorem closedPool_iff (S : V) :
    closedPool o S ↔ (domainFilter t hb).scheme.Complete (worldOf o) S := by
  simp only [closedPool,admission,policy_iff t hb]
  rfl

theorem member_iff (x a : V) :
    member o x a ↔ (domainFilter t hb).valid (worldOf o) x a := by
  let d := (domainFilter t hb).scheme
  constructor
  · rintro ⟨S,hs,hit⟩
    have eq := d.unique ((closedPool_iff t hb S).mp hs) (d.correct _)
    rw [eq] at hit
    exact hit
  exact fun hit => ⟨_,(closedPool_iff t hb _).mpr (d.correct _),hit⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
