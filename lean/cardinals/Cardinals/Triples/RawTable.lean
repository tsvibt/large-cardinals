module

public import Cardinals.Triples.RawReadAll

/-!
# An internal relation code for every pair of older names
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m s}
variable {args : Args V s n} {A : Trial V} {F₀ : Page V}

open Classical in
def answer (S i j : V) : Bool := if ⟪i,j⟫ ∈ S then true else false

/-- The code S can be inspected inside the PA model. Use a particular
realized bank just once, to perform separation. -/
theorem encode (s b c n T q I : V) :
    ∃ S, ∀ i < s, ∀ j < s, ∀ yes : Bool,
      (yes = true ↔ bit b 11 c n T q ⟪zget I i,zget I j⟫) → answer S i j = yes := by
  have := flag_def b 11 T
  have arith : ℒₒᵣ-predicate[V] (fun x =>
      flag b 11 T c n q ⟪zget I (π₁ x),zget I (π₂ x)⟫) := by
    apply DefinableRel₄.comp (P := flag b 11 T)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := zget)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  obtain ⟨S,mem⟩ := finite_part arith (⟪s,s⟫+1)
  refine ⟨S,?_⟩
  intro i hi j hj yes ok
  have valid := lt_succ_iff_le.mpr (pair_le_pair hi.le hj.le)
  have eq := mem ⟪i,j⟫
  rw [pi₁_pair,pi₂_pair,and_iff_right valid,flag,← ok] at eq
  unfold answer
  cases yes <;> simp [eq]

/-- One relation on addresses, valid for every subsequent realization
with the two reading paths, including all choices of those paths. -/
def Table (R : V → V → Prop) (N : V) (C : Condition V (m+1) (s+1)) (c n S : V) :=
  ∀ (A : Trial V) (d b : V) (F₀ : Page V) (W Z : V),
    Realizes R N C A d b F₀ →
    Chain A.t A.h (cost A.h+1) F₀.col W → Chain A.t A.h (cost A.h+1) W Z →
    ∀ i < s, ∀ j < s,
      ReadsAt A b c n F₀.col W (tupleOf F₀.entries m) (zget F₀.names s)
        ⟪zget F₀.names i,zget F₀.names j⟫ (answer S i j)

theorem table (ok : allowedCode N c n)
    (op : Open R N (restrict R ar N D (save (C.both (lock N m s v)) c args))) :
    ∃ S, Table R N (restrict R ar N D (save (C.both (lock N m s v)) c args)) c n S := by
  obtain ⟨M,d,b,F₀,W,Z,_,run,_,path,tail,_⟩ := op.paths 0 0
  obtain ⟨S,code⟩ := encode s b c n F₀.col (tupleOf F₀.entries m) F₀.names
  refine ⟨S,?_⟩
  intro A d' b' F₁ W' Z' run' path' tail' i hi j hj
  obtain ⟨yes,all⟩ := fixed_read R ar D v C ok args hi hj
  have first := all M d b F₀ W Z run path tail
  have same : answer S i j = yes := by
    apply code i hi j hj
    cases yes with
    | true => exact ⟨fun _ => first.1,fun _ => rfl⟩
    | false => exact ⟨fun h => by contradiction,fun h => (first.2.1 h).elim⟩
  rw [same]
  exact all A d' b' F₁ W' Z' run' path' tail'

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
