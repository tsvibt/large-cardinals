module

public import Cardinals.Triples.RawCert

/-!
# Uniform supply and the numerical tests for numeral names and future length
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

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)

/- A fixed choice of D suffices across all demands, by the supply theorem. -/
include ar in
theorem supplies (D N : V) :
    ∃ floor, ∀ o : V,
      ∀ t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)),
      (point t (start o) (ht o)).val = base (worldOf o) → 5+1 ≤ ht o → floor < ht o →
      ∃ b, cert R N D o b := by
  obtain ⟨floor,make⟩ := supply N
  refine ⟨floor,?_⟩
  intro o t hb hi tall
  let M := trial R ar t hb hi
  have ld := bounded_labels (Ground.pool M.t M.H M.B
    (Cell.policy M.t 5 M.B M.H M.hb (plain V) M.h)) M.t M.hb
  obtain ⟨d,one⟩ := ld.frame M.hb
  obtain ⟨T,fr⟩ := frames ld M.hb (width D N)
  have dg : ℒₒᵣ-function₁ (feed R o D T d) := by
    have := feed_def R ar
    apply DefinableFunction₅.comp (F := feed R) <;> infer_instance
  obtain ⟨b,packed⟩ := make (ht o) tall _ (share_def dg)
  refine ⟨b,T,d,(label_iff t hb d).mpr one,?_,packed⟩
  intro n hn
  apply (tuple_iff t hb _ _).mpr
  apply fr
  unfold width
  rw [add_comm (D+1),add_comm (D+1)]
  exact add_le_add_left hn _

def ready (N D o b : V) :=
  ((Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o))) ∧ (((5 + 1) ≤ (ht o)) ∧
    (((GroundCode.entry o (start o) (ht o)) = (base (worldOf o))) ∧ ((GroundCode.column o (ht o) (start
    o)) ∧ (cert R N D o b)))))

include ar in
theorem ready_def : ℒₒᵣ-relation₄[V] (ready R) := by
  have vd : ℒₒᵣ-relation₃[V] (Valid false) :=
    FFL.FirstOrder.Defined.to_definable ⟨(valid_defined false).df⟩
  have := cert_def R ar
  unfold ready
  apply Definable.and
  · apply DefinableRel₃.comp (P := Valid false)
    · apply DefinableFunction₁.comp (F := graph)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := unit)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply DefinableFunction₁.comp (F := carrier)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₁.comp (F := ht); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₃.comp (F := GroundCode.entry)
      · infer_instance
      · apply DefinableFunction₁.comp (F := start); infer_instance
      apply DefinableFunction₁.comp (F := ht); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := GroundCode.column)
    · infer_instance
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    apply DefinableFunction₁.comp (F := start); infer_instance
  apply DefinableRel₄.comp (P := cert R) <;> infer_instance

def numerals (s o T I : V) :=
  (∀ i, ((i ≤ s) → ((member o (GroundCode.entry o T 0) (zget I i)) ∧ ((guarded o T (zget I i)) ∧ (((π₁
    (zget I i)) = (base (worldOf o))) ∧ ((LabelsPA.fieldAt (zget I i) 5) = i))))))

instance numerals_def : ℒₒᵣ-relation₄[V] numerals := by
  unfold numerals
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := member)
    · infer_instance
    · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  infer_instance

def spaceAt (o T h k : V) :=
  ((liveCol o T) ∧ ((h ≤ (ht o)) ∧ (∃ Y, (GroundCode.chain o (ht o) (blocks (ht o) k) T Y))))

instance spaceAt_def : ℒₒᵣ-relation₄[V] spaceAt := by
  have := blocks_def (V := V)
  unfold spaceAt
  apply Definable.and
  · apply DefinableRel.comp (P := liveCol) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := ht); infer_instance
  apply Definable.exs
  apply DefinableRel₅.comp (P := GroundCode.chain)
  · infer_instance
  · apply DefinableFunction₁.comp (F := ht); infer_instance
  · apply DefinableFunction₂.comp (F := blocks)
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    infer_instance
  · infer_instance
  infer_instance


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
