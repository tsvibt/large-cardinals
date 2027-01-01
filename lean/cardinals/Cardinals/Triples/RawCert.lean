module

public import Cardinals.Triples.RawFeed

/-!
# An arithmetic certificate implying the full ordered compiler laws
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

local instance room_def : ℒₒᵣ-predicate[V] Syntax.Room := by
  unfold Syntax.Room Schedule
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := limit); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·))
    · apply DefinableFunction₁.comp (F := charge)
      apply DefinableFunction₂.comp (F := zget)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := Syntax.height); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := (· ≤ ·))
  · apply DefinableFunction₁.comp (F := charge)
    apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

local instance cap_def : ℒₒᵣ-function₁[V] capacity := by
  unfold capacity
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)

/-- A first-order certificate. T supplies all tuple frames and d supplies
the single-label frame. The arithmetic code b must use these exact inputs. -/
def cert (N D o b : V) :=
  ∃ T d, labelFrame o d ∧
    (∀ n ≤ N, tupleFrame o (width D n) (frameAt T D n)) ∧
    Packed b N (ht o) (share (feed R o D T d))

include ar in
theorem cert_def : ℒₒᵣ-relation₄ (cert R) := by
  have := feed_def R ar
  unfold cert Packed share
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := labelFrame) <;> infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := tupleFrame)
    · infer_instance
    · apply DefinableFunction₂.comp (F := width) <;> infer_instance
    apply DefinableFunction₃.comp (F := frameAt) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := limit); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := Syntax.height); infer_instance
    apply DefinableFunction₁.comp (F := ht); infer_instance
  apply Definable.and
  · apply DefinablePred.comp (P := Syntax.Room); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := capacity); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply DefinableFunction₅.comp (F := feed R)
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))
variable (hi : 5+1 ≤ ht o)

theorem sound (size : Enough D N) (col : Column t (ht o) (start o))
    (ok : cert R N D o b) : Ordered (trial R ar t hb hi) N D b := by
  let M := trial R ar t hb hi
  obtain ⟨T,d,baseFrame,tuples,packed⟩ := ok
  have one : Frame M.L d := (label_iff t hb d).mp baseFrame
  have frameAll : ∀ n ≤ N, Frame (domain M.L (width D n)) (frameAt T D n) :=
    fun n hn => (tuple_iff t hb _ _).mp (tuples n hn)
  rw [feed_eq R ar t hb hi] at packed
  let provider := fields M.E (Tuples.answers (firstSigns M) M.other) D M.h T d
  have six : (5+1 : V) ≤ 1+1+1+1+1+1 := by norm_num
  have f := first_safe M
  have g := Cell.predecessor_safe M.t 5 M.B M.H M.hb (plain V) M.h col M.high M.two_lt
  have hw : world (compile b) = M.w := by
    rw [packed.trial_eq]
    have eq : share provider ⟪5,0⟫ = provider ⟪5,0⟫ := by norm_num [share,mux]
    exact eq.trans (field_world M.E _ _ _ _ _)
  have bank : SelectionBank M N D b :=
    ⟨size,packed.1,packed.2.1,hw,packed.2.2.1,literals size f g frameAll packed hw,fun c n fit sf =>
      verify_trial six size col M.hb f g frameAll one packed hw packed.2.1 fit sf⟩
  exact ⟨bank,fun _ _ fit sf => packed_growth six size col M.hb f g frameAll one
    packed hw packed.2.1 (first_increases M) (second M) (self M) (arith M) fit sf⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
