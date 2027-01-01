module

public import Cardinals.Triples.PriorStep

/-!
# Internal induction for monotonicity of both program bits
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}
    {t : Valid false (graph (world (compile b))) (unit (world (compile b))) (carrier (world (compile b)))}
    {L : Slots t (point t B H)} {R : Comparison L}
    {E : RankTest L r} {le : r ≤ Syntax.height b} {F G : Signs (L.prod L) (1+1)}

theorem Kit.induction (A : Kit b D E le F G R) (ar : ℒₒᵣ-relation₃ R.rel)
    (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c) : Grows L R D b 11 12 c n := by
  have dg : ℒₒᵣ-relation (Grows L R D b 11 12) :=
    Definable.and (rises_def ar D b 11) (rises_def ar D b 12)
  have pred : ℒₒᵣ-predicate[V] (fun u =>
      ∀ m, Fit b u m → IsSemiformula ℒₛₑₜ m u → Grows L R D b 11 12 u m) := by
    have := sf_def (M := V) ℒₛₑₜ
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Fit) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := IsSemiformula ℒₛₑₜ) <;> infer_instance
    apply DefinableRel.comp (P := Grows L R D b 11 12) <;> infer_instance
  exact Selection.strong pred (fun _ ih _ ok isf => A.step ok isf ih) c n fit sf

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
