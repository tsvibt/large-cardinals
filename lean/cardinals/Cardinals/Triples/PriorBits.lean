module

public import Cardinals.Triples.PriorList

/-!
# An arithmetic induction predicate for the signed output rows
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
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {R : Comparison L}

def rises (L : Slots t (point t B H)) (R : Comparison L) (D b k c n : V) :=
  ∀ S a d, Column t (rankAt b c) S →
    Accepts L (width D n) (coord t S 0) a → Accepts L (width D n) (coord t S 0) d →
    across R (width D n) (coord t S 0) a d →
    test (compile b) (addr b c n k) S a → test (compile b) (addr b c n k) S d

theorem rises_def (ar : ℒₒᵣ-relation₃ R.rel) (D b k : V) :
    ℒₒᵣ-relation (rises L R D b k) := by
  have := accepts_def L
  have := across_def ar
  unfold rises
  iterate 3 apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Column t)
    · apply DefinableFunction₂.comp (F := rankAt) <;> infer_instance
    infer_instance
  iterate 2
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Accepts L)
      · apply DefinableFunction₂.comp (F := width) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := across R)
    · apply DefinableFunction₂.comp (F := width) <;> infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · infer_instance
    infer_instance
  apply Definable.imp <;> apply DefinableRel₄.comp (P := test)
  all_goals first | infer_instance | (apply DefinableFunction₄.comp (F := addr) <;> infer_instance)

def Grows (L : Slots t (point t B H)) (R : Comparison L) (D b i j c n : V) :=
  rises L R D b i c n ∧ rises L R D b j c n

theorem Grows.swap (a : Grows L R D b i j c n) : Grows L R D b j i c n := ⟨a.2,a.1⟩

theorem iff_inc {A : RankTest (domain L (width D n)) (rankAt b c)}
    (eq : Gives (compile b) (addr b c n k) (frame b n) A) :
    rises L R D b k c n ↔ A.Increasing (listOrder R (width D n)) := by
  constructor
  · intro h S a d col ha hd rel yes
    exact (eq.2.2.2 col hd).mp (h S a d col ha hd rel ((eq.2.2.2 col ha).mpr yes))
  intro h S a d col ha hd rel yes
  exact (eq.2.2.2 col hd).mpr (h col ha hd rel ((eq.2.2.2 col ha).mp yes))

theorem iff_pair {Y : Signs (domain L (width D n)) (rankAt b c)}
    (eq : PairAt (compile b) b c n i j Y) :
    Grows L R D b i j c n ↔ Y.Increasing (listOrder R (width D n)) :=
  and_congr (iff_inc eq.1) (iff_inc eq.2)

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
