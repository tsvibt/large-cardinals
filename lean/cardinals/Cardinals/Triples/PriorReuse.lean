module

public import Cardinals.Triples.PriorAgain

/-!
# Filling a later assignment with an internal list of earlier records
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

namespace TrialOrder
variable (A : Trial V)

def Address (N D U i : V) :=
  ∃ c n q, i = ⟪c,n,q⟫ ∧ c+(n+1+1) ≤ N ∧ IsSemiformula ℒₛₑₜ (n+1+1) c ∧
    (par A D n).valid (point A.t U 0) q ∧ (qual A D n).holds U q

def carry (T W r i j : V) := passLabel A T W (zget r (zget i j))

theorem carry_def (T W r i : V) : ℒₒᵣ-function₁ (carry A T W r i) := by
  have := pass_def A T
  unfold carry
  apply DefinableFunction₂.comp (F := passLabel A T)
  · infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem fill (one : OnTrial A N D b U T W) (cat : Catalog A N D b U T r)
    (inputs : ∀ j < width D n, Address A N D U (zget i j)) :
    ∃ q, (par A D n).valid (point A.t W 0) q ∧ (qual A D n).holds W q ∧
      ∀ j < width D n, item q j = carry A T W r i j := by
  have useRecord (x : V) (good : Address A N D U x) :
      A.L.valid (point A.t W 0) (passLabel A T W (zget r x)) ∧
      A.E.holds W (passLabel A T W (zget r x)) := by
    obtain ⟨c,m,p,rfl,small,sf,hp,held⟩ := good
    obtain ⟨Z,tail⟩ := one.2.2.2.2.2.2.1
    have hit := cat c m small sf p hp held W Z one.2.2.2.2.2.1 tail
    exact ⟨hit.2.2.2.2.1,hit.2.2.2.2.2.1⟩
  have ar : ℒₒᵣ-relation[V] (fun j u => u = carry A T W r i j) := by
    have := carry_def A T W r i
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₁.comp (F := carry A T W r i); infer_instance
  obtain ⟨a,ha⟩ := array_choice (n := width D n) ar (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨q,last,each⟩ := from_array a (width D n) 0
  have eq (j : V) (lt : j < width D n) : item q j = carry A T W r i j := by
    rw [each j lt,add_zero,ha j lt]
  refine ⟨q,⟨last,?_⟩,?_,eq⟩
  · intro j lt
    rw [eq j lt]
    exact (useRecord _ (inputs j lt)).1
  intro j lt
  rw [eq j lt]
  exact (useRecord _ (inputs j lt)).2

theorem reuse (one : OnTrial A N D b U T W) (cat : Catalog A N D b U T r)
    (twoTrials : OnTrial A N D b W X Y) (nextCat : Catalog A N D b W X e)
    (small : c+(n+1+1) ≤ N) (sf : IsSemiformula ℒₛₑₜ (n+1+1) c)
    (inputs : ∀ j < width D n, Address A N D U (zget i j)) :
    ∃ q, (∀ j < width D n, item q j = carry A T W r i j) ∧
      RecordsBits A b c n X Y ((par A D n).extend (point A.t W 0) (point A.t X 0) q)
        (zget e ⟪c,n,q⟫) := by
  obtain ⟨q,hq,held,eq⟩ := fill A one cat inputs
  obtain ⟨Z,tail⟩ := twoTrials.2.2.2.2.2.2.1
  exact ⟨q,eq,nextCat c n small sf q hq held Y Z twoTrials.2.2.2.2.2.1 tail⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
