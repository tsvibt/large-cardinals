module

public import Cardinals.Triples.PowerArithmetic

/-!
# Separation on the quotient and the arithmetic presentation theorem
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


open FFL.FirstOrder.SetTheory

namespace Profile

variable {P : V → Prop} {M : V}

theorem World.cut_on_quotient {α : Type*} {E : α → α → Prop} (w : World E)
    (Q : w.Sets → Prop) {T : α → Prop} (cut : Cuts E T)
    (read : ∀ i (hi : Good E i), T i ↔ Q (w.obj i hi)) (u : w.Sets) :
    ∃ v : w.Sets, ∀ z, z ∈ v ↔ z ∈ u ∧ Q z := by
  obtain ⟨x,hx,rfl⟩ := w.onto u
  obtain ⟨y,hy⟩ := cut x
  have gy : Good E y := good_of_down (fun j hj => w.down hx ((hy j).mp hj).1)
  refine ⟨w.obj y gy,fun z => ?_⟩
  obtain ⟨i,hi,rfl⟩ := w.onto z
  rw [w.obj_mem,w.obj_mem]
  constructor
  · rintro ⟨j,hj,ij⟩
    obtain ⟨jx,tj⟩ := (hy j).mp hj
    refine ⟨⟨j,jx,ij⟩,?_⟩
    rw [show w.obj i hi = w.obj j (w.down hx jx) from w.obj_eq.mpr ij]
    exact (read j _).mp tj
  rintro ⟨⟨j,jx,ij⟩,q⟩
  rw [show w.obj i hi = w.obj j (w.down hx jx) from w.obj_eq.mpr ij] at q
  exact ⟨j,(hy j).mpr ⟨jx,(read j _).mpr q⟩,ij⟩

def TranslatedSeparation (P : V → Prop) (N : V) (w : World (interp P 1)) :=
  ∀ c ≤ N, IsSemiformula ℒₛₑₜ 1 c → ∀ I (Q : w.Sets → Prop),
    (∀ i (hi : Good (interp P 1) i), P ⟪c,1,prepend i I⟫ ↔ Q (w.obj i hi)) →
    ∀ u : w.Sets, ∃ v : w.Sets, ∀ z, z ∈ v ↔ z ∈ u ∧ Q z

theorem translate (w : World (interp P 1)) (sep : Separation N P) :
    TranslatedSeparation P N w := by
  intro c hc sf I Q read
  apply w.cut_on_quotient Q _ read
  intro x
  obtain ⟨y,_,h⟩ := sep c hc sf x I 0
  exact ⟨y,h⟩

/-- The source arithmetic has a definable domain and membership relation.
The separation conclusion applies once a matrix has a correct translation. -/
theorem arithmetic_bst_in_model (model : V↓[ℒₒᵣ] ⊧ F) (N s : V) :
    ∃ M, ∃ P : V → Prop, PowerFragment nextRel N s M P ∧
      (ℒₒᵣ-predicate (Canonical (interp P 1))) ∧ (ℒₒᵣ-relation (Member (interp P 1))) ∧
      ∃ w : World (interp P 1), w.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 ∧ TranslatedSeparation P N w ∧
        ∃ e : {x // Canonical (interp P 1) x} ≃ w.Sets,
          ∀ x y, e x ∈ e y ↔ Member (interp P 1) x.val y.val := by
  obtain ⟨M,P,frag,w,bst⟩ := bst_in_model model N s
  have d : ℒₒᵣ-relation (interp P 1) := by
    have := frag.truth.relations
    apply DefinableRel₃.comp (P := interp P) <;> infer_instance
  exact ⟨M,P,frag,canonical_def d,member_def d,w,bst,translate w frag.separation,
    w.presentation d,w.presentation_mem d⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
