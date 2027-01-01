module

public import Cardinals.Triples.SepStandardAtoms

/-!
# Agreement with ordinary first-order semantics on all standard formulas within the bound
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

namespace Profile.Matrix

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
open FFL.FirstOrder.SetTheory
variable {Dom : V → Prop} {α : Type*} [SetStructure α]
variable {W : Presentation E Dom α} {j : ℕ} {e : Fin j → α}

theorem Truth.read_standard (sat : Truth N E S Dom) (φ : SetTheorySemisentence j)
    (h : NamesFor W I e) (bd : (⌜φ⌝ : V)+j ≤ N) :
    S ⌜φ⌝ j I ↔ (α ⊧/e φ) := by
  induction φ using FFL.FirstOrder.Semiformula.rec' generalizing I with
  | hrel r v =>
    cases r
    · exact h.positive sat .eq v bd
    · exact h.positive sat .mem v bd
  | hnrel r v =>
    cases r
    · exact h.negative sat .eq v bd
    · exact h.negative sat .mem v bd
  | hverum => exact iff_of_true (sat.top _ _ bd) (by simp)
  | hfalsum => exact iff_of_false (sat.bot _ _ bd) (by simp)
  | hand p q ih ig =>
    rw [Sentence.quote_and] at bd ⊢
    rw [sat.conj _ _ _ _ bd (Sentence.quote_isSemiformula p) (Sentence.quote_isSemiformula q)]
    exact and_congr (ih h (subBudget bd (by simp))) (ig h (subBudget bd (by simp)))
  | hor p q ih ig =>
    rw [Sentence.quote_or] at bd ⊢
    rw [sat.disj _ _ _ _ bd (Sentence.quote_isSemiformula p) (Sentence.quote_isSemiformula q)]
    exact or_congr (ih h (subBudget bd (by simp))) (ig h (subBudget bd (by simp)))
  | hall p ih =>
    have hp := Sentence.quote_isSemiformula (V := V) p
    rw [Nat.cast_add,Nat.cast_one] at hp
    rw [Sentence.quote_all] at bd ⊢
    rw [sat.all _ _ _ bd hp]
    constructor
    · intro a u
      obtain ⟨x,hx,rfl⟩ := W.onto u
      exact (ih (h.push hx) (by rw [Nat.cast_add,Nat.cast_one]; exact bindBudget bd (by simp))).mp (a x hx)
    intro a x hx
    exact (ih (h.push hx) (by rw [Nat.cast_add,Nat.cast_one]; exact bindBudget bd (by simp))).mpr (a _)
  | hexs p ih =>
    have hp := Sentence.quote_isSemiformula (V := V) p
    rw [Nat.cast_add,Nat.cast_one] at hp
    rw [Sentence.quote_ex] at bd ⊢
    rw [sat.exs _ _ _ bd hp]
    constructor
    · rintro ⟨x,hx,a⟩
      exact ⟨_,(ih (h.push hx) (by rw [Nat.cast_add,Nat.cast_one]; exact bindBudget bd (by simp))).mp a⟩
    rintro ⟨u,a⟩
    obtain ⟨x,hx,rfl⟩ := W.onto u
    exact ⟨x,hx,(ih (h.push hx) (by rw [Nat.cast_add,Nat.cast_one]; exact bindBudget bd (by simp))).mpr a⟩

theorem Truth.standard {W : Profile.World E} {e : Fin j → W.Sets}
    (sat : Truth N E S) (φ : SetTheorySemisentence j)
    (h : Rep W I e) (bd : (⌜φ⌝ : V)+j ≤ N) :
    S ⌜φ⌝ j I ↔ (W.Sets ⊧/e φ) := sat.read_standard φ h bd

theorem Truth.sentence (sat : Truth N E S) (W : Profile.World E)
    (φ : SetTheorySentence) (bd : (⌜φ⌝ : V) ≤ N) (I : V) :
    S ⌜φ⌝ 0 I ↔ W.Sets↓[ℒₛₑₜ] ⊧ φ := by
  have h : Rep W I ![] := fun i => Fin.elim0 i
  have a := sat.standard φ h (by simpa using bd)
  rw [Nat.cast_zero] at a
  exact a

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
