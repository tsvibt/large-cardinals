module

public import Cardinals.Triples.NumPadding

/-!
# The named initial segment and the standard tests for zero and successor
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)

namespace ArithmeticModel

include A

theorem consecutive (h : i+1 ≤ s) : Hop P (i+1) i :=
  ⟨(A.numbers _ h _ ((lt_add_one _).le.trans h)).1.mpr (.inl rfl),
    (A.numbers _ ((lt_add_one _).le.trans h) _ h).2.mpr (lt_add_one _)⟩

theorem listed (h : i ≤ s) : interp P 1 i a := by
  have := A.model.arithmetic
  refine Descent.induction (P := fun j => j ≤ s → interp P 1 j a)
    (by definability) (fun _ => A.system.base) ?_ i h
  intro j prev hj
  exact A.system.advance (prev ((lt_add_one _).le.trans hj)) (A.consecutive hj)

theorem usable (h : i ≤ s) : Good (interp P 1) i :=
  A.system.world.down A.system.good (A.listed h)

def value (i : V) (h : i ≤ s) := A.system.world.obj i (A.usable h)

theorem in_row (h : i ≤ s) : A.value i h ∈ A.system.naturals :=
  (A.system.represented _).mpr ⟨i,A.listed h,rfl⟩

theorem one (hx : Good (interp P 1) x) (I : V) :
    Matrix.Rep A.system.world (prepend x I) ![A.system.world.obj x hx] :=
  Matrix.Rep.push (e := ![]) (fun j => Fin.elim0 j) hx

theorem zero_test (hx : Good (interp P 1) x) (bd : numCode (0 : V)+1 ≤ N) (I : V) :
    S (numCode 0) 1 (prepend x I) ↔ Related (interp P 1) x 0 := by
  have eq : numCode (0 : V) = ⌜isEmpty⌝ := numberRec.result_zero _
  rw [eq] at bd ⊢
  have r := A.model.truth.standard isEmpty (A.one hx I) (by simpa using bd)
  rw [Nat.cast_one] at r
  refine r.trans ?_
  change SetTheory.IsEmpty (A.system.world.obj x hx) ↔ _
  rw [← A.system.world.obj_eq (hx := hx) (hy := A.model.base)]
  constructor
  · exact fun he => (A.system.world.extensionality _ _).mpr fun z =>
      iff_of_false (he z) (A.system.is_zero z)
  intro e
  rw [e]
  exact A.system.is_zero

theorem step_test (hx : Good (interp P 1) x) (hy : Good (interp P 1) y)
    (bd : (⌜increment⌝ : V)+(1+1) ≤ N) (I : V) :
    S ⌜increment⌝ (1+1) (prepend y (prepend x I)) ↔
      ∀ z : A.system.world.Sets, z ∈ A.system.world.obj x hx ↔
        z = A.system.world.obj y hy ∨ z ∈ A.system.world.obj y hy := by
  have e : ((2 : ℕ) : V) = 1+1 := by norm_num
  have r := A.model.truth.standard increment ((A.one hx I).push hy) (by rw [e]; exact bd)
  rw [e] at r
  exact r.trans (by simp [increment,isSucc]; rfl)

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
