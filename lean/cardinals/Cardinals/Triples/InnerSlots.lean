module

public import Cardinals.Triples.SepMove

/-!
# Inserting a region marker after all bound variables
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

variable {J L : V} {P : V → Prop}

/-- In the raw language the marker is the last bound variable. The
free variables retain their indices, even at a nonstandard depth. -/
def Marked (a n I J : V) := Matches n (n+1) I J ∧ zget J n = a

theorem Marked.start (a I : V) : Marked a 0 I (prepend a I) := by
  simp [Marked,Matches,hd_addr,tl_addr]

theorem Marked.push (h : Marked a n I J) (x : V) :
    Marked a (n+1) (prepend x I) (prepend x J) :=
  ⟨h.1.cons x, (tl_addr x J n).trans h.2⟩

theorem Marked.same (h : Marked a n I J) (g : Marked a n I L) :
    Matches (n+1) (n+1) J L := by
  refine ⟨?_,fun i => (h.1.2 i).symm.trans (g.1.2 i)⟩
  intro i hi
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with sm | rfl
  · exact (h.1.1 i sm).symm.trans (g.1.1 i sm)
  exact h.2.trans g.2.symm

theorem marked_exists (a n I : V) : ∃ J, Marked a n I J := by
  refine Descent.induction (P := fun m => ∀ X, ∃ Y, Marked a m X Y) ?_
    (fun X => ⟨_,Marked.start a X⟩) ?_ n I
  · unfold Marked Matches
    definability
  intro m ih X
  obtain ⟨U,tail⟩ := remove_head X
  obtain ⟨Y,h⟩ := ih U
  refine ⟨prepend (zget X 0) Y,⟨?_,?_⟩,(tl_addr _ _ _).trans h.2⟩
  · intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · rw [hd_addr]
    rw [tl_addr,← tail,h.1.1 j (by simpa using hi)]
  intro i
  rw [← add_assoc,← add_assoc,tl_addr,← tail,h.1.2]

def innerSat (T : V) (P : V → Prop) (a c n I : V) :=
  ∃ J, Marked a n I J ∧ P ⟪lookup T c (n+1),n+1,J⟫

theorem inner_def (T a : V) (dp : ℒₒᵣ-predicate P) : ℒₒᵣ-relation₃ (innerSat T P a) := by
  unfold innerSat Marked Matches
  definability

theorem inner_at (sat : Compositional B P) (h : Marked a n I J)
    (sf : IsSemiformula ℒₛₑₜ (n+1) (lookup T c (n+1))) (bd : lookup T c (n+1)+(n+1) ≤ B) :
    innerSat T P a c n I ↔ P ⟪lookup T c (n+1),n+1,J⟫ := by
  refine ⟨?_,fun yes => ⟨J,h,yes⟩⟩
  rintro ⟨L,g,yes⟩
  exact (sat.padding sf le_rfl bd (g.same h)).mp yes

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
