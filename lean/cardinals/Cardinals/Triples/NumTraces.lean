module

public import Cardinals.Triples.NumProjection

/-!
# Arithmetic via unary predicates represented by sets of the quotient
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
open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

namespace ArithmeticModel
local notation "OmegaQ" => translation.Model A.system.world.Sets
open Filter
open scoped Filter
variable {L : Filter (Page V)}

/-- Only the trace on omega matters. -/
def Coded (Q : OmegaQ → Prop) : Prop :=
  ∃ X : A.system.world.Sets, ∀ x : OmegaQ, x.val ∈ X ↔ Q x

theorem coded_induction {Q : OmegaQ → Prop} (code : A.Coded Q)
    (base : Q 0) (step : ∀ x, Q x → Q (x+1)) (x : OmegaQ) : Q x := by
  obtain ⟨X,h⟩ := code
  apply (h x).mp
  refine naturalNumber_induction (fun y => y ∈ X) (by definability) ?_ ?_ _
    ((dom_iff _).mp x.dom)
  · rw [← Omega.Internal.val_zero]
    exact (h 0).mpr base
  intro y hy ih
  let t : OmegaQ := ⟨y,(dom_iff _).mpr hy⟩
  have k := (h (t+1)).mpr (step t ((h t).mp ih))
  rw [Omega.Internal.val_add,Omega.Internal.val_one,plus_one hy] at k
  exact k

structure GraphTraces (L : Filter (Page V)) : Prop where
  add : ∀ y : OmegaQ, A.Coded fun x =>
    ∀ᶠ G in L, A.project G (x+y) = A.project G x + A.project G y
  mul : ∀ y : OmegaQ, A.Coded fun x =>
    ∀ᶠ G in L, A.project G (x*y) = A.project G x * A.project G y

variable (wide : Along P s L)
include wide

theorem project_zero : ∀ᶠ G in L, A.project G 0 = 0 := by
  simpa only [A.image_zero] using A.project_image wide 0

theorem project_one : ∀ᶠ G in L, A.project G 1 = 1 := by
  simpa only [A.image_one] using A.project_image wide 1

theorem project_add_of_code (x y : OmegaQ) (code : A.Coded fun z =>
    ∀ᶠ G in L, A.project G (z+y) = A.project G z + A.project G y) :
    ∀ᶠ G in L, A.project G (x+y) = A.project G x + A.project G y := by
  refine A.coded_induction code ?_ ?_ x
  · exact (A.project_zero wide).mono fun G h => by rw [zero_add,h,zero_add]
  intro z ih
  refine ((ih.and (A.project_succ wide z)).and (A.project_succ wide (z+y))).mono ?_
  rintro G ⟨⟨h,t⟩,k⟩
  rw [add_right_comm z 1 y,k,h,t,add_right_comm]

variable (g : A.GraphTraces L)
include g

theorem project_add (x y : OmegaQ) :
    ∀ᶠ G in L, A.project G (x+y) = A.project G x + A.project G y :=
  A.project_add_of_code wide x y (g.add y)

theorem project_mul (x y : OmegaQ) :
    ∀ᶠ G in L, A.project G (x*y) = A.project G x * A.project G y := by
  refine A.coded_induction (g.mul y) ?_ ?_ x
  · exact (A.project_zero wide).mono fun G h => by rw [zero_mul,h,zero_mul]
  intro z ih
  refine ((ih.and (A.project_succ wide z)).and (A.project_add wide g (z*y) y)).mono ?_
  rintro G ⟨⟨h,t⟩,k⟩
  rw [add_mul,one_mul,k,h,t,add_mul,one_mul]

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
