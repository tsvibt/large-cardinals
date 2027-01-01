module

public import Cardinals.Triples.NumDecode

/-!
# Projection of the actual arithmetic pairing and vector codes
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

variable (wide : Along P s L) (g : A.GraphTraces L)
include wide g

theorem project_pair (x y : OmegaQ) :
    ∀ᶠ G in L, A.project G ⟪x,y⟫ = ⟪A.project G x,A.project G y⟫ := by
  by_cases lt : x < y
  · refine (((A.project_cmp wide x y).and (A.project_mul wide g y y)).and
      (A.project_add wide g (y*y) x)).mono ?_
    rintro G ⟨⟨c,m⟩,a⟩
    rw [pair,ite_eq_left lt,pair,ite_eq_left (c.2.mpr lt),a,m]
  refine (((A.project_cmp wide x y).and (A.project_mul wide g x x)).and
    ((A.project_add wide g (x*x) x).and (A.project_add wide g (x*x+x) y))).mono ?_
  rintro G ⟨⟨c,m⟩,a,b⟩
  rw [pair,ite_eq_right lt,pair,ite_eq_right (mt c.2.mp lt),b,a,m]

theorem project_cons (x y : OmegaQ) :
    ∀ᶠ G in L, A.project G (x ∷ y) = A.project G x ∷ A.project G y := by
  refine ((A.project_succ wide ⟪x,y⟫).and (A.project_pair wide g x y)).mono ?_
  rintro G ⟨h,k⟩
  rw [adjoin_def,adjoin_def,h,k]

theorem project_vector {n : ℕ} (σ : Fin n → OmegaQ) :
    ∀ᶠ G in L, A.project G (matrixToVec σ) = matrixToVec (A.project G ∘ σ) := by
  induction n with
  | zero => exact A.project_zero wide
  | succ m ih =>
    refine ((A.project_cons wide g (Matrix.vecHead σ) (matrixToVec (Matrix.vecTail σ))).and
      (ih (Matrix.vecTail σ))).mono ?_
    rintro G ⟨t,e⟩
    rw [matrixToVec_succ,t,e]
    rfl

theorem packed (c t : V) {n : ℕ} (σ : Fin n → OmegaQ) :
    ∀ᶠ G in L, A.project G ⟪A.image t,⟪A.image c,matrixToVec σ⟫⟫ =
      ⟪t,⟪c,matrixToVec (A.project G ∘ σ)⟫⟫ := by
  refine (((A.project_pair wide g (A.image t) ⟪A.image c,matrixToVec σ⟫).and
    (A.project_pair wide g (A.image c) (matrixToVec σ))).and
    (((A.project_image wide c).and (A.project_image wide t)).and (A.project_vector wide g σ))).mono ?_
  rintro G ⟨⟨e,f⟩,⟨u,v⟩,w⟩
  rw [e,f,u,v,w]

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
