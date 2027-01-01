module

public import Cardinals.Triples.NumTerms
public import Cardinals.Triples.BoundedTransfer

/-!
# Bounded searches by induction on the quotient bound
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

open FFL.FirstOrder.Semiterm Selection.Bounded
variable {n : ℕ}

theorem bounded_induction {Q : OmegaQ → Prop} (code : A.Coded Q) (b : OmegaQ)
    (base : Q 0) (step : ∀ x, x < b → Q x → Q (x+1)) : Q b := by
  obtain ⟨X,h⟩ := code
  let R := fun y : A.system.world.Sets => y ∈ (b+1).val → y ∈ X
  have defR : ℒₛₑₜ-predicate R := by unfold R; definability
  have iffR (x : OmegaQ) : R x.val ↔ (x ≤ b → Q x) := by
    unfold R
    rw [← Omega.Internal.lt_iff,lt_succ_iff_le,h]
  suffices R b.val from (iffR b).mp this le_rfl
  refine naturalNumber_induction R defR ?_ ?_ _ ((dom_iff _).mp b.dom)
  · rw [← Omega.Internal.val_zero]
    exact (iffR 0).mpr fun _ => base
  intro y hy ih
  let t : OmegaQ := ⟨y,(dom_iff _).mpr hy⟩
  have k : R (t+1).val := by
    apply (iffR (t+1)).mpr
    intro le
    have lt : t < b := (lt_add_one t).trans_le le
    exact step t lt ((iffR t).mp ih lt.le)
  rw [Omega.Internal.val_add,Omega.Internal.val_one,plus_one hy] at k
  exact k

def Agrees (L : Filter (Page V)) (φ : ArithmeticSemisentence n) :=
  ∀ σ : Fin n → OmegaQ, ∀ᶠ G in L,
    (V ⊧/(A.project G ∘ σ) φ ↔ OmegaQ ⊧/σ φ)

/-- The only search sets needed are initial segments. The test refers
solely to the values read in the source on a common page. -/
def SearchTrace (L : Filter (Page V)) (pos : Bool) (φ : ArithmeticSemisentence (n+1)) :=
  ∀ σ : Fin n → OmegaQ, A.Coded fun b =>
    ∀ᶠ G in L, ¬∃ i < A.project G b, signed pos (V ⊧/(i :> A.project G ∘ σ) φ)

variable (wide : Along P s L)
include wide

theorem project_search (σ : Fin n → OmegaQ) (b : OmegaQ) (pos : Bool)
    {φ : ArithmeticSemisentence (n+1)} (ih : A.Agrees L φ) (cut : A.SearchTrace L pos φ) :
    ∀ᶠ G in L, (∃ i < A.project G b, signed pos (V ⊧/(i :> A.project G ∘ σ) φ)) ↔
      (∃ x < b, signed pos (OmegaQ ⊧/(x :> σ) φ)) := by
  have body (x : OmegaQ) : ∀ᶠ G in L, signed pos (V ⊧/(A.project G x :> A.project G ∘ σ) φ) ↔
      signed pos (OmegaQ ⊧/(x :> σ) φ) := by
    apply (ih (x :> σ)).mono
    intro G test
    have eq : A.project G ∘ (x :> σ) = (A.project G x :> A.project G ∘ σ) :=
      Matrix.comp_vecCons _ _ _
    rw [eq] at test
    rw [test]
  by_cases yes : ∃ x < b, signed pos (OmegaQ ⊧/(x :> σ) φ)
  · obtain ⟨x,hx,t⟩ := yes
    refine ((A.project_cmp wide x b).and (body x)).mono ?_
    rintro G ⟨e,k⟩
    exact iff_of_true ⟨_,e.2.mpr hx,k.mpr t⟩ ⟨x,hx,t⟩
  refine (A.bounded_induction (cut σ) b ?_ ?_).mono fun G no => iff_of_false no yes
  · refine (A.project_zero wide).mono ?_
    rintro G eq ⟨i,hi,_⟩
    exact (not_lt_of_ge (eq.symm ▸ (zero_le : (0 : V) ≤ i))) hi
  intro x hx prev
  refine ((prev.and (A.project_succ wide x)).and (body x)).mono ?_
  rintro G ⟨⟨no,eq⟩,test⟩ ⟨i,hi,t⟩
  rw [eq,lt_succ_iff_le] at hi
  rcases hi.eq_or_lt with rfl | lt
  · exact yes ⟨x,hx,test.mp t⟩
  exact no ⟨i,lt,t⟩

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
