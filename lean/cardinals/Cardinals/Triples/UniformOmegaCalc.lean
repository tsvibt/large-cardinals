module

public import Cardinals.Triples.UniformOmegaSlots

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

/-- A single Σ₁ proof test, which we can specialize to any three slots. -/
def Computes (P : SetTheorySemisentence 3) (x y z : V) (T : SetTheory)
    [T.Presentation 𝚺 1] : Prop :=
  Provable T ((numAt x 0 ⋏ (numAt y 1 ⋏ numAt z (1+1))) 🡒
    atThree P 0 1 (1+1)).val

theorem Computes.use {P : SetTheorySemisentence 3} {x y z i j k : V} {C : Frm 0}
    (h : Computes P x y z T) (hx : U ⊢ C 🡒 numAt x i)
    (hy : U ⊢ C 🡒 numAt y j) (hz : U ⊢ C 🡒 numAt z k) :
    U ⊢ C 🡒 atThree P i j k := by
  have d : U ⊢ ∀¹ ∀¹ ∀¹ (((numberFormula x).subst ![bv' 0] ⋏
      ((numberFormula y).subst ![bv' 1] ⋏ (numberFormula z).subst ![bv' 2])) 🡒
      (⌜P⌝ : Frm 3)) := by
    apply TProof.all₂!
    simp only [Bootstrapping.Semiformula.shift_all, Bootstrapping.Semiformula.substs_all]
    apply TProof.all!
    unfold Computes at h
    rw [← tprovable_iff_provable] at h
    simpa [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs, SemitermVec.q, number_shift, closed_shift,
      numAt, atThree, Matrix.vecHead, Matrix.vecTail] using h
  refine C_trans (CK_of_C_of_C hx (CK_of_C_of_C hy hz)) ?_
  simpa [numAt, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₃! d (fv' i) (fv' j) (fv' k)

theorem specFive {P : Frm 5} (d : U ⊢ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ P) (i j k a b : V) :
    U ⊢ P.subst ![fv' i, fv' j, fv' k, fv' a, fv' b] := by
  have h : U ⊢ ∀¹ P.subst (SemitermVec.q ![fv' j, fv' k, fv' a, fv' b]) := by
    simpa using TProof.specialize₄! d (fv' j) (fv' k) (fv' a) (fv' b)
  simpa [Bootstrapping.Semiformula.substs_substs] using TProof.specialize! h (fv' i)

/-- For addition both inputs y and z name the same number in the base
case. For multiplication x and z do. -/
def initRule (P : SetTheorySemisentence 3) (A : SetTheorySemisentence 3) :
    SetTheorySentence := ∀¹ ∀¹ ∀¹ (((isEmpty ⇜ ![#0]) ⋏ A) 🡒 P)

theorem initAdd (base : 𝗭 ⊆ T) (i j k : V) :
    U ⊢ (atOne isEmpty i ⋏ atTwo same j k) 🡒 atThree (operation .add) i j k := by
  have d : 𝗭 ⊢ initRule (operation .add) (same ⇜ ![#1, #2]) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [initRule, operation, show translation.func .add = graph .add from rfl,
      graph, Semiformula.Operator.val, same, show (∅ : M) = 0 from rfl]
    exact fun _ _ h => Eq.symm h
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [initRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₃! h (fv' i) (fv' j) (fv' k)

theorem initMul (base : 𝗭 ⊆ T) (i j k : V) :
    U ⊢ (atOne isEmpty i ⋏ atOne isEmpty k) 🡒 atThree (operation .mul) i j k := by
  have d : 𝗭 ⊢ initRule (operation .mul) (isEmpty ⇜ ![#2]) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [initRule, operation, show translation.func .mul = graph .mul from rfl,
      graph, Semiformula.Operator.val, show (∅ : M) = 0 from rfl]
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [initRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [atOne, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₃! h (fv' i) (fv' j) (fv' k)

def recRule (P : SetTheorySemisentence 3) (A : SetTheorySemisentence 5) :
    SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ (((dom0 ⇜ ![#0]) ⋏ ((increment ⇜ ![#0, #2]) ⋏
    ((P ⇜ ![#0, #3, #1]) ⋏ A))) 🡒 (P ⇜ ![#2, #3, #4]))

theorem stepAdd (base : 𝗭 ⊆ T) (p q i j k : V) :
    U ⊢ (atOne dom0 p ⋏ (atTwo increment p i ⋏
      (atThree (operation .add) p j q ⋏ atTwo increment q k))) 🡒
      atThree (operation .add) i j k := by
  have d : 𝗭 ⊢ recRule (operation .add) (increment ⇜ ![#1, #4]) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [recRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      operation, show translation.func .add = graph .add from rfl,
      graph, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq, increment]
    exact fun _ _ hx => (plus_succ hx).symm
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [recRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using specFive h p q i j k

theorem stepMul (base : 𝗭 ⊆ T) (p q i j k : V) :
    U ⊢ (atOne dom0 p ⋏ (atTwo increment p i ⋏
      (atThree (operation .mul) p j q ⋏ atThree (operation .add) q j k))) 🡒
      atThree (operation .mul) i j k := by
  have d : 𝗭 ⊢ recRule (operation .mul) (operation .add ⇜ ![#1, #3, #4]) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    simp [recRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      operation, show translation.func .add = graph .add from rfl,
      show translation.func .mul = graph .mul from rfl,
      graph, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq, increment]
    exact fun _ _ hx => (times_succ hx).symm
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [recRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using specFive h p q i j k

end Cardinals.Triples.UniformOmega
end
