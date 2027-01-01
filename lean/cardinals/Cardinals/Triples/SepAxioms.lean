module

public import Cardinals.Triples.SepClosure
public import Cardinals.Triples.RowModels

/-!
# A single bounded truth predicate validates the internal Separation axiom class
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

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

def Fits (p t : V) := IsSemiformula ℒₛₑₜ 1 t ∧ IsClosure ℒₛₑₜ p (sepCode t)

theorem fits_def : ℒₒᵣ-relation[V] Fits := by
  have := sf_def (M := V) ℒₛₑₜ
  have : ℒₒᵣ-relation[V] (IsClosure ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(closure_defined (V := V) (L := ℒₛₑₜ)).df⟩
  have : ℒₒᵣ-function₁[V] sepCode :=
    FFL.FirstOrder.Defined.to_definable ⟨(sep_defined (V := V)).df⟩
  unfold Fits
  definability

/-- Only bound one witness per recognized axiom. Neither its matrix nor
its reopened formula is assumed to be a subcode of the universal closure. -/
theorem budgets (k : V) : ∃ N ≥ k+1, ∀ p ≤ k, p ∈ (𝗦𝗘𝗣).axiomClass →
    ∃ t, Fits p t ∧ t+1 ≤ N ∧ sepCode t+0 ≤ N := by
  let C (p y : V) := (∃ t, Fits p t) → ∃ t, Fits p t ∧ t+1 ≤ y ∧ sepCode t+0 ≤ y
  have d : ℒₒᵣ-relation C := by
    have := fits_def (V := V)
    have : ℒₒᵣ-function₁[V] sepCode :=
      FFL.FirstOrder.Defined.to_definable ⟨(sep_defined (V := V)).df⟩
    unfold C
    definability
  have total (p : V) : ∃ y, C p y := by
    by_cases h : ∃ t, Fits p t
    · obtain ⟨t,ht⟩ := h
      exact ⟨(t+1)+(sepCode t+0),fun _ => ⟨t,ht,le_self_add,le_add_self⟩⟩
    exact ⟨0,fun a => (h a).elim⟩
  obtain ⟨b,B⟩ := bounded_image d (k+1) fun p _ => total p
  refine ⟨k+1+b,le_self_add,?_⟩
  intro p hp ax
  obtain ⟨y,hy,g⟩ := B p (lt_succ_iff_le.mpr hp)
  obtain ⟨t,h,a,c⟩ := g ((sepTest_iff p).mp ((Reflection.present_iff _ _ sep_mem p).mp ax))
  have yb : y ≤ k+1+b := hy.le.trans le_add_self
  exact ⟨t,h,a.trans yb,c.trans yb⟩

/-- One quotient and one arithmetical satisfaction relation for all
the internally recognized Separation axiom codes up to k. -/
theorem axioms_in_model (model : V↓[ℒₒᵣ] ⊧ F) (k : V) :
    ∃ N ≥ k+1, ∃ E : V → V → Prop, ∃ S : V → V → V → Prop,
      Model N E S ∧ ∀ p ≤ k, p ∈ (𝗦𝗘𝗣).axiomClass → ∀ I, S p 0 I := by
  obtain ⟨N,hN,B⟩ := budgets k
  obtain ⟨E,S,A⟩ := separation_in_model model N
  refine ⟨N,hN,E,S,A,?_⟩
  intro p hp ax
  obtain ⟨t,⟨sf,cl⟩,a,c⟩ := B p hp ax
  have bd : p+0 ≤ N := by rw [add_zero]; exact hp.trans ((lt_add_one _).le.trans hN)
  exact A.truth.close cl bd c (A.body sf a c)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
