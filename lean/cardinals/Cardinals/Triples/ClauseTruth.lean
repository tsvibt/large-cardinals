module

public import Cardinals.Triples.ClauseNumerals

/-!
# A definable compositional satisfaction predicate in each PA model of F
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

structure Compositional (N : V) (P : V → Prop) : Prop where
  defined : ℒₒᵣ-predicate P
  relations : ℒₒᵣ-relation₃ (interp P)
  atoms : Atoms N P
  booleans : Booleans N P
  quantifiers : Quantifiers N P
  cofinal : ∀ z c u n I, Quant z c u → fitsAt N c n → IsSemiformula ℒₛₑₜ (n+1) u →
    Chosen P z c n I → ∀ l, ∃ j ≥ l, Chosen P z u (n+1) (prepend j I)

theorem truth_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (H₀ : V → V) (req : ∀ d, RequestsAt N s m d (H₀ d)) (room : probesFit N) :
    ∃ (D : V) (P : V → Prop), Enough D N ∧ Realized R ar N D (initial s m H₀ req) P ∧
      Compositional N P ∧ Numerals P R s := by
  obtain ⟨D,f,size,p,dp,real⟩ := growing_in_model model R ar N s m H₀ req
    (schedule (instanceTask (s+1+m))) (schedule_def (instanceTask_def _))
  exact ⟨D,_,size,real,⟨dp,interp_def dp,real.atoms room,real.booleans,p.quantifiers size,
    fun _ _ _ _ _ op fit body chosen => p.witness size op fit body chosen⟩,real.numerals room⟩

theorem satisfaction_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s : V) : ∃ M ≥ N, ∃ P : V → Prop, Compositional M P ∧ Numerals P R s := by
  have req : ∀ d : V, RequestsAt (withProbes N) s 0 d 0 := by
    intro d i hi
    exact (not_lt_of_ge zero_le hi).elim
  obtain ⟨_,P,_,_,sat,num⟩ := truth_in_model model R ar _ s 0 (fun _ => 0) req (probes_fit N)
  exact ⟨_,le_self_add,P,sat,num⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
