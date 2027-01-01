module

public import Cardinals.Triples.InnerProof

/-!
# Two interpretations with one numerical row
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

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- Select both truth predicates after fixing the required set formula
bound. The ambient interpretation can have a much larger budget. -/
theorem paired_model (f : V↓[ℒₒᵣ] ⊧ F) (N s : V) :
    ∃ M ≥ N, ∃ b, ∃ P : V → Prop, ∃ G H : V → V → V → Prop,
      ArithmeticModel M s b P G ∧
      ∃ K : Interior P s (s+1) (s+1+1) b, K.Interpretation N H := by
  obtain ⟨C⟩ := templates_exist (V := V)
  obtain ⟨T,tab⟩ := C.restricted.table (N+1)
  obtain ⟨g,hg⟩ := output_test (V := V)
  obtain ⟨k,room⟩ := code_room T g
  let L := T+(N+1)+k
  obtain ⟨M,hm,b,P,G,A,_,_,_,K,_,sep,_,repl⟩ := model_with_schemes f L s
  obtain ⟨B,_,sat,mb⟩ := A.origin
  have lm := (lt_add_one L).le.trans hm
  have small : N ≤ M := (lt_add_one _).le.trans (le_add_self.trans (le_self_add.trans lm))
  have sp : K.Separates k := by
    rintro R ⟨u,hu,h⟩
    exact sep R ⟨u,hu.trans le_add_self,h⟩
  have rp : K.Replaces k := by
    rintro R ⟨u,hu,h⟩
    exact repl R ⟨u,hu.trans le_add_self,h⟩
  exact ⟨M,small,b,P,G,innerSat T P (s+1),A,K,
    K.interpret (C := C) tab sat (le_self_add.trans (lm.trans mb)) hg room
      (le_add_self.trans (lm.trans mb)) sp rp⟩

/-- At a nonstandard bound both structures satisfy their entire standard
theory, and the smaller structure simultaneously validates internal proofs. -/
theorem zf_sound (f : V↓[ℒₒᵣ] ⊧ F) (big : Large k) (D L s : V) :
    ∃ N ≥ L, ∃ M ≥ N, ∃ b, ∃ P : V → Prop, ∃ G H : V → V → V → Prop,
      ∃ A : ArithmeticModel M s b P G, ∃ K : Interior P s (s+1) (s+1+1) b,
      A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭 ∧ K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧
      K.Interpretation N H ∧ ∀ l ≤ D, ∀ p, Proof 𝗭𝗙 l p → H p 0 0 := by
  obtain ⟨u,hk,sep⟩ := budgets k
  obtain ⟨v,shift⟩ := shift_budget D
  let q := D+L+u+v
  obtain ⟨N,hn,valid⟩ := Interior.axiom_budget q
  obtain ⟨M,nm,b,P,G,H,A,K,R⟩ := paired_model f N s
  have qn := (lt_add_one q).le.trans hn
  have lq : L ≤ q := le_add_self.trans (le_self_add.trans le_self_add)
  have dq : D ≤ q := le_self_add.trans (le_self_add.trans le_self_add)
  have uq : u ≤ q := le_add_self.trans le_self_add
  have ku := (lt_add_one _).le.trans hk
  have um := uq.trans (qn.trans nm)
  have wide : Large q := fun i => (big i).trans (ku.trans uq)
  have room := shift N ((add_le_add le_add_self le_rfl).trans hn)
  have ax := valid R
  refine ⟨N,lq.trans qn,M,nm,b,P,G,H,A,K,?_,R.standard_zf wide qn ax,R,
    fun _ h _ pr => R.proof room ax dq h pr 0 K.zero_allowed⟩
  apply models_theory_iff.mpr
  rintro φ (basic | sp)
  · exact models_theory_iff.mp A.model.basic _ basic
  have bd : (⌜φ⌝ : V) ≤ k := by
    rw [Sentence.quote_eq_encode]
    exact big _
  obtain ⟨t,⟨sf,cl⟩,r,h⟩ := sep _ bd (Theory.quote_mem_axiomClass sp)
  have size := bd.trans (ku.trans um)
  exact (A.model.truth.sentence A.system.world φ size 0).mp
    (A.model.truth.close cl (by rwa [add_zero]) (h.trans um)
      (A.model.body sf (r.trans um) (h.trans um)) 0)

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
