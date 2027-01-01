module

public import Cardinals.Triples.ExtensionTheory

/-!
# Additional first-order axioms on a selected interior suffice for reflection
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- The additional sentences are ordinary members of S. The code budget N
is chosen by the proof and may be nonstandard. -/
def ExtensionModels (S : Finset SetTheorySentence) (V : Type)
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  ∀ N s : V, ∃ M ≥ N, ∃ b, ∃ P : V → Prop, ∃ G H : V → V → V → Prop,
    ArithmeticModel M s b P G ∧
    ∃ K : Interior P s (s+1) (s+1+1) b, K.Interpretation N H ∧
      ∀ σ ∈ S, K.Sets↓[ℒₛₑₜ] ⊧ σ

theorem extension_readback {S : Finset SetTheorySentence} (models : ExtensionModels S V)
    (big : Large k) (pr : Proof (extendZF S) D (application assertion n)) :
    Holds syntaxTests.partialTrue n := by
  obtain ⟨u,hk,sep⟩ := budgets k
  obtain ⟨v,shift⟩ := shift_budget D
  let q := D+application assertion n+u+v
  obtain ⟨N,hn,valid⟩ := Interior.axiom_budget q
  obtain ⟨M,nm,b,P,G,H,A,K,R,extra⟩ := models N n
  have qn := (lt_add_one q).le.trans hn
  have lq : application assertion n ≤ q := le_add_self.trans (le_self_add.trans le_self_add)
  have dq : D ≤ q := le_self_add.trans (le_self_add.trans le_self_add)
  have uq : u ≤ q := le_add_self.trans le_self_add
  have ku := (lt_add_one _).le.trans hk
  have um := uq.trans (qn.trans nm)
  have wide : Large q := fun i => (big i).trans (ku.trans uq)
  have room := shift N ((add_le_add le_add_self le_rfl).trans hn)
  have ax := valid R
  have zf := R.standard_zf wide qn ax
  have innerZ : K.Sets↓[ℒₛₑₜ] ⊧* 𝗭 := Semantics.ModelsSet.of_subset zf Set.subset_union_left
  have z : K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭 := by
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
  have yes : H (application assertion n) 0 0 := by
    refine (R.truth.evaluation R.domain room).proof_sound (extendZF S) ?_ le_rfl pr 0 K.zero_allowed
    intro p hp _ hpax
    have pq := hp.le.trans dq
    rcases (extend_axioms S p).mp hpax with base | ⟨σ,hσ,rfl⟩
    · exact ax p pq base
    exact fun I _ => (R.sentence σ (pq.trans qn) I).mpr (extra σ hσ)
  have bd : application assertion n+0 ≤ N := by rw [add_zero]; exact lq.trans qn
  have hit := R.ambient_truth A le_rfl bd yes
  rw [A.input_eq le_rfl] at hit
  obtain ⟨L,_,along⟩ := A.exists_along
  exact A.readback (A.traces_of_sections along (A.sections along) syntaxTests.partialTrue) n hit

theorem extension_criterion (S : Finset SetTheorySentence)
    (models : ∀ (B : Type) [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : B),
      Large k → B↓[ℒₒᵣ] ⊧ F → ExtensionModels S B) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection S := by
  apply Unbounded.complete
  intro B _ _ k big
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,p⟩
  obtain ⟨D,pr⟩ := (proofTest_iff (extendZF S) n).mp p
  exact extension_readback (models B k big f) big pr

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
