module

public import Cardinals.Triples.InnerSchemes
public import Cardinals.Triples.ReplValidity

/-!
# Internal ZF proof soundness and standard ZF on the same smaller structure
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

namespace Profile.Bottom.Interior

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable {P : V → Prop} {G : V → V → V → Prop} {t g : V}
variable (K : Interior P s a d b)

include K in
theorem zero_inside : Inside P a 0 :=
  ⟨K.region.numbers 0 zero_le,K.system.world.down K.system.good K.system.base⟩

include K in
theorem zero_allowed : Matrix.Allowed (Inside P a) 0 := by
  intro i
  rw [zget_far zero_le]
  exact K.zero_inside

def ValidZF (k : V) (P : V → Prop) (a : V) (G : V → V → V → Prop) :=
  ∀ p ≤ k, p ∈ (𝗭𝗙).axiomClass → ∀ I, Matrix.Allowed (Inside P a) I → G p 0 I

namespace Interpretation
variable {K} (A : K.Interpretation N G)
include A

theorem sentence (φ : SetTheorySentence) (bd : (⌜φ⌝ : V) ≤ N) (I : V) :
    G ⌜φ⌝ 0 I ↔ K.Sets↓[ℒₛₑₜ] ⊧ φ := by
  have h : NamesFor K.presentation I ![] := fun i => Fin.elim0 i
  have t := A.truth.read_standard φ h (by simpa using bd)
  rw [Nat.cast_zero] at t
  exact t

theorem standard_zf (big : Large k) (kn : k ≤ N) (valid : ValidZF k P a G) :
    K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  apply models_theory_iff.mpr
  intro φ h
  have bd : (⌜φ⌝ : V) ≤ k := by
    rw [Sentence.quote_eq_encode]
    exact big _
  exact (A.sentence φ (bd.trans kn) 0).mp
    (valid _ bd (Theory.quote_mem_axiomClass h) 0 K.zero_allowed)

theorem proof (r : Room D N) (ax : ValidZF k P a G) (dk : D ≤ k)
    (hl : l ≤ D) (pr : Proof 𝗭𝗙 l p) : ∀ I, Matrix.Allowed (Inside P a) I → G p 0 I := by
  apply (A.truth.evaluation A.domain r).proof_sound 𝗭𝗙 _ hl pr
  exact fun q hq _ h => ax q (hq.le.trans dk) h

end Interpretation

theorem axiom_budget (k : V) : ∃ N ≥ k+1,
    ∀ {P : V → Prop} {s a d b : V} {G : V → V → V → Prop} {K : Interior P s a d b},
      K.Interpretation N G → ValidZF k P a G := by
  obtain ⟨u,hu,sep⟩ := budgets k
  obtain ⟨v,_,repl⟩ := replacement_budgets k
  have km : k+1 ≤ u+v := hu.trans le_self_add
  refine ⟨u+v,km,?_⟩
  intro P s a d b G K A p hp ax I ok
  have pm := hp.trans ((lt_add_one _).le.trans km)
  rcases (Theory.mem_axiomClass_union (T := 𝗭) (U := 𝗥𝗘𝗣𝗟)).mp ax with z|rep
  · rcases (Theory.mem_axiomClass_union (T := 𝗕𝗦𝗧) (U := 𝗦𝗘𝗣)).mp z with basic|sp
    · obtain ⟨σ,mem,rfl⟩ := (Reflection.finite_iff _ basic_finite _).mp basic
      exact (A.sentence σ pm I).mpr (models_theory_iff.mp K.bst σ mem)
    obtain ⟨t,⟨sf,cl⟩,a,b⟩ := sep p hp sp
    exact A.truth.close cl (by rw [add_zero]; exact pm) (b.trans le_self_add)
      (A.body sf (a.trans le_self_add) (b.trans le_self_add)) I
  obtain ⟨t,⟨sf,cl⟩,h⟩ := repl _ hp rep
  have cost := h.weaken (show v ≤ u+v from le_add_self)
  exact A.truth.close_allowed A.domain cl (by rw [add_zero]; exact pm) cost.2.2.2.2.1
    (fun _ yes => A.replacement sf cost yes) I ok

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
