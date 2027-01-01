module

public import Cardinals.Triples.ProofLines

/-!
# Arithmetic reflection from evaluations for a presented set theory

Both the proof and its axiom witnesses can be nonstandard. The source
PA model proves all lines through the proof bound by induction on a
definable predicate. The evaluation may depend on this proof. Its
construction from F is left to the application.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (T : SetTheory) [T.Presentation 𝚺 1]

namespace Evaluation
variable {D : M} (E : Evaluation D)

/-- Only the axiom sequents through D matter. In particular, both the
sentence and its witness are smaller than D. -/
theorem lines (roots : ∀ s p w, axm s p w ≤ D → p ∈ s → (ℒₛₑₜ).IsSentence p →
    T.IsAxiomWitness w p → E.valid s) : ∀ j ≤ D, E.lineIn T j := by
  have all : ∀ j : M, ∀ i < j, i ≤ D → E.lineIn T i := by
    refine Descent.induction ?_ ?_ ?_
    · have := E.lineIn_definable T
      definability
    · simp
    intro j ih i ij small
    rcases (lt_succ_iff_le.mp ij).eq_or_lt with rfl | lt
    · apply E.logicalIn T small (fun k hk => ih k hk (hk.le.trans small))
      intro s p w eq
      exact roots s p w (eq ▸ small)
    exact ih i lt small
  exact fun j hj => all (j+1) j (lt_add_one _) hj

/-- With one evaluation, any proof through the given bound is sound
when it validates the required axiom instances. -/
theorem proof_sound (axioms : ∀ p < D, (ℒₛₑₜ).IsSentence p → p ∈ T.axiomClass →
    ∀ e, E.ok e → E.sat e p) {d p : M} (small : d ≤ D) (hd : Proof T d p) :
    ∀ e, E.ok e → E.sat e p := by
  have line := E.lines T (by
    intro s q w bound mem closed hw e ok
    have ax : q ∈ T.axiomClass := Theory.mem_axiomClass_iff.mpr ⟨w,hw⟩
    exact ⟨q,mem,axioms q ((p_lt_axm s q w).trans_le bound) closed ax e ok⟩) d small hd.2
  rw [hd.1] at line
  intro e ok
  obtain ⟨q,hq,sat⟩ := line e ok
  rwa [mem_singleton_iff.mp hq] at sat

end Evaluation

/-- Readback from all allowed environments is required, even if the
evaluation admits no environments. The proof code is available before
choosing the evaluation. -/
def BuildsEvaluations : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x D : V),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof T D (application assertion x) → V↓[ℒₒᵣ] ⊧ F →
    ∃ E : Evaluation D,
      (∀ p < D, (ℒₛₑₜ).IsSentence p → p ∈ T.axiomClass → ∀ e, E.ok e → E.sat e p) ∧
      ((∀ e, E.ok e → E.sat e (application assertion x)) → Holds syntaxTests.partialTrue x)

theorem lower_of_evaluations (h : BuildsEvaluations T) :
    𝗣𝗔 ⊢ F 🡒 sentence syntaxTests (proofTest T) := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (sentence_iff _ _).mpr
  rintro x ⟨hc,hp,hd⟩
  obtain ⟨D,d⟩ := (proofTest_iff T x).mp hd
  obtain ⟨E,axioms,readback⟩ := h V x D ((closed_iff x).mp hc) ((prenex_iff x).mp hp) d f
  exact readback (E.proof_sound T axioms le_rfl d)

end Cardinals.Triples.Reflection
end
