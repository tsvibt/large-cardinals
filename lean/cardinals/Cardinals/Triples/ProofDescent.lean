module

public import Cardinals.Triples.ProofLines

/-!
# Applying the descent to a purported internal proof

D is a proof code, including its axiom witnesses. It is available before
requesting a table. The proof below permits every number, in particular the
index of a block axiom and both lengths at a restart, to be nonstandard.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection
open Descent

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Interface for the remaining interpretation. Each false block instance must
start the descent at its own count i+1. ZFC may be handled separately using
`zfc_iff`. -/
structure Comparison (x D : M) extends Evaluation D where
  a : M
  base : M
  height : M
  edges : M
  reserve : base + D ≤ height
  start : a + 4 ≤ edges
  zfc : ∀ p < D, (ℒₛₑₜ).IsSentence p → p ∈ (𝗭𝗙𝗖).axiomClass →
    ∀ e, ok e → sat e p
  block : ∀ i, application blockFormula (i+1) < D →
    ∀ e, ok e → ¬sat e (application blockFormula (i+1)) →
      ∃ (R : Rules a base) (l : M),
        edges ≤ l + (a + 2) ∧ R.active (i+1) 0 height l
  readback : (∀ e, ok e → sat e (application assertion x)) →
    Holds syntaxTests.partialTrue x

namespace Comparison
variable {x D : M} (C : Comparison x D)

private theorem failed_root {j : M} (hj : j ≤ D)
    (h : ¬((∀ i < j, C.line i) → C.line j)) :
    ∃ s p w, j = axm s p w ∧ p ∈ s ∧ (ℒₛₑₜ).IsSentence p ∧
      Iteration.theory.IsAxiomWitness w p ∧ ¬C.valid s := by
  by_contra hn
  apply h
  intro past
  apply C.logical hj past
  intro s p w eq hp hc hw
  by_contra bad
  exact hn ⟨s,p,w,eq,hp,hc,hw,bad⟩

/-- All ordinary inference steps and all ZFC axioms have been removed from
the alternative that needs a positive block count. -/
theorem step (j : M) (hj : j ≤ D) :
    ((∀ i < j, C.line i) → C.line j) ∨
    ∃ r, 0 < r ∧ r ≤ D ∧ (¬C.line j →
      ∃ (R : Rules C.a C.base) (l : M),
        C.edges ≤ l + (C.a + 2) ∧ R.active r 0 C.height l) := by
  by_cases h : (∀ i < j, C.line i) → C.line j
  · exact Or.inl h
  obtain ⟨s,p,w,rfl,hp,hc,hw,bad⟩ := C.failed_root hj h
  have small := (p_lt_axm s p w).trans_le hj
  have hm : p ∈ Iteration.theory.axiomClass := Theory.mem_axiomClass_iff.mpr ⟨w,hw⟩
  rcases (target_iff p).mp hm with hz | ⟨i,rfl⟩
  · exact (bad (fun e he => ⟨p,hp,C.zfc p small hc hz e he⟩)).elim
  refine Or.inr ⟨i+1, by simp, ((index_lt _ _).trans small).le, fun _ => ?_⟩
  unfold Evaluation.valid at bad
  obtain ⟨e,fail⟩ := not_forall.mp bad
  obtain ⟨he,no⟩ := not_imp.mp fail
  exact C.block i small e he fun sat => no ⟨_,hp,sat⟩

def trial (hd : Proof Iteration.theory D (application assertion x)) :
    Trial syntaxTests x where
  last := D
  valid := C.line
  defined := C.line_definable
  a := C.a
  base := C.base
  height := C.height
  edges := C.edges
  bound := D
  reserve := C.reserve
  start := C.start
  step := C.step
  conclusion := by
    intro good
    have h := good hd.2
    rw [hd.1] at h
    apply C.readback
    intro e he
    obtain ⟨p,hp,a⟩ := h e he
    rwa [mem_singleton_iff.mp hp] at a

include C in
theorem sound (hd : Proof Iteration.theory D (application assertion x)) :
    Holds syntaxTests.partialTrue x := (C.trial hd).sound

end Comparison

/-- The mark count may depend on the proof. The comparison may depend on the
entire returned table. None of the proof obligations are checks on the table. -/
def BuildsComparisons : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x D : V),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof Iteration.theory D (application assertion x) →
    ∃ n : V, ∀ g e s m : V, Code.Data false g e s m n → Nonempty (Comparison x D)

theorem interprets_of_comparisons (h : BuildsComparisons) :
    Interprets syntaxTests (proofTest Iteration.theory) := by
  intro V _ _ x hc hp hd
  obtain ⟨D,d⟩ := (proofTest_iff _ x).mp hd
  obtain ⟨n,build⟩ := h V x D ((closed_iff x).mp hc) ((prenex_iff x).mp hp) d
  refine ⟨n, fun g e s m t => ?_⟩
  obtain ⟨C⟩ := build g e s m t
  exact ⟨C.trial d⟩

theorem lower_of_comparisons (h : BuildsComparisons) : 𝗣𝗔 ⊢ F 🡒 rfn :=
  rfn_of_trials (interprets_of_comparisons h)

end Cardinals.Triples.Reflection
end
