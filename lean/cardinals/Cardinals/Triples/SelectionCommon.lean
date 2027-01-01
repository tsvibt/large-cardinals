module

public import Cardinals.Triples.SelectionSchedule

/-!
# Fairness and common realizations, including nonstandard lists

Even an initial segment that is infinite from outside the PA model has a
single stage containing every token in it that is ever selected. The proof
uses arithmetic collection on the definable history relation.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language IsMapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Plan
variable (A : Plan M) {s : M}

theorem stage_open (hs : A.Open s) (n : M) : A.Open (A.stage s n) := by
  refine Descent.induction (P := fun i => A.Open (A.stage s i)) ?_ ?_ ?_ n
  · apply DefinablePred.comp (P := A.Open)
    exact A.stage_def s
  · rwa [A.stage_zero]
  intro i ih
  rcases A.stage_step s i with good | ⟨eq,_⟩
  · exact good.2.1
  · exact eq.symm ▸ ih

theorem stage_grows (s i : M) : Extends (A.stage s i) (A.stage s (i+1)) := by
  rcases A.stage_step s i with good | ⟨eq,_⟩
  · exact good.1
  rw [eq]
  exact Extends.refl _

theorem stage_mono (s : M) {i j : M} (h : i ≤ j) : Extends (A.stage s i) (A.stage s j) := by
  obtain ⟨k,rfl⟩ := le_iff_exists_add.mp h
  refine Descent.induction (P := fun k => Extends (A.stage s i) (A.stage s (i+k))) ?_ ?_ ?_ k
  · apply DefinableRel.comp (P := Extends)
    · infer_instance
    apply DefinableFunction₁.comp (F := A.stage s)
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  · rw [add_zero]
    exact Extends.refl _
  intro n ih
  rw [← add_assoc]
  exact ih.trans (A.stage_grows _ _)

def selected (s p : M) := ∃ i, p ∈ A.stage s i

instance selected_def (s : M) : ℒₒᵣ-predicate (A.selected s) := by
  unfold selected
  apply Definable.exs
  apply DefinableRel.comp (P := (· ∈ ·))
  · infer_instance
  · apply DefinableFunction₁.comp (F := A.stage s)
    infer_instance

theorem initial {p : M} (h : p ∈ s) : A.selected s p :=
  ⟨0,by rwa [A.stage_zero]⟩

/-- No standardness assumption on k or on the stages witnessing selection. -/
theorem stabilize (s k : M) :
    ∃ b, ∀ p < k, A.selected s p → p ∈ A.stage s b := by
  have d : ℒₒᵣ-relation[M] (fun p i => A.selected s p → p ∈ A.stage s i) := by
    apply Definable.imp
    · apply DefinablePred.comp (P := A.selected s)
      infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    · apply DefinableFunction₁.comp (F := A.stage s)
      infer_instance
  obtain ⟨b,hb⟩ := bounded_image d k (by
    intro p _
    by_cases h : A.selected s p
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun a => (h a).elim⟩)
  refine ⟨b,fun p hp g => ?_⟩
  obtain ⟨i,lt,step⟩ := hb p hp
  exact A.stage_mono s lt.le p (step g)

theorem collect {t : M} (h : ∀ p ∈ t, A.selected s p) :
    ∃ b, Extends t (A.stage s b) := by
  obtain ⟨b,good⟩ := A.stabilize s t
  exact ⟨b,fun p hp => good p (lt_of_mem hp) (h p hp)⟩

theorem common (hs : A.Open s) {t : M} (h : ∀ p ∈ t, A.selected s p) : A.Open t := by
  obtain ⟨b,m⟩ := A.collect h
  exact A.restrict m (A.stage_open hs b)

theorem common_below (hs : A.Open s) (k h l : M) :
    ∃ w, A.room h l w ∧ ∀ p < k, A.selected s p → A.sat w p := by
  obtain ⟨b,hb⟩ := A.stabilize s k
  obtain ⟨w,cap,sat⟩ := A.stage_open hs b h l
  exact ⟨w,cap,fun p hp sel => sat _ (hb p hp sel)⟩

theorem common_array (hs : A.Open s) (x n : M)
    (h : ∀ i < n, A.selected s (zget x i)) (H L : M) :
    ∃ w, A.room H L w ∧ ∀ i < n, A.sat w (zget x i) := by
  obtain ⟨t,mem⟩ := array_range x n
  have good : ∀ p ∈ t, A.selected s p := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := (mem p).mp hp
    exact h i hi
  obtain ⟨w,room,sat⟩ := A.common hs good H L
  exact ⟨w,room,fun i hi => sat _ ((mem _).mpr ⟨i,hi,rfl⟩)⟩

/-- A request can be activated by an internal finite set of parameters
that arrive at different, arbitrarily late stages. -/
theorem fair (hs : A.Open s) {r t : M} (ready : ∀ p ∈ t, A.selected s p)
    (dense : ∀ u, A.Open u → Extends t u → ∃ v, A.option r u v) :
    ∃ i, A.solved r (A.stage s i) (A.stage s (i+1)) := by
  obtain ⟨b,hb⟩ := A.collect ready
  let j := pair r b
  have late : b ≤ j := le_pair_right r b
  refine ⟨j,?_⟩
  have step := A.stage_step s j
  unfold allowed at step
  rw [show π₁ j = r from pi₁_pair _ _] at step
  rcases step with h | ⟨_,bad⟩
  · exact h.2.2
  exact (bad (dense _ (A.stage_open hs j) (hb.trans (A.stage_mono s late)))).elim

end Plan
end Cardinals.Triples.Selection
end
