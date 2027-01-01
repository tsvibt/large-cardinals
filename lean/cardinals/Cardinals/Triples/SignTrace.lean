module

public import Cardinals.Triples.SelectionCompiler
public import Cardinals.Triples.InternalCommandsBound

/-!
# Simultaneous trial truth with a fixed cutoff

Adapt the finite trace idea of Hu's LTF/DESCENT/TrialTrace.lean to
the fair history. Unlike an arbitrary realized condition, a sufficiently
late stage of this history reads every checked question below the cutoff
correctly in both directions. Even the cutoff can be nonstandard.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Plan
variable (A : Plan M) (s : M)

/-- A common stage and size bound. At that stage the raw answer at a
trial is equivalent to selection. -/
def ExactAt (p b : M) : Prop :=
  ∀ w, A.room b b w → A.fits (A.stage s b) w → (A.sat w p ↔ A.selected s p)

theorem exact_def : ℒₒᵣ-relation (A.ExactAt s) := by
  have := A.roomDef
  have := A.satDef
  unfold ExactAt
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := A.room) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := A.fits)
    · apply DefinableFunction₁.comp (F := A.stage s)
      infer_instance
    infer_instance
  apply Definable.biconditional
  · apply DefinableRel.comp (P := A.sat) <;> infer_instance
  apply DefinablePred.comp (P := A.selected s)
  infer_instance

variable {A s} {p b d : M}

theorem ExactAt.mono (yes : A.ExactAt s p b) (bd : b ≤ d) : A.ExactAt s p d := by
  intro w room fit
  exact yes w (A.shrink bd bd room) (fun t ht => fit t (A.stage_mono s bd t ht))

/-- Collect bounds for every entry for which some bound works.
This formulation keeps semantic hypotheses on the compiler out of
the arithmetic collection formula. -/
theorem together (A : Plan M) (s : M) {f : M → M}
    (df : ℒₒᵣ-function₁ f) (k : M) :
    ∃ b, ∀ i < k, (∃ u, A.ExactAt s (f i) u) → A.ExactAt s (f i) b := by
  have := A.exact_def s
  have d : ℒₒᵣ-relation[M] (fun i u => (∃ j, A.ExactAt s (f i) j) →
      A.ExactAt s (f i) u) := by
    apply Definable.imp
    · apply Definable.exs
      apply DefinableRel.comp (P := A.ExactAt s)
      · apply DefinableFunction₁.comp (F := f)
        infer_instance
      infer_instance
    apply DefinableRel.comp (P := A.ExactAt s)
    · apply DefinableFunction₁.comp (F := f)
      infer_instance
    infer_instance
  obtain ⟨b,hb⟩ := bounded_image d k (by
    intro i _
    by_cases h : ∃ j, A.ExactAt s (f i) j
    · obtain ⟨u,ok⟩ := h
      exact ⟨u,fun _ => ok⟩
    exact ⟨0,fun e => (h e).elim⟩)
  refine ⟨b,fun i hi h => ?_⟩
  obtain ⟨j,lt,ok⟩ := hb i hi
  exact (ok h).mono lt.le

end Plan

variable {Q : Requests M} {T : Trials M} {s c p : M}

/-- The negative case excludes a raw positive answer on any late
realization, including when the positive token is missing. -/
theorem Requests.Reject.exactAt (reject : Q.Reject T s c p) (hs : T.Open s) :
    ∃ b, (Q.plan T).ExactAt s p b := by
  let A := Q.plan T
  by_cases sel : Q.chosen T s p
  · obtain ⟨i,hi⟩ := sel
    exact ⟨i,fun _ _ fit => ⟨fun _ => ⟨i,hi⟩,fun _ => fit _ hi⟩⟩
  have no := (reject.negation hs).mpr sel
  have all : ∀ v ∈ insert c (Q.need ⟪0,c⟫), A.selected s v := by
    intro v hv
    rcases mem_bitInsert_iff.mp hv with rfl | hv
    · exact no
    exact reject.ready v hv
  obtain ⟨j,kept⟩ := A.collect all
  have elig := (reject.presentation.eligible 0).mpr rfl
  obtain ⟨h,l,read⟩ := reject.rule.sound 0 elig
  let b := max j (max h l)
  have jb : j ≤ b := le_max_left _ _
  have hb : h ≤ b := (le_max_left h l).trans (le_max_right _ _)
  have lb : l ≤ b := (le_max_right h l).trans (le_max_right _ _)
  refine ⟨b,fun w room fit => ⟨fun hit => ?_,fun yes => (sel yes).elim⟩⟩
  have saved : T.fits (insert c (Q.need ⟪0,c⟫)) w :=
    fun v hv => fit v (A.stage_mono s jb v (kept v hv))
  obtain ⟨cmd,need⟩ := T.fits_insert.mp saved
  have pkg : T.fits (Q.package ⟪0,c⟫ 0) w := by
    intro v hv
    have eq : v = p := (reject.presentation.package 0 rfl v).mp hv
    exact eq.symm ▸ hit
  obtain ⟨D,_,_,_,_,good,test,denied⟩ := read w (T.shrink hb lb room) need pkg
  exact (D.no_conflict good (denied cmd) test).elim

end Cardinals.Triples.Selection
end
