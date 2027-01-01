module

public import Cardinals.Triples.SignTrace
public import Cardinals.Triples.SignWitness

/-!
# A common realization with fixed witnesses

The compiler need only give the usual local checks. One internal
bound works for arbitrary formula codes and environments below a cutoff,
and for the two designated instances even outside that cutoff.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Compiler
variable {Q : Requests M} {T : Trials M} {s : M}
    (C : Compiler ℒₛₑₜ Q T s) (hs : T.Open s) {D : Names M} {R : M → M → M → Prop}

/-- A family of assignments indexed by the environment/body pair.
The actual assignment used for lookup need not be bounded by k. -/
def Window (f : M → M) (k b : M) : Prop :=
  ∀ ⦃n e p⦄, ⟪e,p⟫ < k → IsSemiformula ℒₛₑₜ n p →
    (Q.plan T).ExactAt s (C.pos (f ⟪e,p⟫) p) b

theorem window (a : D.Reads (C.logic hs) R) {f : M → M} (df : ℒₒᵣ-function₁ f)
    (k : M) : ∃ b, C.Window f k b := by
  have dp := C.posDef
  have graph : ℒₒᵣ-function₁[M] (fun i => C.pos (f i) (π₂ i)) := by
    apply DefinableFunction₂.comp (F := C.pos)
    · exact df
    infer_instance
  obtain ⟨b,hb⟩ := (Q.plan T).together s graph k
  refine ⟨b,?_⟩
  intro n e p small hp
  have applyBound := hb ⟪e,p⟫ small
  rw [pi₂_pair] at applyBound
  obtain ⟨_,_,reject,_,_,_⟩ := (C.opposite (a.ok n (f ⟪e,p⟫)) hp).checks
  exact applyBound (reject.exactAt hs)

/-- These facts refer to the actual positive tests at one physical
trial. Both quantifiers read the designated instance on that trial. -/
structure Accurate (D : Names M) (k w : M) : Prop where
  read : ∀ ⦃n e p⦄, ⟪e,p⟫ < k → IsSemiformula ℒₛₑₜ n p →
    (T.sat w (C.pos e p) ↔ (C.logic hs).sat e p)
  exampleAt : ∀ ⦃n e p⦄, ⟪e,p⟫ < k → ⟪e,qqExs p⟫ < k → IsSemiformula ℒₛₑₜ (n+1) p →
    (T.sat w (C.pos e (qqExs p)) ↔
      T.sat w (C.pos (D.instanceEnv (C.logic hs) 0 ⟪e,p⟫) p))
  counterAt : ∀ ⦃n e p⦄, ⟪e,p⟫ < k → ⟪e,qqAll p⟫ < k → IsSemiformula ℒₛₑₜ (n+1) p →
    (T.sat w (C.pos e (qqAll p)) ↔
      T.sat w (C.pos (D.instanceEnv (C.logic hs) 1 ⟪e,p⟫) p))

theorem uniform (a : D.Reads (C.logic hs) R) (k : M) :
    ∃ b, ∀ w, T.room b b w → T.fits ((Q.plan T).stage s b) w →
      C.Accurate hs D k w := by
  obtain ⟨d,all⟩ := C.window hs a (f := pi₁) (by infer_instance) k
  obtain ⟨u,pos⟩ := C.window hs a (D.instanceEnv_def (C.logic hs) 0) k
  obtain ⟨v,neg⟩ := C.window hs a (D.instanceEnv_def (C.logic hs) 1) k
  let b := max d (max u v)
  have db : d ≤ b := le_max_left _ _
  have ub : u ≤ b := (le_max_left u v).trans (le_max_right _ _)
  have vb : v ≤ b := (le_max_right u v).trans (le_max_right _ _)
  refine ⟨b,?_⟩
  intro w room fit
  have read : ∀ ⦃n e p⦄, ⟪e,p⟫ < k → IsSemiformula ℒₛₑₜ n p →
      (T.sat w (C.pos e p) ↔ (C.logic hs).sat e p) := by
    intro n e p small hp
    have good := (all small hp).mono db w room fit
    rw [pi₁_pair] at good
    exact good
  refine ⟨read,?_,?_⟩
  · intro n e p body parent hp
    exact (read (n := n) parent (by simp [hp])).trans
      ((a.at_example e hp).trans ((pos body hp).mono ub w room fit).symm)
  intro n e p body parent hp
  exact (read parent (IsSemiformula.all.mpr hp)).trans
    ((a.at_counterexample e hp).trans ((neg body hp).mono vb w room fit).symm)

/-- A non-vacuous version, compatible with any later selected stage.
Both height and length can be increased after choosing the names. -/
theorem realize (a : D.Reads (C.logic hs) R) (k i h l : M) :
    ∃ w, T.room h l w ∧ T.fits ((Q.plan T).stage s i) w ∧ C.Accurate hs D k w := by
  obtain ⟨b,ok⟩ := C.uniform hs a k
  let A := Q.plan T
  obtain ⟨w,room,fit⟩ := A.stage_open hs (max i b) (max h b) (max l b)
  exact ⟨w,T.shrink (le_max_left _ _) (le_max_left _ _) room,
    fun t ht => fit t (A.stage_mono s (le_max_left i b) t ht),
    ok w (T.shrink (le_max_right _ _) (le_max_right _ _) room)
      (fun t ht => fit t (A.stage_mono s (le_max_right i b) t ht))⟩

end Compiler

end Cardinals.Triples.Selection
end
