module

public import Cardinals.Triples.SelectionFinite

/-!
# Open finite conditions in arithmetic

A condition is an internal finite set of tokens, stored as bits. Tokens can
declare names, record earlier columns or demand tests. A single witness w
contains the entire trial, including the assignment of all these names.
Openness asks for unbounded height and future length simultaneously.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def Extends (s t : M) : Prop := ∀ p ∈ s, p ∈ t

theorem Extends.refl (s : M) : Extends s s := fun _ h => h

theorem Extends.trans {s t u : M} (a : Extends s t) (b : Extends t u) :
    Extends s u := fun p h => b p (a p h)

instance extends_def : ℒₒᵣ-relation[M] Extends := by
  unfold Extends
  apply Definable.all
  apply Definable.imp <;> apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance

structure Trials (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  room : M → M → M → Prop
  sat : M → M → Prop
  roomDef : ℒₒᵣ-relation₃ room
  satDef : ℒₒᵣ-relation sat
  shrink : ∀ {h l h' l' w}, h ≤ h' → l ≤ l' → room h' l' w → room h l w

namespace Trials
variable (T : Trials M) {s t : M}

def fits (s w : M) : Prop := ∀ p ∈ s, T.sat w p

def Open (s : M) : Prop := ∀ h l, ∃ w, T.room h l w ∧ T.fits s w

instance fits_def : ℒₒᵣ-relation T.fits := by
  have := T.satDef
  unfold fits
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  · apply DefinableRel.comp (P := T.sat) <;> infer_instance

instance open_def : ℒₒᵣ-predicate T.Open := by
  have := T.roomDef
  unfold Open
  apply Definable.all
  apply Definable.all
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := T.room) <;> infer_instance
  · apply DefinableRel.comp (P := T.fits) <;> infer_instance

theorem restrict (sub : Extends s t) (ht : T.Open t) : T.Open s := by
  intro h l
  obtain ⟨w,cap,good⟩ := ht h l
  exact ⟨w,cap,fun p hp => good _ (sub p hp)⟩

theorem open_empty : T.Open ∅ ↔ ∀ h l, ∃ w, T.room h l w := by
  simp [Open, fits]

theorem fits_insert {w p : M} : T.fits (insert p s) w ↔ T.sat w p ∧ T.fits s w := by
  simp only [fits, mem_bitInsert_iff, or_imp, forall_and, forall_eq]

/-- A single obstruction at some bounds h,l for the witness extension t
suffices to switch to the command c. The remaining length j is arbitrary. -/
theorem compress {c : M} (hs : T.Open s)
    (step : ∀ h l i j, ∃ H L, ∀ w, T.room H L w → T.fits s w →
      ∃ v, T.room i j v ∧ T.fits s v ∧
        (¬T.sat v c → ∃ u, T.room h l u ∧ T.fits t u)) :
    T.Open t ∨ T.Open (insert c s) := by
  by_cases g : T.Open t
  · exact Or.inl g
  unfold Open at g
  obtain ⟨h,bad⟩ := not_forall.mp g
  obtain ⟨l,no⟩ := not_forall.mp bad
  right
  intro i j
  obtain ⟨H,L,move⟩ := step h l i j
  obtain ⟨w,res,ok⟩ := hs H L
  obtain ⟨v,cap,good,pull⟩ := move w res ok
  exact ⟨v,cap,T.fits_insert.mpr ⟨Classical.byContradiction fun bad => no (pull bad),good⟩⟩

end Trials
end Cardinals.Triples.Selection
end
