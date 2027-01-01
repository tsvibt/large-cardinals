module

public import Cardinals.Triples.RowSelection

/-!
# Facts supported on a common trial

A fact may require a different internal guard and height for each
tuple. The existence of such a guard is arithmetic when the fact is.
This permits induction on nonstandard numeral indices.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Plan
variable (P : Plan M) (s : M)

def Supports (φ : M → Prop) : Prop :=
  ∃ g, (∀ p ∈ g, P.selected s p) ∧ ∃ h l, ∀ w, P.room h l w → P.fits g w → φ w

variable {P s} {φ ψ : M → Prop}

theorem Supports.and (u : P.Supports s φ) (v : P.Supports s ψ) :
    P.Supports s (fun w => φ w ∧ ψ w) := by
  obtain ⟨g,a,h,l,b⟩ := u
  obtain ⟨f,c,i,m,d⟩ := v
  refine ⟨g ∪ f,fun x hx => (mem_cup_iff.mp hx).elim (a x) (c x),h+i,l+m,?_⟩
  intro w r ok
  exact ⟨b w (P.shrink le_self_add le_self_add r)
      (fun y hy => ok y (mem_cup_iff.mpr (.inl hy))),
    d w (P.shrink le_add_self le_add_self r)
      (fun y hy => ok y (mem_cup_iff.mpr (.inr hy)))⟩

theorem Supports.imp (u : P.Supports s φ) (f : ∀ w, φ w → ψ w) : P.Supports s ψ := by
  obtain ⟨g,a,h,l,b⟩ := u
  exact ⟨g,a,h,l,fun w r ok => f w (b w r ok)⟩

theorem Supports.realize (u : P.Supports s φ) (hs : P.Open s) : ∃ w, φ w := by
  obtain ⟨g,a,h,l,b⟩ := u
  obtain ⟨w,r,ok⟩ := P.common hs a h l
  exact ⟨w,b w r ok⟩

theorem supports_of_token {p : M} (sel : P.selected s p)
    (test : ∀ w, P.sat w p → φ w) : P.Supports s φ := by
  have all : ∀ x ∈ insert p (∅ : M), P.selected s x := by
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | h
    · exact sel
    simp at h
  exact ⟨_,all,0,0,fun w _ f => test w (P.fits_insert.mp f).1⟩

variable (P s)

def ReadsAs (value : M → M → M) (n x : M) := P.Supports s (fun w => value w x = n)

theorem readsAs_def {value : M → M → M} (d : ℒₒᵣ-function₂ value) :
    ℒₒᵣ-relation[M] (P.ReadsAs s value) := by
  have := P.roomDef
  have := P.selected_def s
  have := P.toTrials.fits_def
  unfold ReadsAs Supports
  apply Definable.exs
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinablePred.comp (P := P.selected s)
    infer_instance
  apply Definable.exs
  apply Definable.exs
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := P.room) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := P.fits) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := value) <;> infer_instance
  infer_instance

end Plan

end Cardinals.Triples.Selection
end
