module

public import Cardinals.Triples.BoundedProgram

/-!
# Installing the numerical decoder

A common payload supplies the current numerical cut. All other
tests are kept on the remaining tags. They may use the table and
the entire opaque payload, with bounded access to the number array.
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

namespace Bounded.Store
open Classical

structure Backend (n : M) where
  tags : Tags M
  live : M → M → Prop
  liveDef : ℒₒᵣ-relation live
  frame : ∀ w, Ground.Room n 0 0 w → ∀ i, live (core w) i →
    ∃ f : Frame M, ∀ x, live (core w) x ↔ f.live x
  rest : M → M → Prop
  restDef : ℒₒᵣ-relation rest
  locality : Local rest

namespace Backend
variable {n u : M} (a : Backend n)

def dispatch (w p : M) :=
  if π₁ p = a.tags.decl then declare a.live w p
  else if π₁ p = a.tags.search true then read true w p
  else if π₁ p = a.tags.search false then read false w p
  else a.rest w p

private theorem branch_def (tag : M) {yes no : M → M → Prop}
    (y : ℒₒᵣ-relation yes) (z : ℒₒᵣ-relation no) :
    ℒₒᵣ-relation (fun w p => if π₁ p = tag then yes w p else no w p) := by
  have d : ℒₒᵣ-relation[M] (fun w p =>
      (π₁ p = tag → yes w p) ∧ (π₁ p ≠ tag → no w p)) := by definability
  apply d.of_iff
  intro v
  by_cases h : π₁ (v 1) = tag <;> simp [h]

theorem dispatch_def : ℒₒᵣ-relation a.dispatch :=
  branch_def _ (declare_def a.liveDef)
    (branch_def _ (read_def true) (branch_def _ (read_def false) a.restDef))

theorem dispatch_local : Local a.dispatch := by
  intro w v p e h
  unfold dispatch
  split
  · exact declare_local a.live w v p e h
  split
  · exact read_local true w v p e h
  split
  · exact read_local false w v p e h
  exact a.locality w v p e h

theorem dispatch_other {p : M} (d : π₁ p ≠ a.tags.decl)
    (s : ∀ pos, π₁ p ≠ a.tags.search pos) (w : M) : a.dispatch w p ↔ a.rest w p := by
  simp [dispatch,d,s]

abbrev trials := Ground.trials n a.dispatch a.dispatch_def

def bot (Q : Requests M) (u i : M) :=
  (program a.tags Q).chosen a.trials u ⟪a.tags.decl,i⟫

theorem bot_def (Q : Requests M) (u : M) : ℒₒᵣ-predicate (a.bot Q u) := by
  apply DefinablePred.comp (P := (program a.tags Q).chosen a.trials u)
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def language (Q : Requests M) (u : M) :
    LanguageSpec (program a.tags Q) n a.dispatch a.dispatch_def u (a.bot Q u) where
  decl := a.tags.decl
  tag := a.tags.search
  live := a.live
  liveDef := a.liveDef
  locality := a.dispatch_local
  bottom _ := Iff.rfl
  declaration w i := by simp [dispatch]
  frame := a.frame
  search pos w p e := by
    cases pos
    · simp [dispatch,e,(a.tags.separate false).symm,a.tags.distinct]
    simp [dispatch,e,(a.tags.separate true).symm]

def request (Q : Requests M) (u : M) {k : ℕ} (pos : Bool) (c b : M) (ρ : Fin k → M)
    (hb : a.bot Q u b) (hρ : ∀ j, a.bot Q u (ρ j)) :
    Request (program a.tags Q) a.trials u (a.bot Q u) value pos c b ρ :=
  (form (a.language Q u) rfl rfl pos c b ρ).request hb hρ

end Backend
end Bounded.Store

end Cardinals.Triples.Selection
end
