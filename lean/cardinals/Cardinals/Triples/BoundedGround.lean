module

public import Cardinals.Triples.BoundedToken

/-!
# Adding numerical search instructions to the ground trials

The instruction set must reserve the tags, expose the column used
for numerical declarations, and access numerical names locally.
The old condition code itself is a fresh slot. Only the declaration
and a rank-zero arithmetic test are added.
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

theorem core_def : ℒₒᵣ-function₁[M] core := by
  have aux (n : ℕ) : ℒₒᵣ-function₁[M] (fun w => setTail n w 0) := by
    induction n with
    | zero => simp only [setTail]; infer_instance
    | succ n ih =>
      simp only [setTail]
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₁.comp (F := fun w => setTail n w 0)
      infer_instance
  exact aux 7

def declare (live : M → M → Prop) (w p : M) := live (core w) (value w (π₂ p))

theorem declare_def {live : M → M → Prop} (d : ℒₒᵣ-relation live) :
    ℒₒᵣ-relation (declare live) := by
  have := core_def (M := M)
  have := value_def (M := M)
  unfold declare
  definability

theorem declare_local (live : M → M → Prop) : Local (declare live) := by
  intro w v p eq old h
  unfold declare at *
  rwa [← eq,old _ (pi₂_le_self p)]

variable {Q : Requests M} {n u : M} {test : M → M → Prop} {dt : ℒₒᵣ-relation test}
    {bot : M → Prop} {k : ℕ} {ρ : Fin k → M} {pos : Bool} {c b : M}

/-- A local condition on the old token language. No freshness or
record extension axiom is needed. Malformed payloads may have
no live values at all. -/
structure LanguageSpec (Q : Requests M) (n : M) (test : M → M → Prop)
    (dt : ℒₒᵣ-relation test) (u : M) (bot : M → Prop) where
  decl : M
  tag : Bool → M
  live : M → M → Prop
  liveDef : ℒₒᵣ-relation live
  locality : Local test
  bottom : ∀ i, bot i ↔ Q.chosen (Ground.trials n test dt) u ⟪decl,i⟫
  declaration : ∀ w i, test w ⟪decl,i⟫ ↔ declare live w ⟪decl,i⟫
  frame : ∀ w, Ground.Room n 0 0 w → ∀ i, live (core w) i →
    ∃ f : Frame M, ∀ x, live (core w) x ↔ f.live x
  search : ∀ pos w p, π₁ p = tag pos → (test w p ↔ read pos w p)

/-- The prerequisites are precisely the names of the bound and the
parameters. Any output index is syntactically eligible. -/
structure Form (a : LanguageSpec Q n test dt u bot)
    (pos : Bool) (c b : M) (ρ : Fin k → M) where
  key : M
  need : ∀ p, p ∈ Q.need ⟪1,key⟫ ↔ p = ⟪a.decl,b⟫ ∨ ∃ j, p = ⟪a.decl,ρ j⟫
  eligible : ∀ i, Q.eligible ⟪1,key⟫ i
  package : ∀ i, Q.package ⟪1,key⟫ i =
    insert ⟪a.decl,i⟫ (insert (token (a.tag pos) c b i (matrixToVec ρ)) ∅)

namespace Form
variable {a : LanguageSpec Q n test dt u bot} (r : Form a pos c b ρ)

theorem package_iff (w i : M) :
    (Ground.trials n test dt).fits (Q.package ⟪1,r.key⟫ i) w ↔
      a.live (core w) (value w i) ∧
        query pos c (value w b ∷ value w i ∷ matrixToVec (value w ∘ ρ)) := by
  rw [r.package,Trials.fits_insert,Trials.fits_insert]
  change test w _ ∧ test w _ ∧ _ ↔ _
  rw [a.declaration,a.search pos _ _ (by simp [token]),read_token]
  simp [declare,Trials.fits]

theorem ready (hb : bot b) (hρ : ∀ j, bot (ρ j)) :
    ∀ p ∈ Q.need ⟪1,r.key⟫, Q.chosen (Ground.trials n test dt) u p := by
  intro p hp
  rcases (r.need p).mp hp with rfl | ⟨j,rfl⟩
  · exact (a.bottom _).mp hb
  exact (a.bottom _).mp (hρ j)

theorem fresh {g : M} (inc : Extends (Q.need ⟪1,r.key⟫) g) :
    b < g ∧ ∀ j, ρ j < g :=
  ⟨(le_pair_right _ _).trans_lt (lt_of_mem (inc _ ((r.need _).mpr (.inl rfl)))),
    fun j => (le_pair_right _ _).trans_lt
      (lt_of_mem (inc _ ((r.need _).mpr (.inr ⟨j,rfl⟩))))⟩

end Form
end Bounded.Store

end Cardinals.Triples.Selection
end
