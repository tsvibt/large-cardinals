module

public import Cardinals.Triples.BoundedSyntax

/-!
# Extending the arithmetic request language

Reserve two record tags for numerical searches. Every other
request, including every command, keeps its old interpretation.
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

def program (t : Tags M) (Q : Requests M) : Requests M where
  need r := if Tagged t r then inputs t.decl r else Q.need r
  eligible r z := Tagged t r ∨ Q.eligible r z
  package r i := if Tagged t r then output t.decl r i else Q.package r i
  needDef := by
    have := tagged_def t
    have := inputs_def t.decl
    have := Q.needDef
    have d : ℒₒᵣ-relation[M] (fun y r => (Tagged t r → y = inputs t.decl r) ∧
        (¬Tagged t r → y = Q.need r)) := by definability
    apply d.of_iff
    intro v
    change v 0 = (if Tagged t (v 1) then _ else _) ↔ _
    by_cases h : Tagged t (v 1) <;> simp [h]
  eligibleDef := by
    have := tagged_def t
    have := Q.eligibleDef
    apply Definable.or
    · apply DefinablePred.comp (P := Tagged t); infer_instance
    apply DefinableRel.comp (P := Q.eligible) <;> infer_instance
  packageDef := by
    have := tagged_def t
    have := output_def t.decl
    have := Q.packageDef
    have d : ℒₒᵣ-relation₃[M] (fun y r i => (Tagged t r → y = output t.decl r i) ∧
        (¬Tagged t r → y = Q.package r i)) := by definability
    apply d.of_iff
    intro v
    change v 0 = (if Tagged t (v 1) then _ else _) ↔ _
    by_cases h : Tagged t (v 1) <;> simp [h]

theorem other (t : Tags M) (Q : Requests M) {r : M} (h : ¬Tagged t r) :
    (program t Q).need r = Q.need r ∧
    (∀ z, (program t Q).eligible r z ↔ Q.eligible r z) ∧
    ∀ z, (program t Q).package r z = Q.package r z := by
  simp [program,h]

variable {Q : Requests M} {n u : M} {test : M → M → Prop} {dt : ℒₒᵣ-relation test}
    {bot : M → Prop} {k : ℕ} {t : Tags M}

/-- All vectors of names use the same program. -/
def form (a : LanguageSpec (program t Q) n test dt u bot) (decl : a.decl = t.decl)
    (tag : a.tag = t.search) (pos : Bool) (c b : M) (ρ : Fin k → M) :
    Form a pos c b ρ where
  key := ⟪t.search pos,c,b,matrixToVec ρ⟫
  need p := by
    rw [decl]
    simp only [program,tagged_key,ite_true,inputs,tail,pi₁_pair,pi₂_pair,mem_bitInsert_iff,
      declarations_vec]
  eligible _ := .inl (tagged_key _ _ _ _ _)
  package i := by
    rw [decl,tag]
    simp only [program,tagged_key,ite_true,output,tail,pi₁_pair,pi₂_pair]

end Bounded.Store

end Cardinals.Triples.Selection
end
