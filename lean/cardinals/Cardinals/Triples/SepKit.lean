module

public import Cardinals.Triples.SepTemplates

/-!
# Arithmetic formulas for the three components of the interpretation
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Matrix



/-- The table recursion only needs the arithmetic operations. Their
interpretation can be checked separately for each choice of domain. -/
structure TemplateOps (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  good : V → V
  eqv : V → V → V → V
  mem : V → V → V → V
  dg : ℒₒᵣ-function₁ good
  de : ℒₒᵣ-function₃ eqv
  dm : ℒₒᵣ-function₃ mem

structure Templates (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] extends TemplateOps V where
  rg : ∀ n, Reads n (good n) (fun E I => Good E (zget I 0))
  re : ∀ n i j, Reads n (eqv n i j) (fun E I => Related E (zget I i) (zget I j))
  rm : ∀ n i j, Reads n (mem n i j) (fun E I => Member E (zget I i) (zget I j))

theorem binary_template {Q : (V → V → Prop) → V → V → Prop}
    (h : Uniform (fun E (ρ : Bool → V) => Q E (ρ true) (ρ false))) :
    ∃ c : V → V → V → V, (ℒₒᵣ-function₃ c) ∧
      ∀ n i j, Reads n (c n i j) (fun E I => Q E (zget I i) (zget I j)) := by
  let f : Bool → V → V := fun b x => if b then π₁ (π₂ x) else π₂ (π₂ x)
  have df : ∀ b, ℒₒᵣ-function₁ (f b) := by
    intro b
    cases b <;> simp only [f,Bool.false_eq_true,ite_false,ite_true]
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  obtain ⟨c,dc,hc⟩ := h pi₁ f inferInstance df
  refine ⟨fun n i j => c ⟪n,i,j⟫,?_,fun n i j => ?_⟩
  · apply DefinableFunction₁.comp (F := c)
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  simpa [f] using hc ⟪n,i,j⟫

theorem templates_exist : Nonempty (Templates V) := by
  obtain ⟨g,dg,rg⟩ := (Uniform.good (V := V) ()) (fun a => a) (fun _ _ => 0)
    (by infer_instance) (fun _ => by infer_instance)
  obtain ⟨e,de,re⟩ := binary_template (Q := Related (α := V)) (Uniform.related true false)
  obtain ⟨m,dm,rm⟩ := binary_template (Q := Member (α := V)) (Uniform.mem true false)
  exact ⟨⟨g,e,m,dg,de,dm⟩,rg,re,rm⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
