module

public import Cardinals.Triples.SepUniform

/-!
# Uniform codes for well-foundedness, equality and membership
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

variable {α : Type*} {Q : (V → V → Prop) → (α → V) → V → Prop}

theorem Uniform.univ (l : Uniform (fun E (ρ : Option α → V) =>
      Q E (fun i => ρ (some i)) (ρ none))) : Uniform (fun E ρ => ∀ t, Q E ρ t) := by
  intro n f dn df
  let g : Option α → V → V := fun i a => i.elim 0 (fun j => f j a+1)
  have dg : ∀ i, ℒₒᵣ-function₁ (g i) := by
    rintro (_|i)
    · change ℒₒᵣ-function₁ (fun _ : V => (0 : V))
      infer_instance
    have := df i
    change ℒₒᵣ-function₁ (fun a => f i a+1)
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  have ds : ℒₒᵣ-function₁ (fun a => n a+1) := by
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  obtain ⟨u,du,hu⟩ := l _ g ds dg
  refine ⟨fun a => qqAll (u a),?_,fun a => ?_⟩
  · apply DefinableFunction₁.comp (F := qqAll); infer_instance
  simpa only [g,Option.elim,hd_addr,tl_addr] using (hu a).univ

theorem Uniform.someVar (l : Uniform (fun E (ρ : Option α → V) =>
      Q E (fun i => ρ (some i)) (ρ none))) : Uniform (fun E ρ => ∃ t, Q E ρ t) := by
  intro n f dn df
  let g : Option α → V → V := fun i a => i.elim 0 (fun j => f j a+1)
  have dg : ∀ i, ℒₒᵣ-function₁ (g i) := by
    rintro (_|i)
    · change ℒₒᵣ-function₁ (fun _ : V => (0 : V))
      infer_instance
    have := df i
    change ℒₒᵣ-function₁ (fun a => f i a+1)
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  have ds : ℒₒᵣ-function₁ (fun a => n a+1) := by
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  obtain ⟨u,du,hu⟩ := l _ g ds dg
  refine ⟨fun a => qqExs (u a),?_,fun a => ?_⟩
  · apply DefinableFunction₁.comp (F := qqExs); infer_instance
  simpa only [g,Option.elim,hd_addr,tl_addr] using (hu a).someVar

local macro "compile_rows" : tactic =>
  `(tactic| repeat' first
    | apply Uniform.edge | apply Uniform.conj | apply Uniform.disj | apply Uniform.negative
    | apply Uniform.both | apply Uniform.arrow | apply Uniform.univ | apply Uniform.someVar)
theorem Uniform.agree (r i j : α) :
    Uniform (fun (E : V → V → Prop) (ρ : α → V) => Profile.Agree E (ρ r) (ρ i) (ρ j)) := by
  unfold Profile.Agree
  compile_rows

theorem Uniform.good (i : α) :
    Uniform (fun (E : V → V → Prop) (ρ : α → V) => Profile.Good E (ρ i)) := by
  unfold Profile.Good
  compile_rows

theorem Uniform.region (i : α) :
    Uniform (fun (E : V → V → Prop) (ρ : α → V) => Profile.Region E (ρ i)) := by
  unfold Profile.Region
  compile_rows

theorem Uniform.stable (i j : α) :
    Uniform (fun (E : V → V → Prop) (ρ : α → V) => Profile.Stable E (ρ i) (ρ j)) := by
  unfold Profile.Stable Profile.Match
  compile_rows

theorem Uniform.related (i j : α) :
    Uniform (fun (E : V → V → Prop) (ρ : α → V) => Profile.Related E (ρ i) (ρ j)) := by
  unfold Profile.Related
  compile_rows

theorem Uniform.mem (i j : α) :
    Uniform (fun (E : V → V → Prop) (ρ : α → V) => Profile.Member E (ρ i) (ρ j)) := by
  unfold Profile.Member
  compile_rows

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
