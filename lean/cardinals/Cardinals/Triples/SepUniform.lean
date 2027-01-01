module

public import Cardinals.Triples.SepConnectives

/-!
# Uniform translation templates for predicates on rows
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

variable {α : Type*} {Q G : (V → V → Prop) → (α → V) → Prop}

scoped instance and_def : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
scoped instance or_def : ℒₒᵣ-function₂[V] qqOr := FFL.FirstOrder.Defined.to_definable ⟨qqOr_defined.df⟩
scoped instance all_def : ℒₒᵣ-function₁[V] qqAll := FFL.FirstOrder.Defined.to_definable ⟨qqForall_defined.df⟩
scoped instance ex_def : ℒₒᵣ-function₁[V] qqExs := FFL.FirstOrder.Defined.to_definable ⟨qqExsists_defined.df⟩
scoped instance equiv_def : ℒₒᵣ-function₂[V] equivCode := by
  have : ℒₒᵣ-function₁[V] (neg ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(neg.defined (L := ℒₛₑₜ) (V := V)).df⟩
  unfold equivCode
  apply DefinableFunction₂.comp (F := qqAnd) <;>
    apply DefinableFunction₂.comp (F := qqOr)
  · apply DefinableFunction₁.comp (F := neg ℒₛₑₜ); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := neg ℒₛₑₜ); infer_instance
  infer_instance

scoped instance deny_def : ℒₒᵣ-function₁[V] deny := by
  unfold deny
  apply DefinableFunction₂.comp (F := equivCode) <;> infer_instance

/-- A code varying arithmetically with an index a. Both the arity and each
slot may depend on a. This permits nonstandard variable indices. -/
def Uniform {α : Type*} (Q : (V → V → Prop) → (α → V) → Prop) :=
  ∀ (n : V → V) (f : α → V → V), (ℒₒᵣ-function₁ n) → (∀ i, ℒₒᵣ-function₁ (f i)) →
    ∃ c : V → V, (ℒₒᵣ-function₁ c) ∧ ∀ a,
      Reads (n a) (c a) (fun E I => Q E (fun i => zget I (f i a)))

theorem Uniform.edge (i j : α) :
    Uniform (fun (E : V → V → Prop) (ρ : α → V) => E (ρ i) (ρ j)) := by
  intro n f dn df
  refine ⟨fun a => edgeCode (n a) (f i a) (f j a),?_,fun _ => read_edge _ _ _⟩
  have := df i
  have := df j
  apply DefinableFunction₃.comp (F := edgeCode) <;> infer_instance

theorem Uniform.conj (l : Uniform Q) (r : Uniform G) :
    Uniform (fun E ρ => Q E ρ ∧ G E ρ) := by
  intro n f dn df
  obtain ⟨u,du,hu⟩ := l n f dn df
  obtain ⟨v,dv,hv⟩ := r n f dn df
  refine ⟨fun a => qqAnd (u a) (v a),?_,fun a => (hu a).conj (hv a)⟩
  apply DefinableFunction₂.comp (F := qqAnd) <;> infer_instance

theorem Uniform.disj (l : Uniform Q) (r : Uniform G) :
    Uniform (fun E ρ => Q E ρ ∨ G E ρ) := by
  intro n f dn df
  obtain ⟨u,du,hu⟩ := l n f dn df
  obtain ⟨v,dv,hv⟩ := r n f dn df
  refine ⟨fun a => qqOr (u a) (v a),?_,fun a => (hu a).disj (hv a)⟩
  apply DefinableFunction₂.comp (F := qqOr) <;> infer_instance

theorem Uniform.both (l : Uniform Q) (r : Uniform G) :
    Uniform (fun E ρ => Q E ρ ↔ G E ρ) := by
  intro n f dn df
  obtain ⟨u,du,hu⟩ := l n f dn df
  obtain ⟨v,dv,hv⟩ := r n f dn df
  refine ⟨fun a => equivCode (u a) (v a),?_,fun a => (hu a).both (hv a)⟩
  apply DefinableFunction₂.comp (F := equivCode) <;> infer_instance

theorem Uniform.negative (l : Uniform Q) : Uniform (fun E ρ => ¬Q E ρ) := by
  intro n f dn df
  obtain ⟨u,du,hu⟩ := l n f dn df
  refine ⟨fun a => deny (u a),?_,fun a => (hu a).negative⟩
  apply DefinableFunction₁.comp (F := deny); infer_instance

theorem Uniform.arrow (l : Uniform Q) (r : Uniform G) : Uniform (fun E ρ => Q E ρ → G E ρ) := by
  simpa only [or_iff_not_imp_left,not_not] using l.negative.disj r

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
