module

public import Cardinals.Triples.ReplClosure

/-!
# Uniform bounds for the actual Replacement axioms and all intermediate formulas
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

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

def fitsReplacement (p t : V) :=
  IsSemiformula ℒₛₑₜ 2 t ∧ IsClosure ℒₛₑₜ p (replCode t)

def EnoughFor (t N : V) :=
  t+2 ≤ N ∧ flipArgs t+2 ≤ N ∧ atArgs (flipArgs t) 0 2+(2+1) ≤ N ∧
  uniqueCode t+0 ≤ N ∧ replCode t+0 ≤ N ∧ imageCode t+1 ≤ N

theorem EnoughFor.weaken (h : EnoughFor t N) (b : N ≤ B) : EnoughFor t B := by
  obtain ⟨u,v,w,x,y,z⟩ := h
  exact ⟨u.trans b,v.trans b,w.trans b,x.trans b,y.trans b,z.trans b⟩

theorem enough_for (t : V) : ∃ N, EnoughFor t N := by
  refine ⟨(t+2+(flipArgs t+2))+(atArgs (flipArgs t) 0 2+(2+1)+(uniqueCode t+0))+
    (replCode t+0+(imageCode t+1)),?_⟩
  exact ⟨le_self_add.trans (le_self_add.trans le_self_add),
    le_add_self.trans (le_self_add.trans le_self_add),
    le_self_add.trans (le_add_self.trans le_self_add),
    le_add_self.trans (le_add_self.trans le_self_add),
    le_self_add.trans le_add_self,le_add_self.trans le_add_self⟩

theorem fitsReplacement_def : ℒₒᵣ-relation[V] fitsReplacement := by
  have := sf_def (M := V) ℒₛₑₜ
  have : ℒₒᵣ-relation[V] (IsClosure ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(closure_defined (V := V) (L := ℒₛₑₜ)).df⟩
  have : ℒₒᵣ-function₁[V] replCode :=
    FFL.FirstOrder.Defined.to_definable ⟨(repl_defined (V := V)).df⟩
  unfold fitsReplacement
  definability

theorem enough_for_def : ℒₒᵣ-relation[V] EnoughFor := by
  have : ℒₒᵣ-function₁[V] uniqueCode :=
    FFL.FirstOrder.Defined.to_definable ⟨(unique_defined (V := V)).df⟩
  have : ℒₒᵣ-function₁[V] replCode :=
    FFL.FirstOrder.Defined.to_definable ⟨(repl_defined (V := V)).df⟩
  have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
  have : ℒₒᵣ-function₁[V] (Bootstrapping.shift ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(Bootstrapping.shift.defined (L := ℒₛₑₜ) (V := V)).df⟩
  have d : ℒₒᵣ-function₁[V] imageCode := by
    unfold imageCode
    apply DefinableFunction₁.comp (F := qqExs)
    apply DefinableFunction₂.comp (F := qqAnd) <;> infer_instance
  unfold EnoughFor flipArgs atArgs
  definability

theorem replacement_budgets (k : V) : ∃ N ≥ k+1, ∀ p ≤ k, p ∈ (𝗥𝗘𝗣𝗟).axiomClass →
    ∃ t, fitsReplacement p t ∧ EnoughFor t N := by
  let C (p y : V) := (∃ t, fitsReplacement p t) → ∃ t, fitsReplacement p t ∧ EnoughFor t y
  have d : ℒₒᵣ-relation C := by
    have := fitsReplacement_def (V := V)
    have := enough_for_def (V := V)
    unfold C
    definability
  have total (p : V) : ∃ y, C p y := by
    by_cases h : ∃ t, fitsReplacement p t
    · obtain ⟨t,ht⟩ := h
      obtain ⟨y,hy⟩ := enough_for t
      exact ⟨y,fun _ => ⟨t,ht,hy⟩⟩
    exact ⟨0,fun a => (h a).elim⟩
  obtain ⟨b,B⟩ := bounded_image d (k+1) fun p _ => total p
  refine ⟨k+1+b,le_self_add,?_⟩
  intro p hp ax
  obtain ⟨y,hy,g⟩ := B p (lt_succ_iff_le.mpr hp)
  obtain ⟨t,h,a⟩ := g ((replTest_iff p).mp ((Reflection.present_iff _ _ repl_mem p).mp ax))
  exact ⟨t,h,a.weaken (hy.le.trans le_add_self)⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
