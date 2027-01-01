module

public import Cardinals.Triples.SepKit

/-!
# One arithmetic evaluation of a translation instruction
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



def lookup (T c n : V) := zget (zget T c) n

instance lookup_def : ℒₒᵣ-function₃[V] lookup := by
  unfold lookup
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance

namespace TemplateOps

variable (K : TemplateOps V)

def atom (n r v : V) :=
  mux r 0 (K.eqv n (position n v.[0]) (position n v.[1]))
    (K.mem n (position n v.[0]) (position n v.[1]))

def guardAll (n u : V) := qqAll (qqOr (deny (K.good (n+1))) u)
def guardEx (n u : V) := qqExs (qqAnd (K.good (n+1)) u)

def step (T c n : V) :=
  let h := fstIdx c
  let p := sndIdx c
  let a := K.atom n (π₁ (π₂ p)) (π₂ (π₂ p))
  let l := lookup T (π₁ p) n
  let r := lookup T (π₂ p) n
  let u := lookup T p (n+1)
  mux h 0 a (mux h 1 (deny a) (mux h 2 qqVerum (mux h 3 qqFalsum
    (mux h 4 (qqAnd l r) (mux h 5 (qqOr l r) (mux h 6 (K.guardAll n u) (K.guardEx n u)))))))

theorem atom_def : ℒₒᵣ-function₃ K.atom := by
  have := K.de
  have := K.dm
  have : ℒₒᵣ-function₂[V] nth := FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
  unfold atom
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := K.eqv)
    · infer_instance
    all_goals
      apply DefinableFunction₂.comp (F := position)
      · infer_instance
      apply DefinableFunction₂.comp (F := nth) <;> infer_instance
  apply DefinableFunction₃.comp (F := K.mem)
  · infer_instance
  all_goals
    apply DefinableFunction₂.comp (F := position)
    · infer_instance
    apply DefinableFunction₂.comp (F := nth) <;> infer_instance

theorem step_def : ℒₒᵣ-function₃ K.step := by
  have := K.atom_def
  have := K.dg
  have : ℒₒᵣ-function₁[V] fstIdx := FFL.FirstOrder.Defined.to_definable ⟨fstIdx_defined.df⟩
  have : ℒₒᵣ-function₁[V] sndIdx := FFL.FirstOrder.Defined.to_definable ⟨sndIdx_defined.df⟩
  unfold step guardAll guardEx
  dsimp only
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := K.atom)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := sndIdx); infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := sndIdx); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := deny)
    apply DefinableFunction₃.comp (F := K.atom)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := sndIdx); infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := sndIdx); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := qqAnd)
    · apply DefinableFunction₃.comp (F := lookup)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := sndIdx); infer_instance
      infer_instance
    apply DefinableFunction₃.comp (F := lookup)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := sndIdx); infer_instance
    infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := qqOr)
    · apply DefinableFunction₃.comp (F := lookup)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := sndIdx); infer_instance
      infer_instance
    apply DefinableFunction₃.comp (F := lookup)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := sndIdx); infer_instance
    infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := qqAll)
    apply DefinableFunction₂.comp (F := qqOr)
    · apply DefinableFunction₁.comp (F := deny)
      apply DefinableFunction₁.comp (F := K.good)
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₃.comp (F := lookup)
    · infer_instance
    · apply DefinableFunction₁.comp (F := sndIdx); infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₁.comp (F := qqExs)
  apply DefinableFunction₂.comp (F := qqAnd)
  · apply DefinableFunction₁.comp (F := K.good)
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₃.comp (F := lookup)
  · infer_instance
  · apply DefinableFunction₁.comp (F := sndIdx); infer_instance
  apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance

@[simp] theorem step_rel (T k r v n : V) :
    K.step T (qqRel k r v) n = K.atom n r v := by
  simp [step,mux,qqRel,fstIdx,sndIdx]

@[simp] theorem step_nrel (T k r v n : V) :
    K.step T (qqNRel k r v) n = deny (K.atom n r v) := by
  simp [step,mux,qqNRel,fstIdx,sndIdx]

@[simp] theorem step_top (T n : V) : K.step T qqVerum n = qqVerum := by
  norm_num [step,mux,qqVerum,fstIdx,sndIdx]

@[simp] theorem step_bot (T n : V) : K.step T qqFalsum n = qqFalsum := by
  norm_num [step,mux,qqFalsum,fstIdx,sndIdx]

@[simp] theorem step_and (T u v n : V) :
    K.step T (qqAnd u v) n = qqAnd (lookup T u n) (lookup T v n) := by
  norm_num [step,mux,qqAnd,fstIdx,sndIdx]

@[simp] theorem step_or (T u v n : V) :
    K.step T (qqOr u v) n = qqOr (lookup T u n) (lookup T v n) := by
  norm_num [step,mux,qqOr,fstIdx,sndIdx]

@[simp] theorem step_all (T u n : V) :
    K.step T (qqAll u) n = K.guardAll n (lookup T u (n+1)) := by
  norm_num [step,mux,qqAll,fstIdx,sndIdx]

@[simp] theorem step_ex (T u n : V) :
    K.step T (qqExs u) n = K.guardEx n (lookup T u (n+1)) := by
  norm_num [step,mux,qqExs,fstIdx,sndIdx]

end TemplateOps

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
