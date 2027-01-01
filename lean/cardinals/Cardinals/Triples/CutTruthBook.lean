module

public import Cardinals.Triples.CutTruthReject

/-!
# Combining finitely many test families in one arithmetic language
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

/-- An environment is a right-nested list of names. Its tail at length
zero is ignored. All name indices and numerical values belong to M. -/
def values : ℕ → M → M → M
  | 0, _, _ => 0
  | n+1, a, e => ⟪zget a (π₁ e),values n a (π₂ e)⟫

@[simp] theorem values_cons (d : ℕ) (a i e : M) :
    values (d+1) a ⟪i,e⟫ = ⟪zget a i,values d a e⟫ := by simp [values]

theorem values_def (d : ℕ) : ℒₒᵣ-function₂[M] (values d) := by
  induction d with
  | zero => simp only [values]; infer_instance
  | succ d ih =>
    simp only [values]
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := zget)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₂.comp (F := values d)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance

theorem values_local (d : ℕ) (old : ∀ i ≤ e, zget b i = zget a i) :
    values d b e = values d a e := by
  induction d generalizing e with
  | zero => rfl
  | succ d ih =>
    simp only [values,old _ (pi₁_le_self e),ih (e := π₂ e)
      (fun i hi => old _ (hi.trans (pi₂_le_self e)))]

structure Row (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  test : Test M
  depth : ℕ

def readRow (f : M → Row M) (w S a p : M) :=
  (f (π₁ p)).test.eval w S (values (f (π₁ p)).depth a (π₂ p))

structure Book (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  row : M → Row M
  cap : M
  bound : ∀ i, (row i).test.rank ≤ cap
  ar : ℒₒᵣ-relation₄ (readRow row)

namespace Book

def single (P : Test M) (d : ℕ) : Book M where
  row _ := ⟨P,d⟩
  cap := P.rank
  bound _ := le_rfl
  ar := by
    have := P.ar
    have := values_def (M := M) d
    change ℒₒᵣ-relation₄[M] (fun w S a p => P.eval w S (values d a (π₂ p)))
    apply DefinableRel₃.comp (P := P.eval)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := values d)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance

variable (B C : Book M)

open Classical in
def branch (i : M) := if π₁ i = 0 then B.row (π₂ i) else C.row (π₂ i)

def addr (p : M) := ⟪π₂ (π₁ p),π₂ p⟫

theorem branch_ar : ℒₒᵣ-relation₄ (readRow (branch B C)) := by
  have := B.ar
  have := C.ar
  have ad : ℒₒᵣ-function₁[M] addr := by unfold addr; definability
  have t : ℒₒᵣ-relation₄[M] (fun w S a p =>
      (π₁ (π₁ p) = 0 ∧ readRow B.row w S a (addr p)) ∨
      (π₁ (π₁ p) ≠ 0 ∧ readRow C.row w S a (addr p))) := by
    apply Definable.or
    · apply Definable.and
      · definability
      apply DefinableRel₄.comp (P := readRow B.row)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₁.comp (F := addr); infer_instance
    apply Definable.and
    · apply Definable.not; definability
    apply DefinableRel₄.comp (P := readRow C.row)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := addr); infer_instance
  apply t.of_iff
  intro v
  by_cases h : π₁ (π₁ (v 3)) = 0 <;> simp [readRow,branch,addr,h]

def join : Book M where
  row := branch B C
  cap := B.cap+C.cap
  bound i := by
    unfold branch
    split
    · exact (B.bound _).trans le_self_add
    exact (C.bound _).trans le_add_self
  ar := branch_ar B C

def Has (P : Test M) (d : ℕ) := ∃ i, B.row i = ⟨P,d⟩

theorem has_single (P : Test M) (d : ℕ) : (single P d).Has P d := ⟨0,rfl⟩

theorem from_left {P : Test M} {d : ℕ} (h : B.Has P d) : (B.join C).Has P d := by
  obtain ⟨i,hi⟩ := h
  exact ⟨⟪0,i⟫,by simp [join,branch,hi]⟩

theorem from_right {P : Test M} {d : ℕ} (h : C.Has P d) : (B.join C).Has P d := by
  obtain ⟨i,hi⟩ := h
  exact ⟨⟪1,i⟫,by simp [join,branch,hi]⟩

end Book

end Cardinals.Triples.Selection.CutTruth
end
