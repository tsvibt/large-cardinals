module

public import Cardinals.Triples.SavedEdges

/-!
# A signed program with a slot of saved parameters
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

structure Job (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  D : Trial V
  F : Slots D.t (point D.t D.B D.H)
  r : V
  ir : 1+1 ≤ r
  rh : r < D.h
  Y : Signs (F.prod D.K) r

namespace Job
variable (P : Job V)

abbrev R := Plan.priorOrder P.D.t 5 P.D.B P.D.H P.D.hb (plain V) P.D.h
abbrev low := Plan.lowInputs P.D.t 5 P.D.B P.D.H P.D.hb (plain V) P.D.h
abbrev Act := Action P.D.t (point P.D.t P.D.B P.D.H)

def represents (f _u z : V) :=
  Allowed P.D.t (point P.D.t P.D.B P.D.H) (π₁ z) (π₂ z) ∧ code P.D.w (π₁ z) (π₂ z) = f

theorem rep_def : ℒₒᵣ-relation₃ P.represents := by
  unfold represents
  apply Definable.and
  · apply DefinableRel.comp (P := Allowed P.D.t (point P.D.t P.D.B P.D.H))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₃.comp (F := code)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def word (f : V) := ArithmeticRecord.pick (P.represents f 0)

theorem word_def : ℒₒᵣ-function₁ P.word := by
  have d := ArithmeticRecord.pick_def _ P.rep_def
  apply DefinableFunction₂.comp (F := fun a b => ArithmeticRecord.pick (P.represents a b)) <;> infer_instance

theorem using_word (j : P.Act) {X Y : Labels (carrier P.D.w)}
    (good : P.F.valid X q) (le : P.D.t.table.le (j.fn X) Y) (vis : Y ≠ P.D.t.table.e) :
    let u := P.word (code P.D.w j.length j.code)
    P.F.send (π₁ u) (π₂ u) X Y q = P.F.push j X Y q := by
  let f := code P.D.w j.length j.code
  have := P.rep_def
  have ar : ℒₒᵣ-predicate (P.represents f 0) := by
    apply DefinableRel₃.comp (P := P.represents) <;> infer_instance
  have ex : ∃ z, P.represents f 0 z :=
    ⟨⟪j.length,j.code⟫,by simp only [represents,pi₁_pair,pi₂_pair,f,and_true]; exact j.allowed⟩
  have got : P.represents f 0 (P.word f) := (ArithmeticRecord.picked ar ex).1
  let d : P.Act := ⟨_,_,got.1⟩
  have eq : j.fn = d.fn := by
    funext x
    apply Subtype.ext
    rw [← eval_action j x,← eval_action d x]
    exact congrArg (fun a : V => zget a x.val) got.2.symm
  let one := Action.unit P.D.t (point P.D.t P.D.B P.D.H)
  have law : j.fn = one.fn ∘ d.fn := by rw [Action.unit_fn,eq]; rfl
  have small : P.D.t.table.le (d.fn X) Y := by rwa [← eq]
  have m := P.F.compose d one j X Y Y q law good small vis
    (by rw [Action.unit_apply]; exact P.D.t.table.le_refl _) vis
  exact (P.F.extend_tied (P.F.push_valid d good small vis) (P.D.t.table.tie_refl _) vis).symm.trans m

end Job

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
