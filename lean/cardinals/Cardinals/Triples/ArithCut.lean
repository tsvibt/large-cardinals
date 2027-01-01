module

public import Cardinals.Triples.ArithLeast

/-!
# A boundary and a six-coordinate spine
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

def Basic (w p : V) := π₁ p ∈ carrier w ∧ Clean w 5 (π₂ p)

instance basic_def : ℒₒᵣ-relation[V] Basic := by
  unfold Basic
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply DefinableRel₃.comp (P := Clean)
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def atPos (t : Valid false (graph w) (unit w) (carrier w)) (p i : V) := coord t (π₂ p) i

instance atPos_def (t : Valid false (graph w) (unit w) (carrier w)) :
    ℒₒᵣ-function₂ (atPos t) := by
  unfold atPos
  apply DefinableFunction₂.comp (F := coord t)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def Target (t : Valid false (graph w) (unit w) (carrier w)) (f p q : V) :=
  Basic w q ∧ level w (zget f (π₁ p)) (π₁ q) ∧
    ∀ i ≤ 5, level w (zget f (atPos t p i)) (atPos t q i)

instance target_def (t : Valid false (graph w) (unit w) (carrier w)) :
    ℒₒᵣ-relation₃ (Target t) := by
  unfold Target
  apply Definable.and
  · apply DefinableRel.comp (P := Basic) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := atPos t) <;> infer_instance
  apply DefinableFunction₂.comp (F := atPos t) <;> infer_instance

def move (t : Valid false (graph w) (unit w) (carrier w)) (f p : V) := pick (Target t f p)

instance move_def (t : Valid false (graph w) (unit w) (carrier w)) :
    ℒₒᵣ-function₂ (move t) := pick_def _ (target_def t)

def ReadyAt (t : Valid false (graph w) (unit w) (carrier w)) (x p : V) :=
  x ∈ carrier w ∧ Basic w p ∧ ¬leq w (π₁ p) (base w) ∧
    ¬leq w (atPos t p 0) (π₁ p) ∧ ¬leq w x (atPos t p 5)

instance ready_def (t : Valid false (graph w) (unit w) (carrier w)) :
    ℒₒᵣ-relation (ReadyAt t) := by
  unfold ReadyAt
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Basic) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₂.comp (F := atPos t) <;> infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := atPos t) <;> infer_instance

def Ok (t : Valid false (graph w) (unit w) (carrier w)) (x p : V) :=
  ReadyAt t x p ∧ move t (code w 0 0) p = p

instance ok_def (t : Valid false (graph w) (unit w) (carrier w)) :
    ℒₒᵣ-relation (Ok t) := by
  unfold Ok
  apply Definable.and
  · exact ready_def t
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := move t) <;> infer_instance
  infer_instance

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
