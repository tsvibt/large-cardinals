module

public import Cardinals.Triples.ArithLiteral
public import Cardinals.Triples.RecordEndpoint

/-!
# Canonical cuts of arbitrary internal height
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
namespace Wide

def Basic (w h p : V) := π₁ p ∈ carrier w ∧ Clean w h (π₂ p)

instance basic_def (h : V) : ℒₒᵣ-relation[V] (Basic · h ·) := by
  unfold Basic
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply DefinableRel₃.comp (P := Clean)
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def Target (t : Valid false (graph w) (unit w) (carrier w)) (h : V) (f p q : V) :=
  Basic w h q ∧ level w (zget f (π₁ p)) (π₁ q) ∧
    ∀ i ≤ h, level w (zget f (atPos t p i)) (atPos t q i)

instance target_def (t : Valid false (graph w) (unit w) (carrier w)) (h : V) :
    ℒₒᵣ-relation₃ (Target t h) := by
  unfold Target
  apply Definable.and
  · apply DefinableRel.comp (P := (Basic · h ·)) <;> infer_instance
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

def move (t : Valid false (graph w) (unit w) (carrier w)) (h : V) (f p : V) := ArithmeticRecord.pick (Target t h f p)

instance move_def (t : Valid false (graph w) (unit w) (carrier w)) (h : V) :
    ℒₒᵣ-function₂ (move t h) := ArithmeticRecord.pick_def _ (target_def t h)

def ReadyAt (t : Valid false (graph w) (unit w) (carrier w)) (h : V) (x p : V) :=
  x ∈ carrier w ∧ Basic w h p ∧ ¬leq w (π₁ p) (base w) ∧
    ¬leq w (atPos t p 0) (π₁ p) ∧ ¬leq w x (atPos t p h)

instance ready_def (t : Valid false (graph w) (unit w) (carrier w)) (h : V) :
    ℒₒᵣ-relation (ReadyAt t h) := by
  unfold ReadyAt
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (Basic · h ·)) <;> infer_instance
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

def Ok (t : Valid false (graph w) (unit w) (carrier w)) (h : V) (x p : V) :=
  ReadyAt t h x p ∧ move t h (code w 0 0) p = p

instance ok_def (t : Valid false (graph w) (unit w) (carrier w)) (h : V) :
    ℒₒᵣ-relation (Ok t h) := by
  unfold Ok
  apply Definable.and
  · exact ready_def t h
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := move t h) <;> infer_instance
  infer_instance

end Wide
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
