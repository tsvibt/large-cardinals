module

public import Cardinals.Triples.SavedMatrix

/-!
# An existential program using the signed binder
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

namespace Common
open Signs
variable (D : Trial V)

def anyInput {s g e : V} {t' : Valid false g e s} {b : Labels s}
    (L : Slots t' b) (r : V) : RankTest L r where
  holds _ _ := (0 : V) = 0
  defined := by apply DefinableRel.comp (P := Eq) <;> infer_instance
  image _ _ _ _ _ _ := rfl
  grow _ _ _ _ _ := rfl

def atom (N : V → Prop) (dn : ℒₒᵣ-predicate N)
    (law : ∀ (X Y : Labels (carrier D.w)) (a : V), (body D).valid X a →
      ∀ j : Action D.t (point D.t D.B D.H), D.t.table.le (j.fn X) Y → Y ≠ D.t.table.e →
        (N ((body D).push j X Y a) ↔ N a)) : RankTest (body D) (1+1) where
  holds _ a := N a
  defined := by apply DefinablePred.comp (P := N); infer_instance
  image _ dst ha f send hit := (law _ _ _ ha f (send 0 zero_le).1 dst.start).mpr hit
  grow _ dst ha rise hit :=
    (law _ _ _ ha (.unit D.t (point D.t D.B D.H)) (by simpa using rise.mono zero_le) dst.start).mpr hit

def tests : Signs (body D) (1+1) :=
  ⟨atom D (matrix D) (matrix_def D) (fun _ _ _ ha j le vy => stable D ha j le vy),
   atom D (fun a => ¬matrix D a) (Definable.not (matrix_def D))
    (fun _ _ _ ha j le vy => not_congr (stable D ha j le vy))⟩

abbrev guardW := anyInput (body D) (1+1)

theorem room : (1+1+1+1 : V) < D.h := by
  rw [show (1+1+1+1 : V) = 4 by norm_num]
  exact (Syntax.lt4.trans (lt_add_one _)).trans_le D.high

def job : Job V where
  D := D
  F := D.L
  r := 1+1+1+1
  ir := (lt_add_one _).le.trans (lt_add_one _).le
  rh := room D
  Y := (tests D).existential (guardW D)

theorem safe (start : Column D.t D.H D.B) :
    Safe (anyInput (env D) D.h) (job D).Y (unary 0) := by
  apply Safe.existential start (room D)
  apply Signs.literal D.two_lt
  intro _ _ _ _ _
  exact Iff.rfl

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
