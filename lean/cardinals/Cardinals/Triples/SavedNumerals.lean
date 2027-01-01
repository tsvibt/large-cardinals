module

public import Cardinals.Triples.SavedProgram

/-!
# The parameter and query arguments keep their numerical values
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

theorem transport (num : D.Number T n u) (j : Action D.t (point D.t D.B D.H))
    (le : D.t.table.le (j.fn (point D.t T 0)) (point D.t U 0))
    (vis : point D.t U 0 ≠ D.t.table.e) :
    D.Number U n (D.L.push j (point D.t T 0) (point D.t U 0) u) := by
  let d := Cell.policy D.t 5 D.B D.H D.hb (plain V) D.h
  have old : Ground.CodeAt D.t D.H D.B d (point D.t T 0) n u := ⟨num.1,num.2.2⟩
  have new := Ground.push_number D.t D.hb D.H D.B d j old le vis
  exact ⟨new.1,Cell.automatic D.t 5 D.B D.H D.hb (plain V) D.h (S := U) new.1 new.2.1,new.2⟩

theorem input (a0 : D.Number T k q) (a1 : D.Number T m u) (a2 : D.Number T n v) :
    (env D).valid (point D.t T 0) ⟪q,u,v⟫ :=
  (D.L.prod_valid D.K _ _ _).mpr ⟨a0.1,(D.L.prod_valid D.L _ _ _).mpr ⟨a1.1,a2.1⟩⟩

def commonValue (R : V → V → Prop) (k m n b : V) := R k b ∧ R m b ∧ R n b

theorem numerical (a0 : D.Number T k q) (a1 : D.Number T m u) (a2 : D.Number T n v)
    (a3 : D.Number T b z) : matrix D ⟪⟪q,u,v⟫,z⟫ ↔ commonValue D.rel k m n b := by
  simp only [matrix,Trial.truth,Cell.arithmetic,pi₁_pair,pi₂_pair,a0.2.2.1,a1.2.2.1,
    a2.2.2.1,a3.2.2.1,a0.2.2.2,a1.2.2.2,a2.2.2.2,a3.2.2.2,true_and,commonValue]

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
