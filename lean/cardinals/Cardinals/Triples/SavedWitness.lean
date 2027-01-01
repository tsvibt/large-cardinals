module

public import Cardinals.Triples.SavedModel

/-!
# A visible common witness forces the positive sign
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

theorem found (ha : (env D).valid (point D.t T 0) a)
    (hz : D.L.valid (point D.t T 0) z) (hitting : matrix D ⟪a,z⟫) :
    (job D).Y.pos.holds T a := by
  let test := Premises.bind ((guardW D).both (tests D).pos)
  change ¬(Premises.unbound test.command).Failure T a
  rintro ⟨j,U,_,col,send,no⟩
  let X := point D.t T 0
  let Y := point D.t U 0
  have le : D.t.table.le (j.fn X) Y := (send 0 zero_le).1
  have hv := (env D).push_valid j ha le col.start
  have hw := D.L.push_valid j hz le col.start
  have ok := ((env D).prod_valid D.L X _ _).mpr ⟨ha,hz⟩
  have hit := (stable D ok j le col.start).mpr hitting
  change matrix D (((env D).prod D.L).push j X Y ⟪a,z⟫) at hit
  rw [Slots.prod_push] at hit
  exact test.deny (col.truncate (lt_add_one _).le) hv no _ ⟨hw,rfl,hit⟩

theorem yes (a0 : D.Number T k q) (a1 : D.Number T m u) (a2 : D.Number T n v)
    (a3 : D.Number T b z) (hitting : commonValue D.rel k m n b) :
    (job D).Y.pos.holds T ⟪q,u,v⟫ :=
  found D (input D a0 a1 a2) a3.1 ((numerical D a0 a1 a2 a3).mpr hitting)

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
