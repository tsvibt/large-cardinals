module

public import Cardinals.Triples.SavedWitness

/-!
# If no numerical witness exists the negative sign holds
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

theorem absent_at (a0 : D.Number U k q) (a1 : D.Number U m u) (a2 : D.Number U n v)
    (none : ¬∃ b, commonValue D.rel k m n b) (z : V) : ¬matrix D ⟪⟪q,u,v⟫,z⟫ := by
  intro hit
  simp only [matrix,Trial.truth,Cell.arithmetic,pi₁_pair,pi₂_pair,a0.2.2.2,
    a1.2.2.2,a2.2.2.2] at hit
  exact none ⟨LabelsPA.fieldAt z 5,hit.1.2.2,hit.2.1.2.2,hit.2.2.2.2⟩

theorem absent (a0 : D.Number T k q) (a1 : D.Number T m u) (a2 : D.Number T n v)
    (none : ¬∃ b, commonValue D.rel k m n b) : (job D).Y.neg.holds T ⟪q,u,v⟫ := by
  let gate := (guardW D).raise (lt_add_one (1+1)).le
  change ¬(Premises.bind (gate.both (tests D).neg.K)).Failure T ⟪q,u,v⟫
  rintro ⟨j,U,z,col,send,hz,_,deny⟩
  let X := point D.t T 0
  let Y := point D.t U 0
  have le : D.t.table.le (j.fn X) Y := (send 0 zero_le).1
  have a' := transport D a0 j (U := U) le col.start
  have u' := transport D a1 j (U := U) le col.start
  have v' := transport D a2 j (U := U) le col.start
  have ok := (env D).push_valid j (input D a0 a1 a2) le col.start
  have full := ((env D).prod_valid D.L Y _ _).mpr ⟨ok,hz⟩
  apply (tests D).neg.conflict (col.truncate (lt_add_one _).le) full deny
  change ¬matrix D ⟪(D.L.prod (D.L.prod D.L)).push j X Y ⟪q,u,v⟫,z⟫
  rw [Slots.prod_push,Slots.prod_push]
  exact absent_at D a' u' v' none z

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
