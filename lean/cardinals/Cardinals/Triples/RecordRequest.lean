module

public import Cardinals.Triples.RecordInputs
public import Cardinals.Triples.SignRecords

/-!
# Reading a saved past through the guarded matrix

The data equation below is on the unflagged observation table.
It asks for the same saved edge and parameters for both signs and
for all future arguments. The context C can be the context of any
safe signed program.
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = LabelsPA.base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)
open Signs
variable {F : Slots t (point t B H)} {m T W O D q : V}

def RawAt (X a z i : V) :=
  ⟪i,query (t := t) X z⟫ ∈ data (M.template (coord t X 0) a)

def Writes (Y : Signs (F.prod (Cell.pairs t k B H hb d h)) r) (T a O D q : V) :=
  ∀ X, Column t (1+1) X → t.table.le (point t T 0) (point t X 0) →
    let b := M.dom.extend (point t T 0) (point t X 0) a
    ∀ z, (Cell.pairs t k B H hb d h).valid (point t X 0) z →
      ¬Outside w (M.template (coord t X 0) b) z →
      (M.RawAt X b z 2 ↔ OnePair.Read (priorOrder t k B H hb d h)
        (lowInputs t k B H hb d h) Y.neg (M.start a) O D q X z) ∧
      (M.RawAt X b z 3 ↔ OnePair.Read (priorOrder t k B H hb d h)
        (lowInputs t k B H hb d h) Y.pos (M.start a) O D q X z)

structure Request (F : Slots t (point t B H)) (r m : V) where
  current : Current M.dom F
  past : RankTest M.dom h
  params : RankTest F r
  Y : Signs (F.prod (Cell.pairs t k B H hb d h)) r
  C : RankTest (F.prod (Cell.pairs t k B H hb d h)) h
  ir : 1+1 ≤ r
  rh : r < h
  originColumn : Column t H B
  safe : Safe C Y m
  context : ∀ ⦃X q z⦄, Available t H h B X → F.valid (point t X 0) q → params.holds X q →
    (Cell.pairs t k B H hb d h).valid (point t X 0) z →
    (lowInputs t k B H hb d h).holds X z → C.holds X ⟪q,z⟫
  inc : Y.Increasing (OnePair.right F (priorOrder t k B H hb d h))
  eligible : M.EligiblePast past
  saved : ∀ ⦃T a⦄, Column t h T → M.dom.valid (point t T 0) a → past.holds T a →
    ∃ O D q, Available t H h B O ∧ Edge t h O D ∧ Edge t h D T ∧
      t.table.le (M.start a) (point t O 0) ∧ F.valid (point t O 0) q ∧
      current.get (coord t T 0) a = F.extend (point t O 0) (point t T 0) q ∧
      params.holds T (current.get (coord t T 0) a) ∧ M.Writes Y T a O D q

theorem raw_at (cert : M.Ready) (col : Column t (1+1) T)
    (ok : M.dom.valid (point t T 0) a)
    (hz : (Cell.pairs t k B H hb d h).valid (point t T 0) z)
    (gate : M.guard.holds T ⟪a,z⟫) :
    ¬Outside w (M.template (coord t T 0) a) z ∧
      (M.pos.holds T ⟪a,z⟫ ↔ M.RawAt T a z 2) ∧
      (M.neg.holds T ⟪a,z⟫ ↔ M.RawAt T a z 3) := by
  obtain ⟨guard,pos,neg⟩ := cert.meaning.literal T a z col ok hz
  have low := (guard.mp gate).1
  refine ⟨low,pos.trans ?_,neg.trans ?_⟩ <;> simp [Answer,query,RawAt,low]

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
