module

public import Cardinals.Triples.HistoryTrial

/-!
# Moving numerals and records directly to any later stage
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
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

variable {s C J I P Q E G R L Y' : V}

def usable (S a : V) := A.L.valid (point A.t S 0) a ∧ A.E.holds S a

theorem usable_def : ℒₒᵣ-relation (usable A) := by
  have dl := A.L.defined
  have de := A.E.defined
  unfold usable
  apply Definable.and
  · apply DefinableRel.comp (P := A.L.valid)
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  apply DefinableRel.comp (P := A.E.holds) <;> infer_instance

theorem send_number (edge : Edge A.t A.h T S) (num : A.Number T k u) :
    A.Number S k (passLabel A T S u) := by
  have le := A.t.table.le_of_lt (edge.sep zero_le zero_le)
  exact Common.transport A num (.unit A.t (point A.t A.B A.H))
    (by simpa using le) edge.target.start

theorem send_usable (av : Available A.t A.H A.h A.B T) (edge : Edge A.t A.h T S)
    (good : usable A T u) : usable A S (passLabel A T S u) :=
  ⟨A.L.extend_valid good.1 (A.t.table.le_of_lt (edge.sep zero_le zero_le)) edge.target.start,
    A.E.pass edge A.high av.start good.1 good.2⟩

theorem input_edge (seqData : Serial A N s m l D b T x r d) (hi : i ≤ m) :
    Edge A.t A.h T (pastAt A.h x i) :=
  origin A seqData.path (inside A.h l hi) seqData.into

theorem reuse_edge (seqData : Serial A N s m l D b T x r d) (hj : j < i) (hi : i ≤ m) :
    Edge A.t A.h (putAt A.h x j) (pastAt A.h x i) :=
  seqData.path.2 _ _ (earlier A.h hj) (inside A.h l hi)

theorem room_after (seqData : Serial A N s m l D b T x r d) :
    ∃ Z, Chain A.t A.h (cost A.h+1+l) (pastAt A.h x m) Z :=
  ⟨_,portion A seqData.path (i := tick A.h m) (k := cost A.h+1+l) le_rfl⟩

theorem read_record (seqData : Serial A N s m l D b T x r d) (hi : i < m)
    (ok : allowedCode N c n) (ready : readyAt A D (pastAt A.h x i) n q) :
    RecordsBits A b c n (putAt A.h x i) (pastAt A.h x (i+1))
      (moveOld A D (pastAt A.h x i) (putAt A.h x i) n q) (zget (zget r i) ⟪c,n,q⟫) := by
  have st := seqData.stage i hi
  obtain ⟨Z,tail⟩ := st.2.2.2.2.2.2.1
  exact seqData.records i hi c n ok.1 ok.2 q ready.1 ready.2 _ Z st.2.2.2.2.2.1 tail

theorem old_record (seqData : Serial A N s m l D b T x r d) (hj : j < i) (hi : i ≤ m)
    (ok : allowedCode N c n) (ready : readyAt A D (pastAt A.h x j) n q) :
    usable A (pastAt A.h x i)
      (passLabel A (putAt A.h x j) (pastAt A.h x i) (zget (zget r j) ⟪c,n,q⟫)) := by
  have lt := hj.trans_le hi
  have recT := read_record A seqData lt ok ready
  exact send_usable A (seqData.stage j lt).2.2.1 (reuse_edge A seqData hj hi) ⟨recT.1,recT.2.1⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
