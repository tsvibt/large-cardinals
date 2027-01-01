module

public import Cardinals.Triples.HistoryImage

/-!
# Re-evaluate an installed formula on arbitrary new inputs after passage and action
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

/-- This predicate avoids quantifying over proof-valued action structures. -/
def sendsAt (k f U W : V) :=
  ∀ j ≤ A.h, ties false (graph A.w) (unit A.w)
    (run k (graph A.w) f (coord A.t U j)) (coord A.t W j)

theorem sends_iff (f : Action A.t (point A.t A.B A.H)) :
    sendsAt A f.length f.code U W ↔ f.Sends A.h U W := by
  constructor
  · exact fun h i hi => (A.t.rep.tied (f.fn (point A.t U i)) (point A.t W i)).mp (h i hi)
  exact fun h i hi => (A.t.rep.tied (f.fn (point A.t U i)) (point A.t W i)).mpr (h i hi)

def transferTuple (D n T W k f q : V) :=
  moved A.L (width D n) ⟪k,f,coord A.t T 0,coord A.t W 0⟫ q

def transferLabel (T W k f a : V) :=
  A.L.send k f (coord A.t T 0) (coord A.t W 0) a

def Renewable (D b c n T q a : V) :=
  ∀ U, Edge A.t A.h T U → ∀ W, Column A.t A.h W → ∀ k f,
    Allowed A.t (point A.t A.B A.H) k f → sendsAt A k f U W →
      Stable A b c n W (transferTuple A D n T W k f q) (transferLabel A T W k f a)

theorem renew (av : Available A.t A.H A.h A.B T)
    (hq : (par A D n).valid (point A.t T 0) q) (src : Sourced A D b c n T q a) :
    Renewable A D b c n T q a := by
  obtain ⟨i,Y,ri,six,high,out,placed⟩ := src
  let P := task A Y ri six high
  intro U edge W dst k f permit sent
  let j : Action A.t (point A.t A.B A.H) := ⟨k,f,permit⟩
  have go := (sends_iff A j).mp sent
  have later := P.advance_source av edge placed
  have actual := P.image_source edge.target dst j go later
  have le := A.t.table.le_of_lt (edge.sep zero_le zero_le)
  have cap := (go 0 zero_le).1
  have full := (par A D n).extend_valid hq le edge.target.start
  have good := (par A D n).push_valid j full cap dst.start
  obtain ⟨G,_⟩ := placed.2
  have dest := send_avail (av.next edge) G.start dst go
  intro Z X path tail
  have ans : RecordsBits A b c n W Z
      ((par A D n).push j (point A.t U 0) (point A.t W 0)
        ((par A D n).extend (point A.t T 0) (point A.t U 0) q))
      (A.L.push j (point A.t U 0) (point A.t W 0)
        (A.L.extend (point A.t T 0) (point A.t U 0) a)) :=
    records A out ri six high dest path tail good actual
  rw [(par A D n).push_extend j hq le edge.target.start cap dst.start,
    A.L.push_extend j (show A.L.valid (point A.t T 0) a from placed.1.1) le edge.target.start cap dst.start] at ans
  exact ans

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
