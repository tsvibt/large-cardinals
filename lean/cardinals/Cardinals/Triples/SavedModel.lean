module

public import Cardinals.Triples.SavedNumerals

/-!
# In each PA model of F one column supports all the required parameters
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

def Supports (T W n : V) :=
  Available D.t D.H D.h D.B T ∧ Chain D.t D.h (unary 0+1) T W ∧
    (Column D.t D.H D.B ∧ ∃ Z, Chain D.t D.h (unary 0+1) W Z) ∧
    (∀ m ≤ n, ∃ u, D.Number T m u) ∧
    ∀ k ≤ n, ∃ q i, D.Number T k q ∧ (job D).Deployed (unary 0) T q i

theorem install (start : Column D.t D.H D.B) (av : Available D.t D.H D.h D.B X)
    (early : Edge D.t D.h X O) (od : Edge D.t D.h O A) (dt : Edge D.t D.h A S)
    (seen : Present D.t D.H D.B (coord D.t O 0) n)
    (front : Chain D.t D.h (unary 0+1+1+unary 0+1+1) S T)
    (tail : Chain D.t D.h (unary 0+1) T W) (extra : Chain D.t D.h (unary 0+1) W Z) : Supports D T W n := by
  have edge := (od.trans dt).trans front.edge
  have le := D.t.table.le_of_lt (edge.sep zero_le zero_le)
  have up := Present.mono (y := point D.t O 0) (y' := point D.t T 0) seen le
  refine ⟨(av.next early).next edge,tail,⟨start,_,extra⟩,fun _ small => D.number (T := T) up small,?_⟩
  intro k small
  obtain ⟨q,hq⟩ := D.number (T := O) seen small
  obtain ⟨i,result⟩ := (job D).obtain_label (program D start) av early od dt
    (q := q) hq.1 rfl front
  have moved := transport D hq (.unit D.t (point D.t D.B D.H)) (U := T)
    (by rw [Action.unit_apply]; exact le) front.target.start
  exact ⟨_,i,moved,result⟩

theorem in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (h n : V) (high : 5+1 ≤ h) :
    ∃ (D : Trial V) (T W : V), D.rel = R ∧ D.H = h ∧ D.h = h ∧ Supports D T W n := by
  let m := unary (0 : V)
  obtain ⟨g,e,s,B,d,S,x,U,W,av,paired,seen⟩ :=
    seed_in_model model h ((m+1+1+m+1+1)+(m+1+(m+1))+1+1) n
  have pack : ∃ w : V, graph w = g ∧ unit w = e ∧ carrier w = s ∧ base w = zget B h := by
    refine ⟨⟪g,e,s,zget B h,(0 : V)⟫,?_⟩
    simp [LabelsPA.graph,LabelsPA.unit,LabelsPA.carrier,LabelsPA.base]
  obtain ⟨w,rfl,rfl,rfl,eq⟩ := pack
  have hb : (point d.1 B h).val = base w := (av.edge.source.val le_rfl).trans eq.symm
  let D : Trial V := ⟨w,d.1,B,h,hb,h,high,R,ar⟩
  obtain ⟨_,_,A,_,_,_,first,into,_,tail⟩ := paired
  obtain ⟨_,one,tail⟩ := tail.split
  obtain ⟨_,two,tail⟩ := tail.split
  obtain ⟨T,front,last⟩ := tail.split_add
  obtain ⟨Y,leg,extra⟩ := last.split_add
  exact ⟨D,T,Y,rfl,rfl,rfl,install D av.edge.source (av.next first) into one two seen front leg extra⟩

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
