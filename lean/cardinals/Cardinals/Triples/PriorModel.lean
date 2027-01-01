module

public import Cardinals.Triples.PriorSupport

/-!
# One trial of F for every in-range formula, depth and parameter tuple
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

def Supported (N s D b U T W : V) :=
  OnTrial A N D b U T W ∧ (∀ k ≤ s, ∃ u, A.Number T k u) ∧
    ∀ n, ∃ q, (par A D n).valid (point A.t U 0) q ∧ (qual A D n).holds U q

def lengthFor (h l : V) := frontSize h+(cost h+1+(cost h+1+l))+1+1

/-- The cutoff and numerical support are chosen before the trial. The two
most recent assignment entries are the fresh query slots. -/
theorem reserve_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s floor : V) (spare : V → V) :
    ∃ (A : Trial V) (D b U T W Z : V), A.rel = R ∧ floor ≤ A.h ∧ Column A.t A.H A.B ∧
      Supported A N s D b U T W ∧ Chain A.t A.h (cost A.h+1+spare A.h) W Z := by
  obtain ⟨bound,make⟩ := build N
  let h := bound+1+(5+1)+floor
  have high : (5+1 : V) ≤ h := le_add_self.trans le_self_add
  have more : bound < h := (lt_add_one _).trans_le (le_self_add.trans le_self_add)
  have large : floor ≤ h := le_add_self
  obtain ⟨g,e,s0,B,d,S,x,U,Z,av,paired,seen⟩ :=
    seed_in_model model h (lengthFor h (spare h)) s
  have pack : ∃ w : V, graph w = g ∧ unit w = e ∧ carrier w = s0 ∧ base w = zget B h := by
    refine ⟨⟪g,e,s0,zget B h,(0 : V)⟫,?_⟩
    simp [LabelsPA.graph,LabelsPA.unit,LabelsPA.carrier,LabelsPA.base]
  obtain ⟨w,rfl,rfl,rfl,eq⟩ := pack
  have hb : (point d.1 B h).val = base w := (av.edge.source.val le_rfl).trans eq.symm
  let M : Trial V := ⟨w,d.1,B,h,hb,h,high,R,ar⟩
  obtain ⟨D,b,bank⟩ := make M more av.edge.source
  obtain ⟨_,_,_,_,_,_,first,into,_,tail⟩ := paired
  unfold lengthFor at tail
  obtain ⟨_,one,tail⟩ := tail.split
  obtain ⟨_,twoSteps,tail⟩ := tail.split
  obtain ⟨T,front,last⟩ := tail.split_add
  obtain ⟨W,path,extra⟩ := last.split_add
  obtain ⟨_,tailPart,_⟩ := extra.split_add
  have trial := install M bank av.edge.source (av.next first) into one twoSteps front path tailPart
  have le := d.1.table.le_of_lt (((one.trans twoSteps).trans front.edge).sep zero_le zero_le)
  have up := Present.mono (y := point d.1 U 0) (y' := point d.1 T 0) seen le
  refine ⟨M,D,b,U,T,W,Z,rfl,large,av.edge.source,?_,extra⟩
  refine ⟨trial,fun k small => M.number (T := T) up small,?_⟩
  intro n
  obtain ⟨u,hu⟩ := M.number (T := U) (m := 0) seen zero_le
  obtain ⟨q,hq,held,_⟩ := repeat_param M hu D n
  exact ⟨q,hq,held⟩

theorem in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s : V) :
    ∃ (A : Trial V) (D b U T W : V), A.rel = R ∧ Supported A N s D b U T W := by
  obtain ⟨M,D,b,U,T,W,_,eq,_,_,ok,_⟩ := reserve_in_model model R ar N s 0 (fun _ => 0)
  exact ⟨M,D,b,U,T,W,eq,ok⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
