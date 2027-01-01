module

public import Cardinals.Triples.RetainSource

/-!
# An arithmetic condition on the current tuple and record label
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

abbrev Word := Action A.t (point A.t A.B A.H)

def landsAt (k f T W : V) :=
  (∀ j < A.h, ties false (graph A.w) (unit A.w)
    (run k (graph A.w) f (coord A.t T j)) (coord A.t W j)) ∧
  cmp false (graph A.w) (unit A.w)
    (run k (graph A.w) f (coord A.t T A.h)) (coord A.t W A.h)

theorem lands_iff (g : Word A) :
    landsAt A g.length g.code T W ↔ Landing g A.h T W := by
  constructor
  · rintro ⟨lo,cap⟩
    exact ⟨fun i hi => (A.t.rep.tied (g.fn (point A.t T i)) (point A.t W i)).mp (lo i hi),
      (A.t.rep.le (g.fn (point A.t T A.h)) (point A.t W A.h)).mp cap⟩
  intro go
  exact ⟨fun i hi => (A.t.rep.tied (g.fn (point A.t T i)) (point A.t W i)).mpr (go.earlier i hi),
    (A.t.rep.le (g.fn (point A.t T A.h)) (point A.t W A.h)).mpr go.last⟩

theorem land_available (av : Available A.t A.H A.h A.B T)
    (start : Column A.t A.H A.B) (dst : Column A.t A.h W)
    {g : Word A} (go : Landing g A.h T W) : Available A.t A.H A.h A.B W := by
  obtain ⟨U,mid,sent,up⟩ := go.factor av.edge.target dst
  have there := send_avail av start mid sent
  have pos : 0 < A.h := (lt_of_le_of_lt zero_le (lt_add_one (5 : V))).trans_le A.high
  exact ⟨av.height,A.t.table.lt_of_lt_of_le there.start (up.mono zero_le),
    raise_edge there.edge dst up pos⟩

/-- No past column or saved header occurs in this condition. -/
def Durable (D b c n T q a : V) :=
  ∀ W, Column A.t A.h W → ∀ k f,
    Allowed A.t (point A.t A.B A.H) k f → landsAt A k f T W →
      Stable A b c n W (transferTuple A D n T W k f q) (transferLabel A T W k f a)

theorem durable (av : Available A.t A.H A.h A.B T)
    (hq : (par A D n).valid (point A.t T 0) q) (src : Sourced A D b c n T q a) :
    Durable A D b c n T q a := by
  obtain ⟨i,Y,ri,six,high,out,placed⟩ := src
  let P := task A Y ri six high
  intro W dst k f permit sent
  let g : Word A := ⟨k,f,permit⟩
  have go := (lands_iff A g).mp sent
  have actual := P.land_source av.edge.target dst g go placed
  have valid := (par A D n).push_valid g hq (go.bound zero_le) dst.start
  obtain ⟨G,_⟩ := placed.2
  have dest := land_available A av G.start dst go
  intro Z X path tail
  exact records A out ri six high dest path tail valid actual

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
