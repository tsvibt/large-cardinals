module

public import Cardinals.Triples.PriorReads

/-!
# Install the result of any in-range internal compilation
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

def frontSize (h : V) := cost h+1+1+cost h+1+1

/-- A single label is chosen before the two future paths and the query. -/
def Stable (b c n T q a : V) :=
  ∀ W Z, Chain A.t A.h (cost A.h+1) T W → Chain A.t A.h (cost A.h+1) W Z →
    RecordsBits A b c n T W q a

def OnTrial (N D b O T W : V) :=
  Ordered A N D b ∧ Available A.t A.H A.h A.B O ∧ Available A.t A.H A.h A.B T ∧
  Available A.t A.H A.h A.B W ∧ Edge A.t A.h O T ∧
  Chain A.t A.h (cost A.h+1) T W ∧ (∃ Z, Chain A.t A.h (cost A.h+1) W Z) ∧
  ∀ c n, c+(n+1+1) ≤ N → IsSemiformula ℒₛₑₜ (n+1+1) c →
    ∀ q, (par A D n).valid (point A.t O 0) q → (qual A D n).holds O q →
      ∃ a, Stable A b c n T
        ((par A D n).extend (point A.t O 0) (point A.t T 0) q) a

/-- Before internal choice we have the genuine deployed source. -/
def Sourced (D b c n T q a : V) :=
  ∃ (i : V) (Y : Signs (domain A.L (width D (n+1+1))) (rankAt b c))
    (ri : rankAt b c ≤ i) (six : 5+1 ≤ i) (high : i+1+1 < A.h),
    PairAt (compile b) b c (n+1+1) 11 12 Y ∧ (task A Y ri six high).Deployed (cost A.h) T q a

def LocatedAt (N D b : V) (cut : Labels (carrier A.w)) (U T : V) :=
  ∀ c n, c+(n+1+1) ≤ N → IsSemiformula ℒₛₑₜ (n+1+1) c →
    ∀ q, (par A D n).valid (point A.t U 0) q → (qual A D n).holds U q →
      ∃ a, Stable A b c n T ((par A D n).extend (point A.t U 0) (point A.t T 0) q) a ∧
        level A.w cut (boundary a) ∧ level A.w (coord A.t U 5) (π₁ a) ∧
        Sourced A D b c n T ((par A D n).extend (point A.t U 0) (point A.t T 0) q) a

def Located (N D b X U T : V) := LocatedAt A N D b (point A.t X 0) U T

theorem install_at (bank : Ordered A N D b) (start : Column A.t A.H A.B)
    (cutoff : Labels (carrier A.w)) (large : A.t.table.lt (point A.t A.B A.H) cutoff)
    (low : A.t.table.lt cutoff (point A.t U 0)) (past : Available A.t A.H A.h A.B U)
    (one : Edge A.t A.h U Y) (twoSteps : Edge A.t A.h Y S)
    (front : Chain A.t A.h (frontSize A.h) S T)
    (path : Chain A.t A.h (cost A.h+1) T W) (tail : Chain A.t A.h (cost A.h+1) W Z) :
    OnTrial A N D b U T W ∧ LocatedAt A N D b cutoff U T := by
  have edge := (one.trans twoSteps).trans front.edge
  have now := past.next edge
  suffices loc : LocatedAt A N D b cutoff U T by
    refine ⟨⟨bank,past,now,now.next path.edge,edge,path,⟨Z,tail⟩,?_⟩,loc⟩
    intro c n small sf q hq held
    obtain ⟨a,ans,_⟩ := loc c n small sf q hq held
    exact ⟨a,ans⟩
  intro c n small sf q hq held
  have fit : Fit b c (n+1+1) := small.trans bank.1.2.1.ge
  obtain ⟨ri,six,high,cheap⟩ := budget A bank fit sf
  obtain ⟨⟨Vf,out,safe⟩,_⟩ := bank.1.2.2.2.2.2.2 c _ small sf
  have up := (iff_pair out).mp (bank.2 c _ fit sf)
  let G := program A start (safe.weaken cheap.le) up ri six high
  obtain ⟨i,placed,cut⟩ := (task A Vf ri six high).obtain_cut_at G cutoff large low past one twoSteps
    (q := q) hq held front
  have good := (par A D n).extend_valid hq (A.t.table.le_of_lt (edge.sep zero_le zero_le))
    path.source.start
  exact ⟨i,fun _ _ nextPath future => records A out ri six high now nextPath future good placed,
    cut.1,cut.2,_,Vf,ri,six,high,out,placed⟩

theorem install_cut (bank : Ordered A N D b) (start : Column A.t A.H A.B)
    (av : Available A.t A.H A.h A.B X) (early : Edge A.t A.h X U)
    (one : Edge A.t A.h U Y) (twoSteps : Edge A.t A.h Y S)
    (front : Chain A.t A.h (frontSize A.h) S T)
    (path : Chain A.t A.h (cost A.h+1) T W) (tail : Chain A.t A.h (cost A.h+1) W Z) :
    OnTrial A N D b U T W ∧ Located A N D b X U T :=
  install_at A bank start (point A.t X 0) av.start (early.sep zero_le zero_le)
    (av.next early) one twoSteps front path tail

theorem install (bank : Ordered A N D b) (start : Column A.t A.H A.B)
    (av : Available A.t A.H A.h A.B X) (early : Edge A.t A.h X U)
    (one : Edge A.t A.h U Y) (twoSteps : Edge A.t A.h Y S)
    (front : Chain A.t A.h (frontSize A.h) S T)
    (path : Chain A.t A.h (cost A.h+1) T W) (tail : Chain A.t A.h (cost A.h+1) W Z) :
    OnTrial A N D b U T W := by
  exact (install_cut A bank start av early one twoSteps front path tail).1

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
