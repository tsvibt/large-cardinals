module

public import Cardinals.Triples.PowerHeader
public import Cardinals.Triples.RetainLedger
public import Cardinals.Triples.NamedRange

/-!
# Install a durable formula at an earlier position
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable (A : Trial V)
theorem fixed_install (bank : Ordered A N D b) (start : Column A.t A.H A.B)
    (av : Available A.t A.H A.h A.B T) (ha : usable A T a) (pos : ¬leq A.w (π₁ a) (base A.w))
    (B₀ : Labels (carrier A.w)) (large : A.t.table.lt (point A.t A.B A.H) B₀)
    (below : ¬leq A.w (boundary a) B₀)
    (one : Edge A.t A.h T Y) (two : Edge A.t A.h Y S)
    (front : Chain A.t A.h (frontSize A.h) S U)
    (ok : allowedCode N c n) (input : readyAt A D T n q) :
    ∃ z, Kept A D b c n U (moveOld A D T U n q) z ∧
      level A.w B₀ (boundary z) ∧ level A.w (π₁ a) (π₁ z) ∧
      ¬leq A.w (coord A.t U 0) (π₁ z) := by
  have step := (one.trans two).trans front.edge
  have fit : Fit b c (n+1+1) := ok.1.trans bank.1.2.1.ge
  obtain ⟨ri,six,high,cheap⟩ := budget A bank fit ok.2
  obtain ⟨⟨Vf,out,safe⟩,_⟩ := bank.1.2.2.2.2.2.2 c _ ok.1 ok.2
  have up := (iff_pair out).mp (bank.2 c _ fit ok.2)
  let G := program A start (safe.weaken cheap.le) up ri six high
  obtain ⟨z,placed,cut,top⟩ := (task A Vf ri six high).obtain_earlier G av B₀ large ha pos below
    one two input.1 input.2 front
  have valid := (par A D n).extend_valid input.1 (A.t.table.le_of_lt (step.sep zero_le zero_le))
    front.target.start
  have src : Sourced A D b c n U (moveOld A D T U n q) z := ⟨_,Vf,ri,six,high,out,placed⟩
  have full := (qual A D n).pass step A.high av.start input.1 input.2
  have law := durable A (av.next step) valid src
  refine ⟨z,⟨⟨valid,full⟩,⟨placed.1.1,placed.1.2.1⟩,law⟩,cut,top,?_⟩
  intro bad
  let X := point A.t U 0
  let Z := point A.t T 5
  have ge : leq A.w X (π₁ a) :=
    (A.t.2.2.2 _ X.property _ (top_mem A placed.1.1) _ (top_mem A ha.1)).2 bad top.2
  exact step.sep ((lt_add_one (5 : V)).le.trans A.high) zero_le
    ((A.t.rep.le X Z).mp ((A.t.2.2.2 _ X.property _ (top_mem A ha.1) _ Z.property).2
      ge (top_fifth av ha)))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
