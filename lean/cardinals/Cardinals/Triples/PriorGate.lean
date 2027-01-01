module

public import Cardinals.Triples.PriorAppend

/-!
# Separate the low input tests from the eligibility guard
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

abbrev par (D n : V) := domain A.L (width D n)
abbrev qual (D n : V) := allTest A.E (width D n)
abbrev two := Cell.eligibility A.t 5 A.B A.H A.hb (plain V) A.h
abbrev gate (D n : V) := fresh (par A D n) (twoQualified (two A) le_rfl)
abbrev low := Plan.lowInputs A.t 5 A.B A.H A.hb (plain V) A.h
abbrev ctx (D n : V) :=
  (((qual A D n).raise A.high).left A.K).both
    ((fresh (par A D n) (low A)).raise ((lt_add_one (1 : V)).le.trans A.two_lt.le))

theorem eligible_eq (col : Column A.t (5+1) S)
    (ha : A.L.valid (point A.t S 0) a) (hd : A.L.valid (point A.t S 0) d)
    (cmp : (rel A).rel (point A.t S 0) a d) :
    (two A).holds S a ↔ (two A).holds S d :=
  Cell.congruent A.t 5 (better A (col.truncate (by
    rw [show (1+1 : V) = 2 by norm_num]
    exact (((Syntax.lt2.trans Syntax.lt3).trans Syntax.lt4).trans (lt_add_one _)).le)) ha hd cmp)

theorem gate_eq (D n : V) (col : Column A.t (5+1) S)
    (ha : ((par A D n).prod A.K).valid (point A.t S 0) a)
    (hd : ((par A D n).prod A.K).valid (point A.t S 0) d)
    (e : (OnePair.right (par A D n) (pairs (rel A))).rel (point A.t S 0) a d) :
    (gate A D n).holds S a ↔ (gate A D n).holds S d :=
  and_congr (eligible_eq A col ha.2.1 hd.2.1 e.2.1) (eligible_eq A col ha.2.2 hd.2.2 e.2.2)

theorem gates (D n : V) :
    (gate A D n).Increasing (OnePair.right (par A D n) (pairs (rel A))) ∧
    (gate A D n).Increasing (OnePair.right (par A D n) (pairs (rel A))).reverse :=
  ⟨fun _ _ _ col ha hd e => (gate_eq A D n col ha hd e).mp,
    fun _ _ _ col ha hd e => (gate_eq A D n col hd ha e).mpr⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
