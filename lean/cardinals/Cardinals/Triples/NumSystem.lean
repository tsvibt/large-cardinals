module

public import Cardinals.Triples.NumCases
public import Cardinals.Triples.WireBST

/-!
# Selected arithmetic and the good numerical row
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V}

def Omission (E : V → V → Prop) := ∀ b, Cuts E (fun i => ¬Member E i b)

theorem omission_available : AvailableCuts (V := V) Omission := by
  unfold Omission
  apply cut1
  apply Written.negative
  apply Written.mem

structure System (P : V → Prop) (a : V) : Prop where
  world : World (interp P 1)
  arithmetic : ℒₒᵣ-relation₃ (interp P)
  row : ∀ i, interp P 1 i a ↔ Tagged P i ∧ Good (interp P 1) i
  empty : ∀ i, ¬interp P 1 i 0
  zero : Tagged P 0
  serial : ∀ {x y}, Hop P y x → Tagged P y
  previous : ∀ {i x}, Tagged P x → interp P 1 i x → HasPrev P x
  step : ∀ {x y}, Hop P y x → interp P 1 x y ∧
    (∀ i, interp P 1 i x → interp P 1 i y) ∧
    ∀ i, interp P 1 i y → ¬interp P 1 i x → Twins (interp P 1) i x
  omitMem : Omission (interp P 1)

theorem system_of_data (d : WireData P M s) (sat : Compositional M P)
    (w : World (interp P 1)) (bd : prevCode+(0+1+1) ≤ M)
    (cut : Omission (interp P 1)) : ∃ a, System P a := by
  obtain ⟨m,b,D,C,root,real⟩ := d.trials
  obtain ⟨a,ha⟩ := d.filter (s+1+1+1)
  refine ⟨a,w,sat.relations,fun i => ?_,real.bottom root d.room,
    real.wired_zero root sat d.bound,fun h => real.wired_serial sat d.room d.bound h,
    fun hn hi => real.previous sat d.room bd hn hi,fun h => real.wired_ordinal d.room h,cut⟩
  rw [ha,d.row]

namespace System

variable (A : System P a)
include A

theorem good : Good (interp P 1) a :=
  good_of_down fun i hi => ((A.row i).mp hi).2

theorem base : interp P 1 0 a :=
  (A.row 0).mpr ⟨A.zero,good_of_down fun j hj => (A.empty j hj).elim⟩

theorem advance (hx : interp P 1 x a) (h : Hop P y x) : interp P 1 y a := by
  have gx := ((A.row x).mp hx).2
  refine (A.row y).mpr ⟨A.serial h,good_of_down ?_⟩
  intro i hi
  by_cases ix : interp P 1 i x
  · exact A.world.down gx ix
  exact A.world.respects gx (A.world.twins ((A.step h).2.2 i hi ix)).symm

theorem successor (h : Hop P y x) (i : V) :
    Member (interp P 1) i y ↔ Related (interp P 1) i x ∨ Member (interp P 1) i x := by
  obtain ⟨xy,sub,rest⟩ := A.step h
  constructor
  · rintro ⟨j,hj,ij⟩
    by_cases jx : interp P 1 j x
    · exact .inr ⟨j,jx,ij⟩
    exact .inl (A.world.trans ij (A.world.twins (rest j hj jx)))
  rintro (ix|⟨j,jx,ij⟩)
  · exact ⟨x,xy,ix⟩
  exact ⟨j,sub j jx,ij⟩

end System

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
