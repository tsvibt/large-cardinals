module

public import Cardinals.Triples.WireOrdinal

/-!
# The row of numbers for the tagged atom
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

variable {A : Trial V} {F₀ : Page V} {P : V → Prop} {C : Condition V m s}
    {ar : ℒₒᵣ-relation[V] Wire.rel}

theorem Realized.wired_row (pos : 0 < s)
    (real : Realized Wire.rel ar N D (save C hopCode (trivialArgs pos)) P)
    (root : Rooted C) (room : probesFit N) (sat : Compositional N P)
    (bd : hopCode+(0+1+1) ≤ N) (x : V) :
    interp P 1 x s ↔ Tagged P x := by
  have aux (y : V) : (interp P 1 x s → Tagged P x) ∧ (Hop P y x → interp P 1 x s) := by
    let l := x+1+(y+1)
    let r := s+1+l
    have hx : x < r := (lt_add_one _).trans_le (le_self_add.trans le_add_self)
    have hy : y < r := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
    have hs : s < r := (lt_add_one s).trans_le le_self_add
    obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real l 0 0
    have view : Seen P N r D b F₀ := eq
    have ent : Entry M D m hopCode (trivialArgs pos) F₀ := run.seen.2.2
    have zero := root M D b F₀ run.seen.2.1
    obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
    obtain ⟨U,first,second⟩ := front.split_add
    have law := ledger_read M run.ledger (lt_add_one m) first second
    rw [ent.formula,ent.depth,ent.out] at law
    have ok := (run.ledger m (lt_add_one m)).1
    rw [ent.depth] at ok
    have al : Aligned D 0 0 F₀.names (tupleOf F₀.entries m) := ⟨ok.1.1,ent.params⟩
    have read := view.record run room law first zero hx hs ⟨bd,hop_code_form⟩
      (zero_below (pos.trans hs)) al
    rw [sat.hop_meaning bd] at read
    refine ⟨fun e => (read.mp e).2,fun hit => read.mpr ⟨?_,y,hit⟩⟩
    obtain ⟨k,_,num⟩ := view.hop_read run room hy hx hit
    rw [num.2.2.1]
    exact law.2.2.2.1
  exact ⟨(aux 0).1,fun ⟨y,h⟩ => (aux y).2 h⟩

namespace Profile

theorem wired_inductive (world : World (interp P 1))
    (real : Realized Wire.rel ar N D C P) (root : Rooted C)
    (room : probesFit N) (sat : Compositional N P) (bd : hopCode+(0+1+1) ≤ N)
    (num : ∀ x, interp P 1 x a ↔ Tagged P x)
    (cut : Cuts (interp P 1) (Good (interp P 1))) :
    ∃ z, InductiveRow (interp P 1) z := by
  obtain ⟨z,hz⟩ := cut a
  have empty := real.bottom root room
  have good : Good (interp P 1) 0 := good_of_down fun i hi => (empty i hi).elim
  refine ⟨z,good_of_down (fun j hj => ((hz j).mp hj).2),empty,
    (hz 0).mpr ⟨(num 0).mpr (real.wired_zero root sat bd),good⟩,?_⟩
  intro x hx
  obtain ⟨xa,gx⟩ := (hz x).mp hx
  obtain ⟨y,step⟩ := (num x).mp xa
  obtain ⟨xy,sub,rest⟩ := real.wired_ordinal room step
  have gy : Good (interp P 1) y := by
    apply good_of_down
    intro i hi
    by_cases ix : interp P 1 i x
    · exact world.down gx ix
    exact world.respects gx (world.twins (rest i hi ix)).symm
  refine ⟨y,(hz y).mpr ⟨(num y).mpr (real.wired_serial sat room bd step),gy⟩,fun i => ⟨?_,?_⟩⟩
  · rintro ⟨j,hj,ij⟩
    by_cases jx : interp P 1 j x
    · exact .inr ⟨j,jx,ij⟩
    exact .inl (world.trans ij (world.twins (rest j hj jx)))
  rintro (ix|⟨j,jx,ij⟩)
  · exact ⟨x,xy,ix⟩
  exact ⟨j,sub j jx,ij⟩

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
