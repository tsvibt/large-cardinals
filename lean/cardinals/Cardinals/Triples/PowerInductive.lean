module

public import Cardinals.Triples.PowerOrdinal

/-!
# One row of all numerical names and its internally well-founded part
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
    {ar : ℒₒᵣ-relation[V] nextRel}

theorem Realized.numerical_row (pos : 0 < s)
    (real : Realized nextRel ar N D (save C nextCode (trivialArgs pos)) P)
    (root : Rooted C) (room : probesFit N) (sat : Compositional N P)
    (bd : nextCode+(0+1+1) ≤ N) (x : V) :
    interp P 1 x s ↔ Numerical P x := by
  have aux (y : V) : (interp P 1 x s → Numerical P x) ∧ (interp P 0 y x → interp P 1 x s) := by
    let l := x+1+(y+1)
    let r := s+1+l
    have hx : x < r := (lt_add_one _).trans_le (le_self_add.trans le_add_self)
    have hy : y < r := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
    have hs : s < r := (lt_add_one s).trans_le le_self_add
    obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real l 0 0
    have view : Seen P N r D b F₀ := eq
    have ent : Entry M D m nextCode (trivialArgs pos) F₀ := run.seen.2.2
    have zero := root M D b F₀ run.seen.2.1
    obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
    obtain ⟨U,first,second⟩ := front.split_add
    have law := ledger_read M run.ledger (lt_add_one m) first second
    rw [ent.formula,ent.depth,ent.out] at law
    have ok := (run.ledger m (lt_add_one m)).1
    rw [ent.depth] at ok
    have al : Aligned D 0 0 F₀.names (tupleOf F₀.entries m) := ⟨ok.1.1,ent.params⟩
    have read := view.record run room law first zero hx hs ⟨bd,next_form⟩
      (zero_below (pos.trans hs)) al
    rw [sat.next_iff bd] at read
    refine ⟨fun e => (read.mp e).2,fun hit => read.mpr ⟨?_,y,hit⟩⟩
    obtain ⟨k,_,num⟩ := view.next_read run room hy hx hit
    rw [num.2.2.1]
    exact law.2.2.2.1
  exact ⟨(aux 0).1,fun ⟨y,h⟩ => (aux y).2 h⟩

namespace Profile

def InductiveRow (E : V → V → Prop) (a : V) :=
  Good E a ∧ (∀ i, ¬E i 0) ∧ E 0 a ∧
  ∀ x, E x a → ∃ y, E y a ∧ ∀ i, Member E i y ↔ Related E i x ∨ Member E i x

theorem good_cut : AvailableCuts (V := V) (fun E => Cuts E (Good E)) := by
  have g : Written (fun (E : V → V → Prop) (ρ : Option V → V) => Good E (ρ none)) :=
    Written.good none
  obtain ⟨k,p⟩ := g.cut
  exact ⟨k,fun N M P hk nm sat sep => p N M P hk nm sat sep 0⟩

theorem inductive_row (world : World (interp P 1))
    (real : Realized nextRel ar N D C P) (root : Rooted C)
    (room : probesFit N) (sat : Compositional N P) (bd : nextCode+(0+1+1) ≤ N)
    (num : ∀ x, interp P 1 x a ↔ Numerical P x)
    (cut : Cuts (interp P 1) (Good (interp P 1))) :
    ∃ z, InductiveRow (interp P 1) z := by
  obtain ⟨z,hz⟩ := cut a
  have empty := real.bottom root room
  have good : Good (interp P 1) 0 := good_of_down fun i hi => (empty i hi).elim
  refine ⟨z,good_of_down (fun j hj => ((hz j).mp hj).2),empty,
    (hz 0).mpr ⟨(num 0).mpr (real.zero_num root sat bd),good⟩,?_⟩
  intro x hx
  obtain ⟨xa,gx⟩ := (hz x).mp hx
  obtain ⟨y,step⟩ := (num x).mp xa
  obtain ⟨xy,sub,rest⟩ := real.ordinal_step room step
  have gy : Good (interp P 1) y := by
    apply good_of_down
    intro i hi
    by_cases ix : interp P 1 i x
    · exact world.down gx ix
    exact world.respects gx (world.twins (rest i hi ix)).symm
  refine ⟨y,(hz y).mpr ⟨(num y).mpr (real.serial sat room bd step),gy⟩,fun i => ⟨?_,?_⟩⟩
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
