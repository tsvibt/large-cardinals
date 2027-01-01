module

public import Cardinals.Triples.PriorAtoms

/-!
# Data needed to track comparisons through the numeric bank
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
    {t : Valid false (graph (world (compile b))) (unit (world (compile b))) (carrier (world (compile b)))}
    {L : Slots t (point t B H)} {R : Comparison L}
    {E : RankTest L r} {le : r ≤ Syntax.height b} {F G : Signs (L.prod L) (1+1)}

structure Kit (b D : V)
    {t : Valid false (graph (world (compile b))) (unit (world (compile b))) (carrier (world (compile b)))}
    {L : Slots t (point t B H)} (E : RankTest L r) (le : r ≤ Syntax.height b)
    (F G : Signs (L.prod L) (1+1)) (R : Comparison L) : Prop where
  ins : Inputs b (fun n => scope E le (width D n))
  size : Enough D (limit b)
  literal : LiteralLaw F G D b
  first : F.Increasing (pairs R)
  second : G.Increasing (pairs R)
  refl : ∀ x a, R.rel x a a
  one : ∀ n ≤ limit b, Frame L (extra b n)
  guard : ∀ c n, Fit b c n → n+1 ≤ limit b → ∀ lo : r ≤ allow b c,
    Syntax.Data ((fresh (domain L (width D n)) E).raise lo) (guardAt b n c)
  small : r ≤ 1+1+1+1+1+1

namespace Kit

theorem table (A : Kit b D E le F G R) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c) :
    ∃ Y : Signs (domain L (width D n)) (rankAt b c), PairAt (compile b) b c n 11 12 Y := by
  obtain ⟨Y,eq,_⟩ := A.ins.correct fit sf
  exact ⟨Y,eq⟩

theorem oriented (A : Kit b D E le F G R) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c)
    (pol : (i = 11 ∧ j = 12) ∨ (i = 12 ∧ j = 11)) (inc : Grows L R D b 11 12 c n) :
    ∃ Y : Signs (domain L (width D n)) (rankAt b c),
      PairAt (compile b) b c n i j Y ∧ Y.Increasing (listOrder R (width D n)) := by
  obtain ⟨Y,eq⟩ := A.table fit sf
  have up := (iff_pair eq).mp inc
  rcases pol with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,eq,up⟩
  exact ⟨_,eq.flip,up.flip⟩

theorem join (A : Kit b D E le F G R) (fit : Fit b c n)
    (block : ConjBlock b (compile b) c n u v i j) (pol : Polarity i j)
    (tags : (i = 11 ∧ j = 12) ∨ (i = 12 ∧ j = 11))
    (uc : u < c) (vc : v < c) (hu : IsSemiformula ℒₛₑₜ n u) (hv : IsSemiformula ℒₛₑₜ n v)
    (left : Grows L R D b 11 12 u n) (right : Grows L R D b 11 12 v n) :
    Grows L R D b i j c n := by
  obtain ⟨_,l,p1⟩ := A.oriented (fit.child uc) hu tags left
  obtain ⟨_,rgt,p2⟩ := A.oriented (fit.child vc) hv tags right
  have a := A.ins.room.rank fit.code uc
  have d := A.ins.room.rank fit.code vc
  have fr : Frame (domain L (width D n)) (frame b n) := A.ins.domain n fit.depth
  exact (iff_pair (block.eval fr A.ins.basePoint pol fit.depth uc vc a d l rgt)).mpr
    ((p1.raise a).conj (p2.raise d))

end Kit

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
