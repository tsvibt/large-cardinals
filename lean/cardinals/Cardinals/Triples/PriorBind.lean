module

public import Cardinals.Triples.PriorInputs

/-!
# Preserving the free inputs while the bound slot stays identical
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

def respects (Y : Signs L r) (rel : V → V → V → Prop) :=
  ∀ S a d, Column t r S → L.valid (point t S 0) a → L.valid (point t S 0) d →
    rel (coord t S 0) a d →
    (Y.pos.holds S a → Y.pos.holds S d) ∧ (Y.neg.holds S a → Y.neg.holds S d)

theorem shift {Y : Signs (domain L (width D (n+1))) (rankAt b u)}
    (self : ∀ x a, R.rel x a a) (body : PairAt (compile b) b u (n+1) i j Y)
    (inc : Y.Increasing (listOrder R (width D (n+1)))) :
    ∃ A : Signs ((domain L (width D n)).prod L) (rankAt b u),
      PairAt (compile b) b u (n+1) i j A ∧ A.Increasing ((listOrder R (width D n)).lift L) := by
  have pack : ∃ A : Signs (domain L (width D (n+1))) (rankAt b u),
      PairAt (compile b) b u (n+1) i j A ∧ respects A (across R (width D (n+1))) :=
    ⟨Y,body,fun _ _ _ col ha hd rel => ⟨inc.1 col ha hd rel,inc.2 col ha hd rel⟩⟩
  rw [width_next,domain_next] at pack
  obtain ⟨A,eq,good⟩ := pack
  exact ⟨A,eq,fun _ _ _ col ha hd rel => (good _ _ _ col ha hd (next_order self rel)).1,
    fun _ _ _ col ha hd rel => (good _ _ _ col ha hd (next_order self rel)).2⟩

theorem Kit.bind (A : Kit b D E le F G R) (fit : Fit b c n)
    (block : BindBlock b (compile b) c n u i j) (pol : Polarity i j)
    (tags : (i = 11 ∧ j = 12) ∨ (i = 12 ∧ j = 11))
    (uc : u < c) (hu : IsSemiformula ℒₛₑₜ (n+1) u) (child : Grows L R D b 11 12 u (n+1)) :
    Grows L R D b i j c n := by
  obtain ⟨_,body,up⟩ := A.oriented (fit.body uc) hu tags child
  obtain ⟨Y,atY,inc⟩ := shift A.refl body up
  have fr : Frame (domain L (width D n)) (frame b n) := A.ins.domain n fit.depth
  have fp : Frame (domain L (width D (n+1))) (frame b (n+1)) :=
    A.ins.domain _ (fit.body uc).depth
  rw [width_next,domain_next] at fp
  have low := A.small.trans (A.ins.room.six fit hu uc)
  have ru := A.ins.room.rank fit.code uc
  have out := block.eval fr fp (A.one n fit.depth) A.ins.basePoint pol (fit.body uc).depth
    uc ru (A.guard c n fit (fit.body uc).depth low) atY
  apply (iff_pair out).mpr
  apply (inc.raise ru).existential
  · intro S a d _ _ _ rel hit
    change E.holds S (π₂ d)
    rw [← rel.2]
    exact hit
  intro S a d _ _ _ rel hit
  change E.holds S (π₂ d)
  rw [rel.2]
  exact hit

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
