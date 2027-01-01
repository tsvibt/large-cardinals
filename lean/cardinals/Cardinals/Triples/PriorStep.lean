module

public import Cardinals.Triples.PriorBind

/-!
# The eight constructor cases for monotone assignment evaluation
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

theorem Kit.step (A : Kit b D E le F G R) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c)
    (ih : ∀ u < c, ∀ m, Fit b u m → IsSemiformula ℒₛₑₜ m u → Grows L R D b 11 12 u m) :
    Grows L R D b 11 12 c n := by
  have fr : Frame (domain L (width D n)) (frame b n) := A.ins.domain n fit.depth
  rcases IsSemiformula.case_iff.mp sf with
    (⟨k,R,v,hr,hv,rfl⟩ | ⟨k,R,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · exact leaf A.first A.second A.size fit hr hv ((le_pair_right 0 _).trans (lt_add_one _).le)
      ((A.literal n k R v hr hv).1 fit)
  · exact leaf A.first A.second A.size fit hr hv ((le_pair_right 1 _).trans (lt_add_one _).le)
      ((A.literal n k R v hr hv).2 fit)
  · have w := (compiled b).truth (z := ⟪2,0⟫) fit.code fit.depth (by rw [pi₁_pair])
    have yes := full_data fr (compiled b).1 ⟪2,0⟫
    have no := empty_data (domain L (width D n)) (rankAt b qqVerum)
    have g : PairAt (compile b) b qqVerum n 11 12 (constants (domain L (width D n)) (rankAt b qqVerum)) :=
      ⟨w.pos.load fr yes,w.neg.load fr no⟩
    exact (iff_pair g).mpr ⟨fun _ _ _ _ _ _ _ h => h,fun _ _ _ _ _ _ _ h => h⟩
  · have w := (compiled b).falsehood (z := ⟪3,0⟫) fit.code fit.depth (by rw [pi₁_pair])
    have yes := full_data fr (compiled b).1 ⟪3,0⟫
    have no := empty_data (domain L (width D n)) (rankAt b qqFalsum)
    have g : PairAt (compile b) b qqFalsum n 11 12 (constants (domain L (width D n)) (rankAt b qqFalsum)).flip :=
      ⟨w.pos.load fr no,w.neg.load fr yes⟩
    exact (iff_pair g).mpr ⟨fun _ _ _ _ _ _ _ h => h,fun _ _ _ _ _ _ _ h => h⟩
  · have w := (compiled b).conjunction (z := ⟪4,u,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    simp only [pi₂_pair,pi₁_pair] at w
    have uc : u < qqAnd u v := by simp
    have vc : v < qqAnd u v := by simp
    have l := ih _ uc _ (fit.child uc) hu
    have r := ih _ vc _ (fit.child vc) hv
    exact A.join fit w normal (.inl ⟨rfl,rfl⟩) uc vc hu hv l r
  · have w := (compiled b).disjunction (z := ⟪5,u,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    simp only [pi₂_pair,pi₁_pair] at w
    have uc : u < qqOr u v := by simp
    have vc : v < qqOr u v := by simp
    have l := ih _ uc _ (fit.child uc) hu
    have r := ih _ vc _ (fit.child vc) hv
    exact (A.join fit w dual (.inr ⟨rfl,rfl⟩) uc vc hu hv l r).swap
  · have w := (compiled b).universal (z := ⟪6,u⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at w
    have uc : u < qqAll u := by simp
    have d := fit.body uc
    have body := ih _ uc _ d hu
    exact (A.bind fit w dual (.inr ⟨rfl,rfl⟩) uc hu body).swap
  · have w := (compiled b).existential (z := ⟪7,u⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at w
    have uc : u < qqExs u := by simp
    have d := fit.body uc
    have body := ih _ uc _ d hu
    exact A.bind fit w normal (.inl ⟨rfl,rfl⟩) uc hu body

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
