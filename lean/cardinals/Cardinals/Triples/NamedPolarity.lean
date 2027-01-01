module

public import Cardinals.Triples.NamedBranch

/-!
# Open extensions selecting an actual compiled bit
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
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

variable {R : V → V → Prop} {C : Condition V m s} {F₀ F₁ : Page V}
    {args : Args V s n} {yes : Bool} {g : Word A}

/-- Both the rank and the signs are obtained from the actual compiler
in the realization. Different trials can choose different ranks. -/
structure Selected (A : Trial V) (D b c : V) (args : Args V s n) (yes : Bool)
    (T I q : V) : Prop where
  ready : readyAt A D T n q
  uses : args.uses D I q
  small : rankAt b c < A.h
  hit : ∃ Y : Signs (par A D n) (rankAt b c),
    PairAt (compile b) b c n 11 12 Y ∧
    (if yes then Y.pos.holds T q else Y.neg.holds T q)

theorem Selected.move (sel : Selected A D b c args yes T I q)
    (go : Move A T U g) (mov : Maps A s T I U J g) :
    Selected A D b c args yes U J ((par A D n).push g (point A.t T 0) (point A.t U 0) q) := by
  obtain ⟨Y,out,hit⟩ := sel.hit
  refine ⟨go.tuple sel.ready,Args.send sel.uses mov,sel.small,Y,out,?_⟩
  cases yes with
  | true => exact go.test Y.pos sel.small.le sel.ready.1 hit
  | false => exact go.test Y.neg sel.small.le sel.ready.1 hit

theorem Selected.bit (sel : Selected A D b c args yes T I q)
    (col : Column A.t A.h T) :
    if yes then bitAt b 11 ⟪c,n,T,q⟫ else bitAt b 12 ⟪c,n,T,q⟫ := by
  obtain ⟨Y,out,hit⟩ := sel.hit
  have short := col.truncate sel.small.le
  cases yes with
  | true =>
    change bitAt b 11 ⟪c,n,T,q⟫
    simp only [bitAt,pi₁_pair,pi₂_pair]
    exact (out.1.2.2.2 short sel.ready.1).mpr hit
  | false =>
    change bitAt b 12 ⟪c,n,T,q⟫
    simp only [bitAt,pi₁_pair,pi₂_pair]
    exact (out.2.2.2.2 short sel.ready.1).mpr hit

def sign (m c : V) (args : Args V s n) (yes : Bool) : Condition V m s where
  holds A D b F₀ := ∃ q, Selected A D b c args yes F₀.col F₀.names q
  carry := by
    intro M D b F₀ F₁ g go hit
    obtain ⟨q,sel⟩ := hit
    exact ⟨_,sel.move go.move go.names⟩

theorem twice_blocks (h k : V) : twiceCost (blocks h k) ≤ blocks h (twiceCost k) := by
  have le := decision_blocks h k
  exact (add_le_add (add_le_add_left le 1) le).trans (decision_blocks h (k+1+k))

theorem read_blocks (h k : V) : cost h+1+(cost h+1) ≤ blocks h (k+1) := by
  rw [insert_blocks]
  unfold insertLength
  have base : cost h+1+(cost h+1) ≤ cost h+1+((cost h+1)+blocks h k) :=
    add_le_add_right le_self_add _
  exact base.trans (le_add_self.trans
    (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))))

theorem height_blocks (h k : V) : h ≤ blocks h (k+1) := by
  have bound : h ≤ cost h := by
    unfold cost unary
    exact (le_add_self.trans le_add_self).trans le_self_add
  exact bound.trans (le_self_add.trans (le_self_add.trans (read_blocks h k)))

theorem sign_step (run : Realizes R N C A D b F₀) (fit : c+n ≤ N)
    (sf : IsSemiformula ℒₛₑₜ n c) (args : Args V s n)
    (path : Chain A.t A.h (blocks A.h (twiceCost (k+1))) F₀.col W) :
    ∃ (F₁ : Page V), ∃ yes B, F₁.codes = F₀.codes ∧
      Realizes R N (C.both (sign m c args yes)) A D b F₁ ∧
      Chain A.t A.h (blocks A.h k) F₁.col B := by
  have hc : Fit b c n := fit.trans run.bank.1.2.1.ge
  have room := run.bank.1.2.2.2.2.1
  have small : rankAt b c < A.h := (room.high hc.code).trans_eq run.bank.1.2.2.1
  have cheap : charge (allow b c) < A.h := (room c hc.code).1.trans_eq run.bank.1.2.2.1
  obtain ⟨⟨Y,out,safe⟩,_⟩ := run.bank.1.2.2.2.2.2.2 c n fit sf
  obtain ⟨U,front,_⟩ := path.split_at (twice_blocks A.h (k+1))
  obtain ⟨F₁,q,Z,eq,next,tail,ok,read,ans⟩ :=
    choose_sign run args Y small safe (cheap.le.trans (height_blocks A.h k)) front
  obtain ⟨B,keepPath,_⟩ := tail.split_at
    (show blocks A.h k ≤ blocks A.h (k+1) from mul_le_mul_of_nonneg_left (lt_add_one k).le zero_le)
  have result : ∃ yes, Selected A D b c args yes F₁.col F₁.names q := by
    rcases ans with left | right
    · exact ⟨true,ok,read,small,Y,out,left⟩
    exact ⟨false,ok,read,small,Y,out,right⟩
  obtain ⟨yes,hit⟩ := result
  exact ⟨F₁,yes,B,eq,⟨next.rel,next.baseCol,next.bank,next.av,next.ledger,next.below,
    next.names,next.seen,q,hit⟩,keepPath⟩

theorem sign_at (op : Open R N C) (fit : c+n ≤ N) (sf : IsSemiformula ℒₛₑₜ n c)
    (args : Args V s n) (h k : V) : ∃ yes, Possible R N (C.both (sign m c args yes)) h k := by
  obtain ⟨M,D,b,F₀,W,run,high,path⟩ := op h (twiceCost (k+1))
  obtain ⟨F₁,yes,B,_,next,keepPath⟩ := sign_step run fit sf args path
  exact ⟨yes,M,D,b,F₁,B,next,high,keepPath⟩

/-- This applies to a single arbitrary internal formula, including one
of nonstandard depth, and can be repeated over the stronger condition. -/
theorem Open.select_sign (op : Open R N C) (fit : c+n ≤ N) (sf : IsSemiformula ℒₛₑₜ n c)
    (args : Args V s n) : ∃ yes, Open R N (C.both (sign m c args yes)) := by
  by_cases all : Open R N (C.both (sign m c args true))
  · exact ⟨true,all⟩
  obtain ⟨x,hx⟩ := not_forall.mp all
  obtain ⟨y,miss⟩ := not_forall.mp hx
  refine ⟨false,?_⟩
  intro h k
  obtain ⟨yes,hit⟩ := sign_at op fit sf args (h+x) (k+y)
  cases yes with
  | false => exact hit.shrink le_self_add le_self_add
  | true => exact (miss (hit.shrink le_add_self le_add_self)).elim

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
