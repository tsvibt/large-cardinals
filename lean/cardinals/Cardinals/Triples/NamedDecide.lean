module

public import Cardinals.Triples.NamedAnswer

/-!
# Decide a bound command over any open condition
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

variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V} {g : Word A}
namespace Ask
variable (Q : Ask V s n r)

theorem finish (run : Realizes R N C A D b F₀) (high : h ≤ A.h) (small : r < A.h)
    (go : Move A F₀.col U g) (future : Chain A.t A.h (blocks A.h k) U W)
    (kept : Ledger A D b F₀.codes m U G)
    (moved : Carries A D F₀.codes m F₀.col F₀.entries U G g)
    (input : readyAt A D F₀.col n q) (read : Q.args.uses D F₀.names q)
    (side : let u := (par A D n).push g (point A.t F₀.col 0) (point A.t U 0) q
            (Q.check A D b).command.holds U u ∨ ∃ z, (Q.check A D b).sat U u z) :
    ∃ yes, Possible R N (Q.add C yes) h k := by
  obtain ⟨J,good,same⟩ := go.names run.names
  have ready := go.tuple input
  obtain ⟨yes,z,hz,ans⟩ := Q.extract ready side
  obtain ⟨L,valid,mov,last⟩ := same.append good hz
  have shift : Shift A D m s F₀ ⟨U,F₀.codes,G,L⟩ g :=
    ⟨go,fun _ _ => rfl,moved,mov⟩
  have lo := earlier_move A run.ledger run.below moved go.le go.dst.edge.target
  refine ⟨yes,A,D,b,⟨U,F₀.codes,G,L⟩,W,⟨run.rel,run.baseCol,run.bank,go.dst,
    kept,lo,valid,C.carry shift run.seen,small,_,ready,Args.send read mov,?_⟩,high,future⟩
  dsimp only
  rwa [last]

theorem at_demand (op : Open R N C) (h k : V) :
    ∃ yes, Possible R N (Q.add C yes) h k := by
  obtain ⟨M,D,b,F₀,Y,run,high,path⟩ := op (h+(r+1)) (k+1+k)
  have small : r < M.h := (lt_add_one r).trans_le (le_add_self.trans high)
  have floor : h ≤ M.h := le_self_add.trans high
  obtain ⟨B,front,_⟩ := path.split_at (decision_blocks M.h k)
  obtain ⟨q,input,read⟩ := Q.args.prepare D run.names
  rcases ledger_decide M run.ledger run.baseCol run.av front ((qual M D n).raise M.high)
    input.1 input.2 (Q.check M D b) small with
    ⟨U,G,edge,live,rest,saved,moved,_,_,no⟩ |
    ⟨g,U,Z,G,z,live,rest,sent,saved,moved,_,_,hit⟩
  · exact Q.finish run floor small ⟨run.av,live,.inl ⟨edge,rfl⟩⟩ rest saved moved
      input read (.inl no)
  exact Q.finish run floor small ⟨run.av,live,.inr sent⟩ rest saved moved input read (.inr ⟨z,hit⟩)

/-- Fix the answer and the name s before any demands, including demands
made by later commands. Older names and decisions remain in the condition. -/
theorem decide (op : Open R N C) : ∃ yes, Open R N (Q.add C yes) := by
  by_cases all : Open R N (Q.add C true)
  · exact ⟨true,all⟩
  obtain ⟨x,hx⟩ := not_forall.mp all
  obtain ⟨y,miss⟩ := not_forall.mp hx
  refine ⟨false,?_⟩
  intro h k
  obtain ⟨yes,hit⟩ := Q.at_demand op (h+x) (k+y)
  cases yes with
  | false => exact hit.shrink le_self_add le_self_add
  | true => exact (miss (hit.shrink le_add_self le_add_self)).elim

/-- The second test can be chosen after learning the first answer.
Its references can include slot s, the named witness in the true case. -/
theorem twice (op : Open R N C) (next : Bool → Ask V (s+1) i j) :
    ∃ yes yes', Open R N ((next yes).add (Q.add C yes) yes') := by
  obtain ⟨yes,first⟩ := Q.decide op
  exact ⟨yes,(next yes).decide first⟩

end Ask

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
