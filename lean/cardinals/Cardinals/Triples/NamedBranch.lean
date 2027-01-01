module

public import Cardinals.Triples.NamedRecord

/-!
# Selecting a sign at a named tuple by two compressions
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
    {args : Args V s n}

theorem Realizes.transfer (run : Realizes R N C A D b F₀)
    (go : Move A F₀.col U g) (kept : Ledger A D b F₀.codes m U G)
    (moved : Carries A D F₀.codes m F₀.col F₀.entries U G g) :
    ∃ J, Realizes R N C A D b ⟨U,F₀.codes,G,J⟩ ∧ Maps A s F₀.col F₀.names U J g := by
  obtain ⟨J,valid,same⟩ := go.names run.names
  have shift : Shift A D m s F₀ ⟨U,F₀.codes,G,J⟩ g :=
    ⟨go,fun _ _ => rfl,moved,same⟩
  exact ⟨J,⟨run.rel,run.baseCol,run.bank,go.dst,kept,
    earlier_move A run.ledger run.below moved go.le go.dst.edge.target,valid,
    C.carry shift run.seen⟩,same⟩

theorem branch (run : Realizes R N C A D b F₀)
    (ok : readyAt A D F₀.col n q) (read : args.uses D F₀.names q)
    (X : RankTest (par A D n) A.h) (seen : X.holds F₀.col q)
    (P : RankTest (par A D n) r) (small : r < A.h)
    (room : Chain A.t A.h (k+1+k) F₀.col Y) :
    ∃ (F₁ : Page V), ∃ q' W, F₁.codes = F₀.codes ∧ Realizes R N C A D b F₁ ∧
      Chain A.t A.h k F₁.col W ∧
      readyAt A D F₁.col n q' ∧ args.uses D F₁.names q' ∧ X.holds F₁.col q' ∧
      (P.holds F₁.col q' ∨ P.K.holds F₁.col q') := by
  rcases ledger_decide A run.ledger run.baseCol run.av room X ok.1 seen
    (Premises.unbound P) small with
    ⟨U,G,edge,live,rest,saved,moved,_,full,no⟩ |
    ⟨f,U,Z,G,_,live,rest,sent,saved,moved,_,full,hit⟩
  · have go : Move A F₀.col U (.unit _ _) := ⟨run.av,live,.inl ⟨edge,rfl⟩⟩
    obtain ⟨J,next,newNames⟩ := run.transfer go saved moved
    exact ⟨⟨U,F₀.codes,G,J⟩,_,_,rfl,next,rest,go.tuple ok,Args.send read newNames,full,.inr no⟩
  have go : Move A F₀.col U f := ⟨run.av,live,.inr sent⟩
  obtain ⟨J,next,newNames⟩ := run.transfer go saved moved
  exact ⟨⟨U,F₀.codes,G,J⟩,_,_,rfl,next,rest,go.tuple ok,Args.send read newNames,full,.inl hit⟩

def twiceCost (k : V) := (k+1+k)+1+(k+1+k)

/-- The second compression must carry the rejection obtained in the
first. Two rejections at the same tuple would violate dual safety. -/
theorem choose_sign (run : Realizes R N C A D b F₀)
    (args : Args V s n) (Y : Signs (par A D n) r)
    (small : r < A.h) (safe : Safe ((qual A D n).raise A.high) Y l)
    (cheap : l ≤ k) (room : Chain A.t A.h (twiceCost k) F₀.col W) :
    ∃ (F₁ : Page V), ∃ q' Z, F₁.codes = F₀.codes ∧ Realizes R N C A D b F₁ ∧
      Chain A.t A.h k F₁.col Z ∧
      readyAt A D F₁.col n q' ∧ args.uses D F₁.names q' ∧
      (Y.pos.holds F₁.col q' ∨ Y.neg.holds F₁.col q') := by
  obtain ⟨q,ok,read⟩ := args.prepare D run.names
  obtain ⟨F₁,p,U,eq,next,path,good,same,_,yes | no⟩ :=
    branch run ok read ((qual A D n).raise A.high) ok.2 Y.pos small room
  · obtain ⟨Z,front,_⟩ := path.split_at (show k ≤ k+1+k from le_add_self)
    exact ⟨F₁,p,Z,eq,next,front,good,same,.inl yes⟩
  obtain ⟨F₂,u,Z,sameCodes,doneAt,tail,valid,matchNames,negPos,neg | negNeg⟩ :=
    branch next good same (Y.pos.K.raise (lt_iff_succ_le.mp small)) no Y.neg small path
  · exact ⟨F₂,u,Z,sameCodes.trans eq,doneAt,tail,valid,matchNames,.inr neg⟩
  exact ((safe.weaken cheap).dual doneAt.av tail valid.1 valid.2 ⟨negPos,negNeg⟩).elim

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
