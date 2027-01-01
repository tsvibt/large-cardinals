module

public import Cardinals.Triples.ClauseInstance

/-!
# Extract a guarded witness while transporting every old requirement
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {A : Trial V}
    {C : Condition V m s} {F₀ : Page V} {L : Slots A.t (point A.t A.B A.H)}

/-- Double rejection gives an actual instance on an image with a reserve.
The first branch of ledger_decide is impossible at that same rank. -/
theorem extract_premise (run : Realizes R N C A D b F₀)
    (P : Premises L r) (high : r+1+1 < A.h) (valid : L.valid (point A.t F₀.col 0) q)
    (hit : P.command.K.holds F₀.col q)
    (path : Chain A.t A.h (l+1+l) F₀.col W) :
    ∃ (F₁ : Page V) (g : Word A) (Y x : V),
      Realizes R N C A D b F₁ ∧ Shift A D m s F₀ F₁ g ∧ Chain A.t A.h l F₁.col Y ∧
      P.sat F₁.col (L.push g (point A.t F₀.col 0) (point A.t F₁.col 0) q) x := by
  have small := (lt_add_one r).trans ((lt_add_one _).trans high)
  rcases ledger_decide A run.ledger run.baseCol run.av path (P.command.K.raise high.le)
    valid hit P small with
    ⟨U,G,edge,live,_,_,_,ok,no,yes⟩ | ⟨g,X,Y,G,x,live,rest,sent,kept,moved,_,_,sat⟩
  · exact (P.command.conflict (live.edge.target.truncate high.le) ok no yes).elim
  have go : Move A F₀.col X g := ⟨run.av,live,.inr sent⟩
  obtain ⟨J,good,same⟩ := go.names run.names
  have shift : Shift A D m s F₀ ⟨X,F₀.codes,G,J⟩ g :=
    ⟨go,fun _ _ => rfl,moved,same⟩
  have lo := earlier_move A run.ledger run.below moved go.le go.dst.edge.target
  exact ⟨⟨X,F₀.codes,G,J⟩,g,Y,x,⟨run.rel,run.baseCol,run.bank,live,kept,lo,good,
    C.carry shift run.seen⟩,shift,rest,sat⟩

/-- The body sign here is the actual compiled bit, on the transported
parameters and one additional qualified label x. -/
theorem extract_instance (run : Realizes R N (restrict R ar N D C) A D b F₀)
    (op : Quant z c u) (fit : fitsAt N c n) (body : IsSemiformula ℒₛₑₜ (n+1) u)
    (path : Chain A.t A.h (l+1+l) F₀.col W)
    (lo : Below s I) (ok : readyAt A D F₀.col n q) (read : Aligned D n I F₀.names q)
    (hit : bitAt b (slot z) ⟪c,n,F₀.col,q⟫) :
    ∃ (F₁ : Page V) (Y p x : V),
      Realizes R N (restrict R ar N D C) A D b F₁ ∧ Chain A.t A.h l F₁.col Y ∧
      Aligned D n I F₁.names p ∧ usable A F₁.col x ∧
      bitAt b (slot z) ⟪u,n+1,F₁.col,⟪p,x⟫⟫ := by
  obtain ⟨fitB,high,_⟩ := limits run fit
  obtain ⟨Y,ru,low,stored,_,out⟩ :=
    (recipes run).binder fitB (op.block fitB) (slot_tags z) op.lt body
  have parent := (gives_bit out.1 run.av.edge.target high.le ok.1).mp hit
  let G := (fresh (par A D n) A.E).raise low
  let P := Premises.bind (G.both (Y.raise ru).pos)
  obtain ⟨F₁,g,Z,x,run',go,room,hx,guard,child⟩ := extract_premise run P high ok.1 parent path
  let p := (par A D n).push g (point A.t F₀.col 0) (point A.t F₁.col 0) q
  have full : A.E.holds F₁.col x := by
    change A.E.holds F₁.col (π₂ ⟪p,x⟫) at guard
    rwa [pi₂_pair] at guard
  have valid := ((par A D n).prod_valid A.L _ _ _).mpr ⟨(go.move.tuple ok).1,hx⟩
  have rh := (lt_add_one (allow b c)).trans ((lt_add_one _).trans high)
  exact ⟨F₁,Z,p,x,run',room,read.move go.move go.names lo ok,⟨hx,full⟩,
    (gives_bit stored.1 run'.av.edge.target (ru.trans rh.le) valid).mpr child⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
