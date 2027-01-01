module

public import Cardinals.Triples.ClauseOrientation

/-!
# A witnessed instance rules out the opposite quantified answer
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

variable {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {ctx₀ : RankTest L h}
    {Y₀ : Signs (L.prod K) r} {G : RankTest (L.prod K) r}

/-- A guarded positive instance forces the projected premise of the
opposite command far enough along a path. -/
theorem no_negative (base : Column t H B) (high : r+1+1 < h)
    (safe : Safe ((ctx₀.left K).both (G.raise
      ((lt_add_one r).le.trans ((lt_add_one _).le.trans high.le)))) Y₀ m)
    (av : Available t H h B T) (path : Chain t h (m+1) T W)
    (valid : L.valid (point t T 0) q) (old : ctx₀.holds T q)
    (hz : K.valid (point t T 0) x) (guard : G.holds T ⟪q,x⟫)
    (hit : Y₀.pos.holds T ⟪q,x⟫) :
    ¬(Y₀.existential G).neg.holds T q := by
  have rh := (lt_add_one r).trans ((lt_add_one _).trans high)
  have cross := (Cross.guarded (G := G) base rh safe).project
  have got := cross.advance av path valid old ⟨x,hz,guard,hit⟩
  let Z := someArg ((G.raise (lt_add_one r).le).both Y₀.neg.K)
  intro bad
  change (Premises.bind ((G.raise (lt_add_one r).le).both Y₀.neg.K)).command.holds T q at bad
  rw [Signs.bind_eq] at bad
  have later := Z.K.pass path.edge high.le av.start valid bad
  have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  exact Z.conflict (path.target.truncate high.le)
    (L.extend_valid valid le path.target.start) later got

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {A : Trial V}
    {C : Condition V m s} {F₀ : Page V}

theorem instance_clash (run : Realizes R N (restrict R ar N D C) A D b F₀)
    (op : Quant z c u) (fit : fitsAt N c n) (body : IsSemiformula ℒₛₑₜ (n+1) u)
    (path : Chain A.t A.h l F₀.col W) (long : A.h ≤ l)
    (ok : readyAt A D F₀.col n q) (hx : usable A F₀.col x)
    (instanceHit : bitAt b (slot z) ⟪u,n+1,F₀.col,⟪q,x⟫⟫) :
    ¬bitAt b (slot (opposite z)) ⟪c,n,F₀.col,q⟫ := by
  obtain ⟨fitB,high,_⟩ := limits run fit
  obtain ⟨Y,ru,lo,stored,safe,out⟩ :=
    (recipes run).binder fitB (op.block fitB) (slot_tags z) op.lt body
  have col := run.av.edge.target
  have rh := (lt_add_one (allow b c)).trans ((lt_add_one _).trans high)
  have costLe := run.bank.1.2.2.2.2.1.cost fitB.code op.lt
  have padded := (safe.weaken costLe).pad run.baseCol ru rh
  have pq := ((par A D n).prod_valid A.L _ _ _).mpr ⟨ok.1,hx.1⟩
  have child := (gives_bit stored.1 col (ru.trans rh.le) pq).mp instanceHit
  have budget : 0+1+allow b c+1 ≤ l := by
    rw [zero_add,add_comm (1 : V) (allow b c)]
    exact high.le.trans long
  obtain ⟨U,first,_⟩ := path.split_at budget
  let G := (fresh (par A D n) A.E).raise lo
  have guard : G.holds F₀.col ⟪q,x⟫ := by
    change A.E.holds F₀.col (π₂ ⟪q,x⟫)
    rw [pi₂_pair]
    exact hx.2
  intro neg
  exact no_negative (ctx₀ := (qual A D n).raise A.high) (G := G) (Y₀ := Y.raise ru)
    run.baseCol high padded run.av first ok.1 ok.2 hx.1 guard child
    ((gives_bit out.2 col high.le ok.1).mp neg)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
