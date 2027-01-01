module

public import Cardinals.Triples.SelectRegion

/-!
# Agreement on every old assignment in a single selected predicate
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {P : V → Prop}
variable {C : Condition V m a} {args : Args V a n}

/-- Forgetting a saved row preserves all selected readings on the earlier names. -/
theorem Realized.before_save (real : Realized R ar N D (save C c args) P) :
    Realized R ar N D C P := by
  intro i h k
  obtain ⟨M,b,F₀,W,run,high,path,eq⟩ := real i h k
  have le : a+i ≤ a+1+i := add_le_add (lt_add_one _).le le_rfl
  refine ⟨M,b,F₀,W,⟨run.rel,run.baseCol,run.bank,run.av,
    fun _ hj => run.ledger _ (hj.trans (lt_add_one _)),
    fun _ hj => run.below _ (hj.trans (lt_add_one _)),
    fun _ hj => run.names _ (hj.trans_le le),run.seen.1,run.seen.2.1⟩,high,path,?_⟩
  intro u legal
  have large : Tokens.Legal N (a+1+i) u :=
    ⟨legal.1,legal.2.1,fun j => (legal.2.2 j).trans_le le⟩
  rw [same_sat legal large,same_sat legal large]
  exact eq u large

/-- Both bound and free variables are read from I. The distinguished
marker is the newest bound variable of c. -/
def AgreesBelow (N : V) (P : V → Prop) (a d : V) :=
  ∀ c n I, fitsAt N c (n+1) → (∀ i, interp P 0 (zget I i) a) →
    (P ⟪c,n+1,prepend a I⟫ ↔ P ⟪c,n+1,prepend d I⟫)

theorem Realized.agrees_below (real : Realized R ar N D (cutCondition s) P)
    (fwd : Forward R) (room : probesFit N) : AgreesBelow N P (s+1) (s+1+1) := by
  intro c n I fit old
  let t := s+1+1+1+(I+1)
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real (I+1) 0 0
  have view : Seen P N t D b F₀ := eq
  have hd : s+1+1 < t := (lt_add_one _).trans_le le_self_add
  have ha := (lt_add_one _).trans hd
  have lo : Below t I := fun i => ((get_le I i).trans_lt (lt_add_one I)).trans_le le_add_self
  obtain ⟨q,ready,read⟩ := Aligned.make D n lo run.names
  have small : Window.Small M F₀.col (zget F₀.names (s+1)) D n q := by
    refine ⟨ready.1,ready.2,?_⟩
    intro i hi
    rw [read.2 i hi]
    exact (view.inside run fwd room (lo i) ha).mp (old i)
  let st : Window.State M D n :=
    ⟨F₀.col,q,zget F₀.names (s+1),zget F₀.names (s+1+1),run.seen.2.2.1,small⟩
  have bank := Ordered.window M (by rw [run.rel]; exact fwd) run.bank
  have cost := (lt_iff_succ_le.mp (limits run fit).2.2).trans (height_blocks M.h 0)
  have ok := st.compatible bank fit.1 fit.2 cost path
  have bits (j : V) (hj : j < t) :
      (P ⟪c,n+1,prepend j I⟫ ↔ bitAt b 11 ⟪c,n+1,F₀.col,q,zget F₀.names j⟫) ∧
      (¬P ⟪c,n+1,prepend j I⟫ ↔ bitAt b 12 ⟪c,n+1,F₀.col,q,zget F₀.names j⟫) := by
    constructor
    · simpa [Chosen,slot] using agreed_bit fit (lo.cons hj) (read.cons j) 0 view
    simpa [Chosen,slot] using agreed_bit fit (lo.cons hj) (read.cons j) 1 view
  constructor
  · intro yes
    exact Classical.byContradiction fun no =>
      ok.1 ((bits _ ha).1.mp yes) ((bits _ hd).2.mp no)
  intro yes
  exact Classical.byContradiction fun no =>
    ok.2 ((bits _ ha).2.mp no) ((bits _ hd).1.mp yes)

theorem cut_comparison (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (fwd : Forward R) (N s : V) :
    ∃ M ≥ N, ∃ P : V → Prop, Compositional M P ∧ Numerals P R s ∧
      Regions P s (s+1) (s+1+1) ∧ AgreesBelow M P (s+1) (s+1+1) := by
  obtain ⟨D,size⟩ := enough (withProbes N)
  have room := probes_fit N
  obtain ⟨P,real,sat⟩ := cut_truth R ar _ D s model size room
  exact ⟨_,le_self_add,P,sat,real.cut_numerals room,real.regions fwd room,real.agrees_below fwd room⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
