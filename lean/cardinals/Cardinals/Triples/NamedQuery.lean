module

public import Cardinals.Triples.NamedPolarity

/-!
# Reading a chosen formula sign at two named inputs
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

variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}
    {args : Args V s n} {yes : Bool}

theorem cons_exists (a I k : V) :
    ∃ J, zget J 0 = a ∧ ∀ i < k, zget J (i+1) = zget I i := by
  obtain ⟨u,eq⟩ := constant_array a 1
  obtain ⟨J,head,tail⟩ := append_letters u 1 I k
  exact ⟨J,(head 0 _root_.zero_lt_one).trans (eq 0 _root_.zero_lt_one),
    fun i hi => by rw [add_comm]; exact tail i hi⟩

def Args.cons (args : Args V s n) (hi : i < s) : Args V s (n+1) where
  refs D := Classical.choose (cons_exists i (args.refs D) (width D n))
  bound := by
    intro D
    rw [width_next,split_all]
    have spec := Classical.choose_spec (cons_exists i (args.refs D) (width D n))
    exact ⟨fun j hj => (spec.2 j hj).trans_lt (args.bound D j hj),spec.1.trans_lt hi⟩

theorem Args.cons_read (hi : i < s) (read : args.uses D I q) :
    (args.cons hi).uses D I ⟪q,zget I i⟫ := by
  have spec := Classical.choose_spec (cons_exists i (args.refs D) (width D n))
  unfold uses
  rw [width_next,split_all]
  constructor
  · intro j hj
    rw [item_shift,pi₁_pair,read j hj]
    exact congrArg (zget I) (spec.2 j hj).symm
  rw [item_zero,pi₂_pair]
  exact congrArg (zget I) spec.1.symm

def Args.query (args : Args V s n) (hi : i < s) (hj : j < s) : Args V (s+1) (n+1+1) :=
  let old : Args V (s+1) n := ⟨args.refs,fun D k hk => (args.bound D k hk).trans (lt_add_one s)⟩
  (old.cons (hi.trans (lt_add_one s))).cons (hj.trans (lt_add_one s))

theorem query_eq (hi : i < s) (hj : j < s) (ent : Entry A D m c args F₀)
    (ledger : Ledger A D b F₀.codes (m+1) F₀.col F₀.entries)
    (sel : Selected A D b c (args.query hi hj) yes F₀.col F₀.names q) :
    q = appendPair ⟪tupleOf F₀.entries m, zget F₀.names i, zget F₀.names j⟫ := by
  have ready := (ledger m (lt_add_one m)).1
  rw [ent.depth] at ready
  let old : Args V (s+1) n := ⟨args.refs,fun D k hk => (args.bound D k hk).trans (lt_add_one s)⟩
  have read : old.uses D F₀.names (tupleOf F₀.entries m) := ent.params
  have both := Args.cons_read (hj.trans (lt_add_one s)) (Args.cons_read (hi.trans (lt_add_one s)) read)
  simp only [appendPair,pi₁_pair,pi₂_pair]
  apply unique (width D (n+1+1)) _ _ sel.ready.1.1
  · rw [width_next,width_next,tail_shift,pi₁_pair,tail_shift,pi₁_pair]
    exact ready.1.1
  exact fun k hk => (sel.uses k hk).trans (both k hk).symm

/-- The sign and the row answer are both definite. The formula is
evaluated at the first column, the raw answer at the reading column. -/
def ReadsAt (A : Trial V) (b c n T W q a z : V) (yes : Bool) :=
  if yes then bit b 11 c n T q z ∧ ¬bit b 12 c n T q z ∧
    A.rows.pos.holds W (later A T W a z) ∧ ¬A.rows.neg.holds W (later A T W a z)
  else bit b 12 c n T q z ∧ ¬bit b 11 c n T q z ∧
    A.rows.neg.holds W (later A T W a z) ∧ ¬A.rows.pos.holds W (later A T W a z)

theorem read (hi : i < s) (hj : j < s)
    (run : Realizes R N ((save C c args).both (sign (m+1) c (args.query hi hj) yes)) A D b F₀)
    (path : Chain A.t A.h (cost A.h+1) F₀.col W) (tail : Chain A.t A.h (cost A.h+1) W Z) :
    ReadsAt A b c n F₀.col W (tupleOf F₀.entries m) (zget F₀.names s)
      ⟪zget F₀.names i,zget F₀.names j⟫ yes := by
  have ent : Entry A D m c args F₀ := run.seen.1.2
  obtain ⟨q,sel⟩ := run.seen.2
  have hit := sel.bit path.source
  rw [query_eq hi hj ent run.ledger sel] at hit
  have law := ledger_read A run.ledger (lt_add_one m) path tail
  rw [ent.formula,ent.depth] at law
  let z := ⟪zget F₀.names i,zget F₀.names j⟫
  have left := ent.names i hi
  have right := ent.names j hj
  have valid := (A.L.prod_valid A.L (point A.t F₀.col 0) _ _).mpr ⟨left.1,right.1⟩
  have lo : ¬Outside A.w (labelOf F₀.entries m) z := by
    simp only [Outside,z,pi₁_pair,pi₂_pair]
    exact fun h => h.elim (ent.range i hi) (ent.range j hj)
  have ans := (law.2.2.2.2.2.2 z valid (by rw [pi₁_pair]; exact left.2)
    (by rw [pi₂_pair]; exact right.2) lo).2.2
  rw [← ent.out]
  cases yes with
  | true =>
    have pos := ans.1 hit
    exact ⟨hit,fun neg => pos.2 (ans.2 neg).1,pos⟩
  | false =>
    have neg := ans.2 hit
    exact ⟨hit,fun pos => neg.2 (ans.1 pos).1,neg⟩

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
