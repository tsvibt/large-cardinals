module

public import Cardinals.Triples.NamedRange

/-!
# Install a named record covering every earlier address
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

/-- The record at m uses the chosen references. Its output occupies
address s. Every pair of older names is in its strict reading range. -/
structure Entry (A : Trial V) (D m c : V) (args : Args V s n) (F₀ : Page V) : Prop where
  formula : formulaOf F₀.codes m = c
  depth : depthOf F₀.codes m = n
  params : args.uses D F₀.names (tupleOf F₀.entries m)
  out : labelOf F₀.entries m = zget F₀.names s
  valid : usable A F₀.col (labelOf F₀.entries m)
  names : Names A s F₀.col F₀.names
  range : ∀ i < s, ¬leq A.w (boundary (labelOf F₀.entries m)) (π₁ (zget F₀.names i))

variable {args : Args V s n}

theorem Entry.carry {F₁ : Page V} {g : Word A} (ent : Entry A D m c args F₀)
    (go : Shift A D (m+1) (s+1) F₀ F₁ g) : Entry A D m c args F₁ := by
  have old := go.restrict (lt_add_one m).le (lt_add_one s).le
  have codes := go.codes m (lt_add_one m)
  obtain ⟨q,a⟩ := go.ledger m (lt_add_one m)
  rw [ent.depth] at q
  constructor
  · unfold formulaOf
    rw [codes]
    exact ent.formula
  · unfold depthOf
    rw [codes]
    exact ent.depth
  · rw [q]
    exact Args.send ent.params old.names
  · rw [a,go.names s (lt_add_one s),ent.out]
  · rw [a]
    exact go.move.label ent.valid
  · intro i hi
    rw [old.names i hi]
    exact go.move.label (ent.names i hi)
  intro i hi
  rw [a,old.names i hi]
  exact go.move.lower ent.valid (ent.names i hi) (ent.range i hi)

def record (m c : V) (args : Args V s n) : Condition V (m+1) (s+1) where
  holds A D _ F₀ := Entry A D m c args F₀
  carry go ent := ent.carry go

def save (C : Condition V m s) (c : V) (args : Args V s n) : Condition V (m+1) (s+1) :=
  (C.more (lt_add_one m).le (lt_add_one s).le).both (record m c args)

theorem install (run : Realizes R N C A D b F₀) (ok : allowedCode N c n)
    (args : Args V s n)
    (lo : ∀ i < s, ¬leq A.w (coord A.t F₀.col 0) (π₁ (zget F₀.names i)))
    (chain : Chain A.t A.h (insertLength A.h l) F₀.col Y) :
    ∃ (F₁ : Page V), ∃ W Z, Realizes R N (save C c args) A D b F₁ ∧
      Chain A.t A.h (cost A.h+1) F₁.col W ∧ Chain A.t A.h (cost A.h+1) W Z ∧
      Chain A.t A.h l Z Y := by
  obtain ⟨q,ready,read⟩ := args.prepare D run.names
  obtain ⟨U,P',G,W,Z,extra,path,tail,spare⟩ :=
    extend_ledger A run.bank run.baseCol run.av run.ledger run.below chain ok ready
  have go : Move A F₀.col U (.unit _ _) :=
    ⟨run.av,extra.active,.inl ⟨extra.edge,rfl⟩⟩
  obtain ⟨J,good,same⟩ := go.names run.names
  have valid := (extra.current m (lt_add_one m)).2.1
  obtain ⟨L,all,mov,last⟩ := same.append good valid
  have shift : Shift A D m s F₀ ⟨U,P',G,L⟩ (.unit _ _) :=
    ⟨go,extra.oldCodes,extra.moved,mov⟩
  have params : args.uses D L (tupleOf G m) := by
    rw [extra.params]
    exact Args.send read mov
  have range (i) (hi : i < s) : ¬leq A.w (boundary (labelOf G m)) (π₁ (zget L i)) := by
    rw [mov i hi]
    exact covered A extra.cut valid.1 (run.names i hi).1 (lo i hi) extra.edge
  exact ⟨⟨U,P',G,L⟩,W,Z,⟨run.rel,run.baseCol,run.bank,extra.active,extra.current,extra.below,
    all,C.carry shift run.seen,extra.formula,extra.depth,params,last.symm,valid,
    fun i hi => all i (hi.trans (lt_add_one s)),range⟩,path,tail,spare⟩

theorem Open.save_record (op : Open R N C) (ok : allowedCode N c n) (args : Args V s n) :
    Open R N (save C c args) := by
  intro h k
  obtain ⟨M,D,b,F₀,Y,run,high,path⟩ := op h (k+1)
  rw [insert_blocks] at path
  obtain ⟨X,edge,room⟩ := path.split
  obtain ⟨G,J,next,moved⟩ := run.advance edge
  have lo (i) (hi : i < s) : ¬leq M.w (coord M.t X 0) (π₁ (zget J i)) := by
    rw [moved i hi]
    exact below_after run.av edge (run.names i hi)
  obtain ⟨F₁,W,Z,result,one,two,spare⟩ := install next ok args lo room
  have suffix := Chain.cons (one.edge.trans two.edge) spare
  obtain ⟨B,front,_⟩ := suffix.split_add
  exact ⟨M,D,b,F₁,B,result,high,front⟩

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
