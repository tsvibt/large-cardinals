module

public import Cardinals.Triples.NamedBook
public import Cardinals.Triples.SelectionCommon

/-!
# A fair plan for compiled signs conditional on arithmetic recognition of frames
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

namespace Tokens
variable {R : V → V → Prop} {C : Condition V m s}

/-- The only trial-dependent information seen by the arithmetic token
test is the code of the tuple (D,b,T,I). The rest is existential. -/
def room (R : V → V → Prop) (N : V) (C : Condition V m s) (h k v : V) :=
  ∃ (A : Trial V) (D b : V) (F₀ : Page V) (Y : V),
    v = frame D b F₀.col F₀.names ∧ Realizes R N C A D b F₀ ∧ h ≤ A.h ∧
    Chain A.t A.h (blocks A.h k) F₀.col Y

theorem room_shrink (hi : i ≤ h) (hj : j ≤ k) (ok : room R N C h k v) : room R N C i j v := by
  obtain ⟨M,D,b,F₀,Y,eq,run,high,chain⟩ := ok
  have le : blocks M.h j ≤ blocks M.h k := mul_le_mul_of_nonneg_left hj zero_le
  obtain ⟨W,path,_⟩ := chain.split_at le
  exact ⟨M,D,b,F₀,W,eq,run,hi.trans high,path⟩

def solved (x _S U : V) := ⟪x,0⟫ ∈ U ∨ ⟪x,1⟫ ∈ U

theorem solved_def : ℒₒᵣ-relation₃[V] solved := by
  unfold solved
  apply Definable.or
  all_goals
    apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance

variable (arith : ℒₒᵣ-relation₃ (room R N C))

def plan : Plan V where
  room := room R N C
  sat := sat N s
  roomDef := arith
  satDef := sat_def N s
  shrink := room_shrink
  solved := solved
  solvedDef := solved_def

theorem plan_iff (S : V) : (plan arith).Open S ↔ Open R N (C.both (book N m s S)) := by
  constructor
  · intro op h k
    obtain ⟨v,⟨M,D,b,F₀,Y,rfl,run,high,path⟩,all⟩ := op h k
    exact ⟨M,D,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
      run.seen,(book_iff run S).mpr all⟩,high,path⟩
  intro op h k
  obtain ⟨M,D,b,F₀,Y,run,high,path⟩ := op h k
  have old : Realizes R N C M D b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen.1⟩
  exact ⟨_,⟨M,D,b,F₀,Y,rfl,old,high,path⟩,(book_iff old S).mp run.seen.2⟩

theorem start (op : Open R N C) : (plan arith).Open ∅ := by
  apply ((plan arith).open_empty).mpr
  intro h k
  obtain ⟨M,D,b,F₀,Y,run,high,path⟩ := op h k
  exact ⟨_,M,D,b,F₀,Y,rfl,run,high,path⟩

/-- Fixed name supply. No restriction to externally standard formula
depths, codes, stage numbers or numbers of selected requests. -/
theorem total (op : Open R N C) (ok : Legal N s x) :
    (plan arith).selected ∅ ⟪x,0⟫ ∨ (plan arith).selected ∅ ⟪x,1⟫ := by
  have dense (S : V) (hs : (plan arith).Open S) (_ : Cardinals.Triples.Selection.Extends ∅ S) :
      ∃ U, (plan arith).option x S U := by
    obtain ⟨z,hz,next⟩ := extend ((plan_iff arith S).mp hs) ok
    refine ⟨insert ⟪x,z⟫ S,fun _ hp => mem_bitInsert_iff.mpr (.inr hp),
      (plan_iff arith _).mpr next,?_⟩
    rcases hz with rfl | rfl
    · exact .inl (mem_bitInsert_iff.mpr (.inl rfl))
    exact .inr (mem_bitInsert_iff.mpr (.inl rfl))
  obtain ⟨i,hit⟩ := (plan arith).fair (r := x) (t := ∅) (start arith op) (by simp) dense
  exact Or.imp (fun h => ⟨i+1,h⟩) (fun h => ⟨i+1,h⟩) hit

theorem joint (op : Open R N C) (x u : V) (sel : ∀ i < u, (plan arith).selected ∅ (zget x i))
    (h k : V) :
    ∃ (A : Trial V) (D b : V) (F₀ : Page V) (Y : V),
      Realizes R N C A D b F₀ ∧ h ≤ A.h ∧ Chain A.t A.h (blocks A.h k) F₀.col Y ∧
      ∀ i < u, sat N s (frame D b F₀.col F₀.names) (zget x i) := by
  obtain ⟨v,⟨M,D,b,F₀,Y,rfl,run,high,path⟩,hit⟩ :=
    (plan arith).common_array (start arith op) x u sel h k
  exact ⟨M,D,b,F₀,Y,run,high,path,hit⟩

/-- Two incompatible tags cannot occur even on different stages of the
same schedule. Bring them to one trial and compare the canonical tuples. -/
theorem exclusive (op : Open R N C) (ok : Legal N s x) :
    (plan arith).selected ∅ ⟪x,0⟫ ↔ ¬(plan arith).selected ∅ ⟪x,1⟫ := by
  refine ⟨?_,fun no => (total arith op ok).resolve_right no⟩
  intro left right
  let u := ⟪x,(0 : V)⟫
  let v := ⟪x,(1 : V)⟫
  obtain ⟨w,⟨M,D,b,F₀,Y,rfl,run,_,path⟩,all⟩ :=
    (plan arith).common_below (start arith op) (u+v+1) 0 (0+1)
  have pos : sat N s (frame D b F₀.col F₀.names) ⟪x,0⟫ :=
    all u (le_self_add.trans_lt (lt_add_one _)) left
  have neg : sat N s (frame D b F₀.col F₀.names) ⟪x,1⟫ :=
    all v (le_add_self.trans_lt (lt_add_one _)) right
  exact incompatible run ok path (height_blocks M.h 0) pos neg

end Tokens

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
