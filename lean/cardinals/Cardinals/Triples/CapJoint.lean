module

public import Cardinals.Triples.CapSweep

/-!
# One simultaneous and exclusive comparison in every model of PA plus F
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
variable (A : Trial V)

namespace Window
variable {s C J I P Q E G R L O : V}

def numbered (D n I T u _a _d : V) :=
  ∀ i < width D n, A.Number T (zget I i) (item u i)

theorem numbered_def (D n I : V) : ℒₒᵣ-relation₄ (numbered A D n I) := by
  have := Named.Tokens.number_def A
  unfold numbered
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := A.Number)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

theorem carry_numbers (x y : State A D n) (path : State.Route x y)
    (old : numbered A D n I x.col x.tuple x.left x.right) :
    numbered A D n I y.col y.tuple y.left y.right := by
  induction path with
  | step s go =>
    intro i hi
    simp only [State.move,par,push_item _ _ _ _ _ hi]
    exact Common.transport A (old i hi) _ go.le go.dst.edge.target.start
  | trans _ _ first last => exact last (first old)

namespace State
variable {A : Trial V} (s : State A D n)

def Exact (b c : V) :=
  (s.answer b c 11 false ∧ s.answer b c 11 true ∧
    ¬s.answer b c 12 false ∧ ¬s.answer b c 12 true) ∨
  (s.answer b c 12 false ∧ s.answer b c 12 true ∧
    ¬s.answer b c 11 false ∧ ¬s.answer b c 11 true)

theorem exclusive (bank : Ordered A N D b) (bd : c+(n+1) ≤ N)
    (sf : IsSemiformula ℒₛₑₜ (n+1) c) (path : Chain A.t A.h (A.h+l) s.col W)
    (same : s.Same b c) : s.Exact b c := by
  have fit : Fit b c (n+1) := bd.trans bank.1.2.1.ge
  have cheap := ((bank.1.2.2.2.2.1 c fit.code).1).trans_eq bank.1.2.2.1
  have ok := s.compatible bank bd sf ((lt_iff_succ_le.mp cheap).trans le_self_add) path
  exact same.imp (fun h => ⟨h.1,h.2,fun z => ok.2 z h.2,ok.1 h.1⟩)
    (fun h => ⟨h.1,h.2,fun z => ok.1 z h.2,ok.2 h.1⟩)

end State

/-- The formula, tuple and support bounds can all be nonstandard.
The table and the two markers are common to every tested formula. -/
theorem joint (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N n I floor l : V) :
    ∃ (A : Trial V) (D b W : V) (s : State A D n),
      A.rel = R ∧ floor ≤ A.h ∧ Ordered A N D b ∧ Chain A.t A.h (A.h+l) s.col W ∧
      mixed A ⟪s.left,s.right⟫ ∧ ¬mixed A ⟪s.left,s.left⟫ ∧
      numbered A D n I s.col s.tuple s.left s.right ∧
      ∀ c, c+(n+1) ≤ N → IsSemiformula ℒₛₑₜ (n+1) c → s.Exact b c := by
  obtain ⟨M,D,b,S,O,U,T,W,p,f,eq,high,bank,L,seen⟩ :=
    in_model model R ar N floor I (fun h => remaining h (h+l) N)
  have past := Present.mono (y := point M.t S 0) (y' := point M.t T 0) seen
    (M.t.table.le_of_lt ((L.first.trans L.start).sep zero_le zero_le))
  have num : ℒₒᵣ-relation[V] (fun i x => M.Number T (zget I i) x) := by
    have := Named.Tokens.number_def M
    apply DefinableRel₃.comp (P := M.Number)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  obtain ⟨G,get⟩ := array_choice (n := width D n) num
    (fun i _ => M.number (T := T) past (get_le I i))
  obtain ⟨q,last,each⟩ := from_array G (width D n) 0
  have all (i) (hi : i < width D n) : M.Number T (zget I i) (item q i) := by
    rw [each i hi,add_zero]
    exact get i hi
  let a := M.L.extend (point M.t O 0) (point M.t T 0) p
  let d := M.L.push f (point M.t O 0) (point M.t T 0) p
  have pair : Paired M T a d :=
    ⟨S,O,U,p,f,⟨L.base,L.av,L.first,L.start,L.other,L.fixed,L.sends,L.valid,
      L.small,L.large,.nil L.start.target⟩,rfl,rfl⟩
  let x : State M D n := ⟨T,q,a,d,pair,⟨last,fun i hi => (all i hi).1⟩,
    fun i hi => (all i hi).2.1,
    fun i hi => below_base M L.av L.small (all i hi).1 (all i hi).2.2.1⟩
  obtain ⟨s,Z,path,nums,doneAt⟩ := x.sweep bank (numbered_def M D n I)
    (carry_numbers M) all L.tail
  refine ⟨M,D,b,Z,s,eq,high,bank,path,?_,?_,nums,fun c bd sf =>
    s.exclusive bank bd sf path (doneAt c bd sf)⟩
  · obtain ⟨_,_,_,_,_,h,ea,ed⟩ := s.pair
    rw [ea,ed]
    exact middle M h.first h.small h.large
  obtain ⟨_,_,_,_,_,h,ea,_⟩ := s.pair
  rw [ea]
  exact irreflexive M h.small

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
