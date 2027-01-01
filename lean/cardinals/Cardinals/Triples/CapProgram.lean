module

public import Cardinals.Triples.CapAtom

/-!
# Compile formulas with a numerical atom that also tests the cutoff on positive parents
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

def mixed (a : V) := A.truth a ∨ inside A.w (π₁ a) (π₂ a)

theorem mixed_def : ℒₒᵣ-predicate (mixed A) := by
  have := A.truth_def
  unfold mixed
  apply Definable.or
  · exact A.truth_def
  apply DefinableRel₃.comp (P := inside)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

theorem mixed_move (x y : Labels (carrier A.w)) (a : V) (ha : A.K.valid x a)
    (f : Action A.t (point A.t A.B A.H)) (xy : A.t.table.le (f.fn x) y) (vy : y ≠ A.t.table.e) :
    mixed A (A.K.push f x y a) ↔ mixed A a := by
  refine or_congr (Cell.transport_arithmetic A.t 5 A.B A.H A.hb (plain V) A.h A.rel ha f xy vy) ?_
  rw [Trial.K,Cell.pairs,Cell.push_any,pi₁_pair,pi₂_pair]
  exact inside_move A ha.1 ha.2 f xy vy

def signs : Signs A.K (1+1) :=
  ⟨Cell.ordinary A.t 5 A.B A.H A.hb (plain V) A.h (mixed A) (mixed_def A) (mixed_move A),
   Cell.ordinary A.t 5 A.B A.H A.hb (plain V) A.h (fun u => ¬mixed A u)
    (Definable.not (mixed_def A)) (fun x y a h f xy vy => not_congr (mixed_move A x y a h f xy vy))⟩

theorem safe : Safe (twoQualified A.E A.high) (signs A) (0+1) := by
  apply Safe.weaken (mk := (show (0 : V) ≤ 0+1 from zero_le))
  apply Signs.literal A.two_lt
  intro _ _ _ _ _
  exact Iff.rfl

theorem increases : (signs A).Increasing (pairs (rel A)) := by
  have same {S u v : V} (col : Column A.t (1+1) S)
      (hu : A.K.valid (point A.t S 0) u) (hv : A.K.valid (point A.t S 0) v)
      (e : (pairs (rel A)).rel (point A.t S 0) u v) : mixed A u ↔ mixed A v := by
    have l := better A col hu.1 hv.1 e.1
    have r := better A col hu.2 hv.2 e.2
    unfold mixed inside
    rw [(numbers A col hu hv e).1,l.1,r.1,r.field Syntax.lt4.le]
  exact ⟨fun _ _ _ col hu hv e => (same col hu hv e).mp,
    fun _ _ _ col hu hv e => (not_congr (same col hu hv e)).mp⟩

/-- This replaces only the first literal. On pairs of numbers it still
implements the given arithmetic relation. -/
def Bank (N m b : V) :=
  Enough m N ∧ limit b = N ∧ Syntax.height b = A.h ∧ world (compile b) = A.w ∧ Room b ∧
    LiteralLaw (signs A) A.other m b ∧
    ∀ c n, c+n ≤ N → IsSemiformula ℒₛₑₜ n c → Verified A.E A.high m b c n

def Ordered (N D b : V) :=
  Bank A N D b ∧ ∀ c n, Fit b c n → IsSemiformula ℒₛₑₜ n c →
    Grows A.L (rel A) D b 11 12 c n

theorem build (N : V) :
    ∃ bound, ∀ A : Trial V, bound < A.h → Column A.t A.H A.B →
      ∃ D b, Ordered A N D b := by
  obtain ⟨bound,go⟩ := supply N
  refine ⟨bound,fun M high start => ?_⟩
  have six : (5+1 : V) ≤ 1+1+1+1+1+1 := by norm_num
  have ld := bounded_labels (Ground.pool M.t M.H M.B
    (Cell.policy M.t 5 M.B M.H M.hb (plain V) M.h)) M.t M.hb
  have f := safe M
  have g := Cell.predecessor_safe M.t 5 M.B M.H M.hb (plain V) M.h start M.high M.two_lt
  obtain ⟨D,size⟩ := enough N
  obtain ⟨d,one⟩ := ld.frame M.hb
  obtain ⟨T,fr⟩ := frames ld M.hb (width D N)
  have frameAll : ∀ n ≤ N, Frame (domain M.L (width D n)) (frameAt T D n) := by
    intro n hn
    apply fr
    unfold width
    rw [add_comm (D+1),add_comm (D+1)]
    exact add_le_add_left hn _
  let provider := fields M.E (answers (signs M) M.other) D M.h T d
  have dg : ℒₒᵣ-function₁ provider := fields_def M.E (answers_def (signs M) M.other) D M.h T d
  obtain ⟨b,packed⟩ := go M.h high (share provider) (share_def dg)
  have hw : world (compile b) = M.w := by
    rw [packed.trial_eq]
    have eq : share provider ⟪5,0⟫ = provider ⟪5,0⟫ := by norm_num [share,mux]
    exact eq.trans (field_world M.E _ _ _ _ _)
  have bank : Bank M N D b :=
    ⟨size,packed.1,packed.2.1,hw,packed.2.2.1,literals size f g frameAll packed hw,fun c n fit sf =>
      verify_trial six size start M.hb f g frameAll one packed hw packed.2.1 fit sf⟩
  exact ⟨D,b,bank,fun _ _ fit sf => packed_growth six size start M.hb f g frameAll one
    packed hw packed.2.1 (increases M) (second M) (self M) (arith M) fit sf⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
