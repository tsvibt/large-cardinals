module

public import Cardinals.Triples.SelectLiteral

/-!
# A cutoff chosen before the F trial suffices for all formula codes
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

def Ordered (N D b : V) :=
  SelectionBank A N D b ∧ ∀ c n, Fit b c n → IsSemiformula ℒₛₑₜ n c →
    Grows A.L (rel A) D b 11 12 c n

theorem Ordered.window (fwd : Forward A.rel) (h : Ordered A N D b) :
    Window.Ordered A N D b := by
  unfold Ordered SelectionBank firstSigns at h
  rw [ite_eq_left fwd] at h
  exact h

theorem build (N : V) :
    ∃ bound, ∀ A : Trial V, bound < A.h → Column A.t A.H A.B →
      ∃ D b, Ordered A N D b := by
  obtain ⟨bound,go⟩ := supply N
  refine ⟨bound,fun M high start => ?_⟩
  have six : (5+1 : V) ≤ 1+1+1+1+1+1 := by norm_num
  have ld := bounded_labels (Ground.pool M.t M.H M.B
    (Cell.policy M.t 5 M.B M.H M.hb (plain V) M.h)) M.t M.hb
  have f := first_safe M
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
  let provider := fields M.E (answers (firstSigns M) M.other) D M.h T d
  have dg : ℒₒᵣ-function₁ provider := fields_def M.E (answers_def (firstSigns M) M.other) D M.h T d
  obtain ⟨b,packed⟩ := go M.h high (share provider) (share_def dg)
  have hw : world (compile b) = M.w := by
    rw [packed.trial_eq]
    have eq : share provider ⟪5,0⟫ = provider ⟪5,0⟫ := by norm_num [share,mux]
    exact eq.trans (field_world M.E _ _ _ _ _)
  have bank : SelectionBank M N D b :=
    ⟨size,packed.1,packed.2.1,hw,packed.2.2.1,literals size f g frameAll packed hw,fun c n fit sf =>
      verify_trial six size start M.hb f g frameAll one packed hw packed.2.1 fit sf⟩
  exact ⟨D,b,bank,fun _ _ fit sf => packed_growth six size start M.hb f g frameAll one
    packed hw packed.2.1 (first_increases M) (second M) (self M) (arith M) fit sf⟩

theorem budget (bank : Ordered A N D b) (fit : Fit b c (n+1+1))
    (sf : IsSemiformula ℒₛₑₜ (n+1+1) c) :
    rankAt b c ≤ allow b (c+1) ∧ 5+1 ≤ allow b (c+1) ∧
    allow b (c+1)+1+1 < A.h ∧ charge (allow b c) < A.h := by
  have next : Fit b (c+1) (n+1) := by
    unfold Fit at fit ⊢
    rwa [add_assoc c,add_comm (1 : V)]
  have room := bank.1.2.2.2.2.1
  have he := bank.1.2.2.1
  have six : (5+1 : V) ≤ 1+1+1+1+1+1 := by norm_num
  rw [← he]
  exact ⟨room.rank next.code (lt_add_one c),six.trans (room.six next sf (lt_add_one c)),
    room.high next.code,(room c fit.code).1⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
