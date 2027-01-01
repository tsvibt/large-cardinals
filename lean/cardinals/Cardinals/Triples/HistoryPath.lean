module

public import Cardinals.Triples.HistoryTransferCode

/-!
# Taking one installation interval from a long path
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

theorem portion (path : Path A.t A.h y x) (hi : i+k ≤ y) :
    Chain A.t A.h k (zget x i) (zget x (i+k)) := by
  have d : ℒₒᵣ-relation[V] (fun j a => a = zget x (i+j)) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  obtain ⟨C,hC⟩ := array_choice (n := k+1) d (fun _ _ => ⟨_,rfl⟩)
  have f (j) (hj : j ≤ k) : zget C j = zget x (i+j) := hC j (le_iff_lt_succ.mp hj)
  refine ⟨C,⟨?_,?_⟩,by simpa using f 0 zero_le,f k le_rfl⟩
  · intro j hj
    rw [f j hj]
    exact path.1 _ ((add_le_add_right hj i).trans hi)
  intro j u ju uk
  rw [f j (ju.le.trans uk),f u uk]
  exact path.2 _ _ (add_lt_add_right ju i) ((add_le_add_right uk i).trans hi)

theorem origin (path : Path A.t A.h y x) (hi : i ≤ y)
    (start : Edge A.t A.h T (zget x 0)) : Edge A.t A.h T (zget x i) := by
  rcases (show 0 ≤ i from zero_le).eq_or_lt with rfl | pos
  · exact start
  exact start.trans (path.2 _ _ pos hi)

theorem cut_exists (av : Available A.t A.H A.h A.B T)
    (start : Edge A.t A.h T (zget x 0)) (path : Path A.t A.h (span A.h m l) x)
    (hi : i < m) :
    ∃ X, Available A.t A.H A.h A.B X ∧ Edge A.t A.h X (pastAt A.h x i) ∧
      ∀ j < i, Edge A.t A.h (pastAt A.h x j) X := by
  rcases zero_or_succ i with rfl | ⟨k,rfl⟩
  · refine ⟨T,av,?_,?_⟩
    · rw [pastAt,tick_zero]; exact start
    exact fun _ bad => (bad.not_ge zero_le).elim
  have bound := inside A.h l hi.le
  have mid := (after_site A.h k).le.trans bound
  refine ⟨putAt A.h x k,av.next (origin A path mid start),
    path.2 _ _ (after_site A.h k) bound,?_⟩
  intro j hj
  exact path.2 _ _ ((tick_mono A.h (lt_succ_iff_le.mp hj)).trans_lt (before_site A.h k)) mid

def Window (N D b x i : V) :=
  OnTrial A N D b (pastAt A.h x i) (putAt A.h x i) (pastAt A.h x (i+1)) ∧
    ∃ X, (∀ j < i, Edge A.t A.h (pastAt A.h x j) X) ∧
      Located A N D b X (pastAt A.h x i) (putAt A.h x i)

theorem interval (bank : Ordered A N D b) (baseCol : Column A.t A.H A.B)
    (av : Available A.t A.H A.h A.B T)
    (start : Edge A.t A.h T (zget x 0)) (path : Path A.t A.h (span A.h m l) x)
    (hi : i < m) :
    Window A N D b x i := by
  have next := lt_iff_succ_le.mp hi
  have endOk := inside A.h l next
  have fit := (after_site A.h i).le.trans endOk
  have eq : site A.h i = tick A.h i+1+1+frontSize A.h := by
    unfold site
    rw [← add_assoc,← add_assoc]
  have full : tick A.h i+1+1+frontSize A.h ≤ span A.h m l := eq ▸ fit
  have two : tick A.h i+1+1 ≤ span A.h m l := le_self_add.trans full
  obtain ⟨C,active,early,old⟩ := cut_exists A av start path hi
  have one := path.2 _ _ (lt_add_one (tick A.h i)) (le_self_add.trans two)
  have step := path.2 _ _ (lt_add_one (tick A.h i+1)) two
  have front := portion A path full
  rw [← eq] at front
  have read : site A.h i+(cost A.h+1) ≤ span A.h m l := by
    rw [← tick_next]; exact endOk
  have move := portion A path read
  rw [← tick_next] at move
  have room : tick A.h (i+1)+(cost A.h+1) ≤ span A.h m l := by
    unfold span
    exact (add_le_add_left (tick_mono A.h next) _).trans (add_le_add_right le_self_add _)
  obtain ⟨trial,loc⟩ :=
    install_cut A bank baseCol active early one step front move (portion A path room)
  exact ⟨trial,C,old,loc⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
