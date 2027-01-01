module

public import Cardinals.Triples.RawLive

/-!
# Growing the domain by one address at every stage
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m s}

/-- The added address can always be filled, even if no requested
witness is possible. It may denote a previously named label. -/
theorem Active.pad (act : Active R ar N D C v) (pos : 0 < s) :
    ∃ w, Active R ar N D (C.more le_rfl (lt_add_one s).le) w ∧ Complete N s v w := by
  have op : Open R N (restrict R ar N D
      (added N v C (lt_add_one s).le (Tokens.book N m (s+1) ∅))) := by
    intro h k
    obtain ⟨M,d,b,F₀,Y,run,high,path⟩ := act.2.2.2 h k
    obtain ⟨I,start,last⟩ := append_value F₀.names s (zget F₀.names 0)
    have names : Names M (s+1) F₀.col I := by
      intro i hi
      rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
      · rw [start i lt]
        exact run.names i lt
      rw [last]
      exact run.names _ pos
    have old := rename_tail run start
    refine ⟨M,d,b,⟨F₀.col,F₀.codes,F₀.entries,I⟩,Y,
      ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,names,old.1,old.2,?_⟩,high,path⟩
    intro p hp
    simp at hp
  obtain ⟨w,next,same,_⟩ := (act.step_iff (lt_add_one s).le ∅).mp op
  exact ⟨w,next,same⟩

variable {C₀ : Condition V m a} (tc : Test R ar N D C₀)

def follows (i v w : V) := live tc (a+i+1) w ∧ Complete N (a+i) v w

theorem follows_def : ℒₒᵣ-relation₃ (follows tc) := by
  have := live_def tc
  have := complete_vary N
  unfold follows
  apply Definable.and
  · apply DefinableRel.comp (P := live tc)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := Complete N)
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  · infer_instance
  infer_instance

theorem follows_exists (size : Enough D N) (pos : 0 < a)
    (now : live tc (a+i) v) : ∃ w, follows tc i v w := by
  have step := (live_iff tc size le_self_add _).mp now
  obtain ⟨w,next,same⟩ := step.pad (pos.trans_le le_self_add)
  exact ⟨w,(live_iff tc size (le_self_add.trans (lt_add_one _).le) _).mpr next,same⟩

theorem follows_iff (size : Enough D N) (now : live tc (a+i) v) (S : V) :
    Open R N (restrict R ar N D (added N v (C₀.more le_rfl (show a ≤ a+i from le_self_add))
      (lt_add_one (a+i)).le (Tokens.book N m (a+i+1) S))) ↔
      ∃ w, follows tc i v w ∧ hits N (a+i+1) S w := by
  have step := (live_iff tc size le_self_add _).mp now
  rw [step.step_iff]
  apply exists_congr
  intro w
  have eq := live_iff tc size (le_self_add.trans (lt_add_one (a+i)).le) w
  unfold follows
  rw [eq,and_assoc]
  rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
