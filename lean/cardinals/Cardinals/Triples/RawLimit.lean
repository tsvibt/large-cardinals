module

public import Cardinals.Triples.RawRun

/-!
# One definable system of signs across a growing supply of names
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}
variable {tc : Test R ar N D C} {tasks : V → V → V} {f : V → V}

def positive (N a : V) (f : V → V) (x : V) :=
  ∃ i, Tokens.sat N (a+i) (f i) ⟪x,0⟫

theorem positive_def (N a : V) (df : ℒₒᵣ-function₁ f) :
    ℒₒᵣ-predicate (positive N a f) := by
  have := sat_vary N
  unfold positive
  apply Definable.exs
  apply DefinableRel₃.comp (P := Tokens.sat N)
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  · apply DefinableFunction₁.comp (F := f); infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

/-- Any two stages can be compared at their sum. -/
theorem Progress.positive_iff (p : Progress tc tasks f) (ok : Tokens.Legal N (a+i) x) :
    positive N a f x ↔ Tokens.sat N (a+i) (f i) ⟪x,0⟫ := by
  refine ⟨?_,fun hit => ⟨i,hit⟩⟩
  rintro ⟨j,hit⟩
  have good : Tokens.Legal N (a+j) x := by simpa only [pi₁_pair] using hit.1
  have later := (p.stable good i).mp hit
  rw [add_comm j i] at later
  exact (p.stable ok j).mpr ((same_sat good ok _ _).mp later)

/-- For every stage, every demand has a common realization of the
entire signed restriction of the one global predicate to that stage.
All requests at this stage are handled on the same page. -/
def Realized (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D : V)
    (C : Condition V m a) (P : V → Prop) :=
  ∀ i h k : V, ∃ (A : Trial V) (b : V) (F₀ : Page V) (Y : V),
    Realizes R N (restrict R ar N D (C.more le_rfl (show a ≤ a+i from le_self_add))) A D b F₀ ∧
    h ≤ A.h ∧ Chain A.t A.h (blocks A.h (k+1)) F₀.col Y ∧
    ∀ x, Tokens.Legal N (a+i) x →
      (P x ↔ Tokens.sat N (a+i) (Tokens.frame D b F₀.col F₀.names) ⟪x,0⟫) ∧
      (¬P x ↔ Tokens.sat N (a+i) (Tokens.frame D b F₀.col F₀.names) ⟪x,1⟫)

theorem Progress.realized (p : Progress tc tasks f) (size : Enough D N) :
    Realized R ar N D C (positive N a f) := by
  intro i h k
  have state := (live_iff tc size le_self_add _).mp (p.available i)
  obtain ⟨M,d,b,F₀,Y,run,high,path⟩ := state.2.2.2 h (k+1)
  have eq : d = D := run.seen.1.1
  subst d
  have bare : Realizes R N (restrict R ar N D
      (C.more le_rfl (show a ≤ a+i from le_self_add))) M D b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen.1,run.seen.2.1⟩
  have comp := exact_of_lock bare run.seen.2.2 path
  refine ⟨M,b,F₀,Y,bare,high,path,?_⟩
  intro x ok
  rw [p.positive_iff ok]
  exact comp x ok

/-- No separate recognition, openness or transition assumptions. The
tasks may be any arithmetic rule returning an internal set of signed
requests on the old names and the next address. See Progress.meets. -/
theorem growing_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (P : V → V) (req : ∀ d, RequestsAt N s m d (P d))
    (tasks : V → V → V) (dt : ℒₒᵣ-function₂ tasks) :
    ∃ (D : V) (f : V → V), Enough D N ∧ Progress (historyTest R ar D s m P req) tasks f ∧
      (ℒₒᵣ-predicate (positive N (s+1+m) f)) ∧
      Realized R ar N D (initial s m P req) (positive N (s+1+m) f) := by
  obtain ⟨D,v,act⟩ := active_in_model model R ar N s m P req
  have pos : 0 < s+1+m := (zero_le.trans_lt (lt_add_one s)).trans_le le_self_add
  obtain ⟨f,_,prog⟩ := iterate (historyTest R ar D s m P req) tasks dt act.1 pos act
  exact ⟨D,f,act.1,prog,positive_def _ _ prog.defined,prog.realized act.1⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
