module

public import Cardinals.Triples.RawLimit

/-!
# Cofinal requests with an explicit uniform rejection alternative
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

/-- Every requested positive or negative sign is present in P. -/
def Agreed (N t : V) (P : V → Prop) (S : V) :=
  ∀ p ∈ S, Tokens.Legal N t (π₁ p) ∧ (P (π₁ p) ↔ π₂ p = 0)

theorem Progress.agreed (p : Progress tc tasks f) (size : Enough D N)
    (hit : hits N (a+i) S (f i)) :
    Agreed N (a+i) (positive N a f) S := by
  have act := (live_iff tc size le_self_add _).mp (p.available i)
  obtain ⟨M,d,b,F₀,Y,eq,run,_,path⟩ := act.2.2.1
  have long : M.h ≤ blocks M.h 1 := by simpa only [zero_add] using height_blocks M.h 0
  intro y hy
  obtain ⟨x,z,rfl⟩ : ∃ x z, y = ⟪x,z⟫ := ⟨π₁ y,π₂ y,(pair_unpair y).symm⟩
  have ans := hit _ hy
  have ok : Tokens.Legal N (a+i) x := by simpa only [pi₁_pair] using ans.1
  rw [pi₁_pair,pi₂_pair,p.positive_iff ok]
  refine ⟨ok,?_,fun hz => by rwa [← hz]⟩
  intro yes
  by_contra ne
  rw [tag_normal,ite_eq_right ne,eq] at ans
  rw [eq] at yes
  exact Tokens.incompatible run ok path long yes ans

/-- A negative result excludes all assignments of the fresh address,
uniformly above a single pair of bounds for the current stage. -/
def Rejected (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D : V) (C : Condition V m a)
    (i v S : V) :=
  ∃ h k : V, ∀ (A : Trial V) (b : V) (F₀ : Page V) (Y I : V),
    Realizes R N (restrict R ar N D ((C.more le_rfl (show a ≤ a+i from le_self_add)).both
      (lock N m (a+i) v))) A D b F₀ →
    h ≤ A.h → Chain A.t A.h (blocks A.h k) F₀.col Y →
    Names A (a+i+1) F₀.col I → (∀ j < a+i, zget I j = zget F₀.names j) →
    ¬hits N (a+i+1) S (Tokens.frame D b F₀.col I)

theorem Progress.answer (p : Progress tc tasks f) (size : Enough D N) (i : V) :
    Agreed N (a+i+1) (positive N a f) (tasks i (f i)) ∨
      Rejected R ar N D C i (f i) (tasks i (f i)) := by
  have state := (live_iff tc size le_self_add _).mp (p.available i)
  rcases state.witnesses (lt_add_one (a+i)).le (tasks i (f i)) with
    ⟨w,hit,same,next⟩ | no
  · have yes := (p.meets size i).mpr (recover _ (project _ (tc.more le_self_add) next) same hit)
    left
    rw [add_assoc] at yes ⊢
    exact p.agreed size yes
  exact .inr no

def schedule (template : V → V → V → V) (i v : V) := template (π₁ i) i v

theorem schedule_def {template : V → V → V → V} (dt : ℒₒᵣ-function₃ template) :
    ℒₒᵣ-function₂ (schedule template) := by
  unfold schedule
  apply DefinableFunction₃.comp (F := template)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  infer_instance

/-- Template r is tried cofinally often, instantiated with the current
time and reference. Thus a dense requirement cannot be postponed forever. -/
theorem fair_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (P : V → V) (req : ∀ d, RequestsAt N s m d (P d))
    (template : V → V → V → V) (dt : ℒₒᵣ-function₃ template) :
    ∃ (D : V) (f : V → V) (B : V → Prop), Enough D N ∧
      Progress (historyTest R ar D s m P req) (schedule template) f ∧
      (ℒₒᵣ-predicate B) ∧ Realized R ar N D (initial s m P req) B ∧
      ∀ r l : V, ∃ i ≥ l,
        Agreed N (s+1+m+i+1) B (template r i (f i)) ∨
        Rejected R ar N D (initial s m P req) i (f i) (template r i (f i)) := by
  obtain ⟨D,f,size,p,defP,real⟩ :=
    growing_in_model model R ar N s m P req (schedule template) (schedule_def dt)
  refine ⟨D,f,_,size,p,defP,real,?_⟩
  intro r l
  refine ⟨⟪r,l⟫,le_pair_right _ _,?_⟩
  simpa only [schedule,pi₁_pair] using p.answer size ⟪r,l⟫

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
