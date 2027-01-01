module

public import Cardinals.Triples.RawClip

/-!
# A single reference frame determines all legal answers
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

/-- There is no bound on x. Each illegal request is ignored. -/
def Complete (N s v w : V) :=
  ∀ x, Tokens.Legal N s x →
    (Tokens.sat N s v ⟪x,0⟫ ↔ Tokens.sat N s w ⟪x,0⟫) ∧
    (¬Tokens.sat N s v ⟪x,0⟫ ↔ Tokens.sat N s w ⟪x,1⟫)

theorem compare {P : V → Prop} {B T' I' : V}
    (first : Agrees P N s (stop D N s) (Tokens.frame D B T' I'))
    (other : Agrees P N s (stop D N s) (Tokens.frame D b T I)) :
    Complete N s (Tokens.frame D B T' I') (Tokens.frame D b T I) := by
  intro x hx
  obtain ⟨y,hy,ok,eq⟩ := normalize D hx
  rw [eq B T' I' 0,eq b T I 0,eq b T I 1,← (first y hy ok).1]
  exact other y hy ok

theorem reference_def (N s v : V) :
    ℒₒᵣ-predicate (fun x : V => Tokens.sat N s v ⟪x,0⟫) := by
  have := Tokens.sat_def N s
  apply DefinableRel.comp (P := Tokens.sat N s)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

variable {R : V → V → Prop} {C : Condition V m s}

/-- A reference is a real page. Its positive answers, and their complements,
are simultaneously realized at every pair of size demands. -/
theorem complete (arith : ℒₒᵣ-relation₃ (Tokens.room R N C)) (op : Open R N C)
    (fixed : ∀ (A : Trial V) (d b : V) (F₀ : Page V), Realizes R N C A d b F₀ → d = D) :
    ∃ v, Tokens.room R N C 0 1 v ∧ ∀ h k : V,
      ∃ (A : Trial V) (b : V) (F₀ : Page V) (Y : V),
        Realizes R N C A D b F₀ ∧ h ≤ A.h ∧ Chain A.t A.h (blocks A.h (k+1)) F₀.col Y ∧
        Complete N s v (Tokens.frame D b F₀.col F₀.names) := by
  obtain ⟨P,_,all⟩ := agreement arith op
  obtain ⟨M,d,b,F₀,Y,run,high,path,first⟩ := all (stop D N s) 0 0
  have eq := fixed M d b F₀ run
  subst d
  rw [zero_add] at path
  refine ⟨_,⟨M,D,b,F₀,Y,rfl,run,high,path⟩,?_⟩
  intro h k
  obtain ⟨A,e,B,F₁,Z,run',high',path',other⟩ := all (stop D N s) h k
  have eq' := fixed A e B F₁ run'
  subst e
  exact ⟨A,B,F₁,Z,run',high',path',compare first other⟩

theorem full_history (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N D s m : V) (P : V → V) (req : ∀ d, RequestsAt N s m d (P d)) (size : Enough D N) :
    ∃ v, Tokens.room R N (restrict R ar N D (initial s m P req)) 0 1 v ∧
      ∀ h k : V, ∃ (A : Trial V) (b : V) (F₀ : Page V) (Y : V),
        Realizes R N (restrict R ar N D (initial s m P req)) A D b F₀ ∧ h ≤ A.h ∧
        Chain A.t A.h (blocks A.h (k+1)) F₀.col Y ∧
        Complete N (s+1+m) v (Tokens.frame D b F₀.col F₀.names) :=
  complete (history_room R ar D s m P req size)
    (history_open R ar N D s m P req model size) (fun _ _ _ _ run => run.seen.1.1)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
