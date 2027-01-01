module

public import Cardinals.Triples.BoundedRequest

/-!
# A numerical assignment in the payload of a ground trial

The first six coordinates retain the original height, length,
table data and marks. Split the free payload into an opaque part
and an array of numerical values. Tests of code p can inspect
the opaque part and numerical slots through p.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Bounded.Store
open IsMapping

/-- Replace just the last component of a nested pair. -/
def setTail : ℕ → M → M → M
  | 0, _, a => a
  | n+1, w, a => ⟪π₁ w,setTail n (π₂ w) a⟫

def tail : ℕ → M → M
  | 0, w => w
  | n+1, w => tail n (π₂ w)

theorem tail_set (n : ℕ) (w a : M) : tail n (setTail n w a) = a := by
  induction n generalizing w <;> simp [tail,setTail, *]

theorem set_set (n : ℕ) (w a b : M) : setTail n (setTail n w a) b = setTail n w b := by
  induction n generalizing w <;> simp [setTail, *]

theorem tail_def (n : ℕ) : ℒₒᵣ-function₁[M] (tail n) := by
  induction n with
  | zero => simp only [tail]; infer_instance
  | succ n ih =>
    simp only [tail]
    apply DefinableFunction₁.comp (F := tail n)
    infer_instance

def core (w : M) := setTail 7 w 0
def value (w i : M) := zget (tail 7 w) i

theorem value_def : ℒₒᵣ-function₂[M] value := by
  have := tail_def (M := M) 7
  have : ℒₒᵣ-function₂[M] zget := FFL.FirstOrder.Defined.to_definable ⟨zget_defined.df⟩
  unfold value
  definability

theorem room {n h l w : M} (ok : Ground.Room n h l w) (A : M) :
    Ground.Room n h l (setTail 7 w A) := by
  obtain ⟨H,L,g,e,s,B,y,u,v,t,rfl⟩ := ok
  refine ⟨H,L,g,e,s,B,⟪π₁ y,A⟫,u,v,t,?_⟩
  simp only [setTail,pi₁_pair,pi₂_pair]

def Local (test : M → M → Prop) :=
  ∀ w v p, core w = core v → (∀ i ≤ p, value v i = value w i) → test w p → test v p

/-- PA builds the whole array at once. The old entries below j
are copied even if j is externally nonstandard. -/
theorem update {n h l w : M} (ok : Ground.Room n h l w) (j x : M) :
    ∃ v, Ground.Room n h l v ∧ core w = core v ∧
      (∀ i < j, value v i = value w i) ∧ value v j = x := by
  let R (i y : M) := (i = j → y = x) ∧ (i ≠ j → y = value w i)
  have := value_def (M := M)
  have dr : ℒₒᵣ-relation R := by unfold R; definability
  have all (i : M) (_ : i < j+1) : ∃ y, R i y := by
    by_cases e : i = j
    · exact ⟨x,fun _ => rfl,fun h => (h e).elim⟩
    exact ⟨value w i,fun h => (e h).elim,fun _ => rfl⟩
  obtain ⟨A,hA⟩ := Code.Internal.array_choice dr all
  refine ⟨setTail 7 w A,room ok A,(set_set 7 w A 0).symm,?_,?_⟩
  · intro i hi
    rw [value,tail_set]
    exact (hA i (hi.trans (lt_add_one j))).2 hi.ne
  rw [value,tail_set]
  exact (hA j (lt_add_one j)).1 rfl

theorem preserve {n h l w g j : M} {test : M → M → Prop} {dt : ℒₒᵣ-relation test}
    (locality : Local test) (ok : Ground.Room n h l w) (fit : (Ground.trials n test dt).fits g w)
    (late : g ≤ j) (x : M) :
    ∃ v, Ground.Room n h l v ∧ (Ground.trials n test dt).fits g v ∧ core w = core v ∧
      (∀ i < j, value v i = value w i) ∧ value v j = x := by
  obtain ⟨v,hv,e,old,new⟩ := update ok j x
  exact ⟨v,hv,fun p hp => locality w v p e
    (fun i hi => old i (hi.trans_lt ((lt_of_mem hp).trans_le late))) (fit p hp),e,old,new⟩

end Bounded.Store

end Cardinals.Triples.Selection
end
