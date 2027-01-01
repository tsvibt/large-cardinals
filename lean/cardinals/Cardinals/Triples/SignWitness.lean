module

public import Cardinals.Triples.AssignmentLaws
public import Cardinals.Triples.InternalCommandsBound

/-!
# One name for every quantified question

The fixed-address idea is from Boyang Hu's LTF/DESCENT/TrialClauses.lean.
Here a name already in the fair selection suffices. Select the least good
one arithmetically, using the base name only when there is no such name.
No trial or cutoff occurs in the definition. This is a readout of the
history, not a fresh-name policy for extending a condition.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Names
variable (D : Names M) (A : Logic ℒₛₑₜ M)

/-- Index the question by environment, body and polarity.
Zero requests an example, one a counterexample. -/
def wants (i x : M) : Prop :=
  D.name x ∧ (A.sat (push x (π₁ i)) (π₁ (π₂ i)) ↔ π₂ (π₂ i) = 0)

theorem wants_def : ℒₒᵣ-relation (D.wants A) := by
  have := D.defined
  have := A.satDef
  have := push_def (M := M)
  unfold wants
  definability

def optionAt (i x : M) : Prop :=
  D.wants A i x ∨ (x = D.base ∧ ¬∃ y, D.wants A i y)

theorem optionAt_def : ℒₒᵣ-relation (D.optionAt A) := by
  have := D.wants_def A
  unfold optionAt
  definability

def slot (i : M) := Classical.epsilon (Least (D.optionAt A i))

theorem slot_least (i : M) : Least (D.optionAt A i) (D.slot A i) := by
  apply Classical.epsilon_spec
  apply least_arith
  · have := D.optionAt_def A
    apply DefinableRel.comp (P := D.optionAt A) <;> infer_instance
  by_cases h : ∃ x, D.wants A i x
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,.inl hx⟩
  exact ⟨D.base,.inr ⟨rfl,h⟩⟩

theorem slot_def : ℒₒᵣ-function₁ (D.slot A) := by
  have := D.optionAt_def A
  have graph : ℒₒᵣ-relation[M] (fun x i => Least (D.optionAt A i) x) := by
    unfold Least
    definability
  exact graph.of_iff (fun v => show v 0 = D.slot A (v 1) ↔ _ from
    ⟨fun eq => eq.symm ▸ D.slot_least A (v 1),fun h => h.unique (D.slot_least A _)⟩)

theorem slot_name (i : M) : D.name (D.slot A i) := by
  rcases (D.slot_least A i).1 with h | ⟨eq,_⟩
  · exact h.1
  rw [eq]
  exact D.named

theorem slot_get (i : M) (ok : ∃ x, D.wants A i x) : D.wants A i (D.slot A i) :=
  (D.slot_least A i).1.resolve_right (fun bad => bad.2 ok)

/-- The assignment for the designated instance, indexed by
the pair of the old environment and the body. -/
def instanceEnv (j i : M) := push (D.slot A ⟪π₁ i,π₂ i,j⟫) (π₁ i)

theorem instanceEnv_def (j : M) : ℒₒᵣ-function₁ (D.instanceEnv A j) := by
  have := D.slot_def A
  have := push_def (M := M)
  unfold instanceEnv
  definability

namespace Reads
variable {D A} {R : M → M → M → Prop} (a : D.Reads A R)
    {n p : M} (e : M)
include a

theorem at_example (hp : IsSemiformula ℒₛₑₜ (n+1) p) :
    A.sat e (qqExs p) ↔ A.sat (D.instanceEnv A 0 ⟪e,p⟫) p := by
  simp only [instanceEnv,pi₁_pair,pi₂_pair]
  rw [A.ex (a.ok n e) hp]
  constructor
  · rintro ⟨x,hx,yes⟩
    rw [a.binder] at yes
    have hit : D.wants A ⟪e,p,0⟫ x := by
      simp only [wants,pi₁_pair,pi₂_pair]
      exact ⟨(a.names x).mp hx,iff_of_true yes trivial⟩
    have good := (D.slot_get A ⟪e,p,0⟫ ⟨x,hit⟩).2
    simp only [pi₁_pair,pi₂_pair] at good
    exact good.mpr trivial
  intro yes
  exact ⟨_,(a.names _).mpr (D.slot_name A ⟪e,p,0⟫),by rw [a.binder]; exact yes⟩

theorem at_counterexample (hp : IsSemiformula ℒₛₑₜ (n+1) p) :
    A.sat e (qqAll p) ↔ A.sat (D.instanceEnv A 1 ⟪e,p⟫) p := by
  simp only [instanceEnv,pi₁_pair,pi₂_pair]
  rw [A.univ (a.ok n e) hp]
  constructor
  · intro all
    rw [← a.binder]
    exact all _ ((a.names _).mpr (D.slot_name A _))
  intro yes x hx
  rw [a.binder]
  by_contra no
  have hit : D.wants A ⟪e,p,1⟫ x := by
    simp only [wants,pi₁_pair,pi₂_pair]
    exact ⟨(a.names x).mp hx,iff_of_false no _root_.one_ne_zero⟩
  have good := (D.slot_get A ⟪e,p,1⟫ ⟨x,hit⟩).2
  simp only [pi₁_pair,pi₂_pair] at good
  exact _root_.one_ne_zero (good.mp yes)

end Reads
end Names

end Cardinals.Triples.Selection
end
