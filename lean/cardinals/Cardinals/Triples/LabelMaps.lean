module

public import Cardinals.Triples.LabelOrder

/-!
# A finite key for every word, uniformly in the trial

The graph is clipped to the carrier square. Its range is bounded
independently of the word length and code. Every valid word is
evaluated exactly on the carrier, including in nonstandard trials.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


def square (w : V) := carrier w ×ʰᶠ carrier w

instance square_def : ℒₒᵣ-function₁[V] square := by
  have : ℒₒᵣ-function₂[V] (· ×ʰᶠ ·) := FFL.FirstOrder.Defined.to_definable ⟨product_defined.df⟩
  unfold square
  apply DefinableFunction₂.comp (F := (· ×ʰᶠ ·)) <;>
    apply DefinableFunction₁.comp (F := carrier) <;> infer_instance

def Entry (w n u p : V) := Legal w p ∧ π₂ p = Internal.run n (graph w) u (π₁ p)

instance entry_def : ℒₒᵣ-relation₄[V] Entry := by
  unfold Entry
  apply Definable.and
  · apply DefinableRel.comp (P := Legal) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₄.comp (F := Internal.run)
  · infer_instance
  · apply DefinableFunction₁.comp (F := graph); infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

def code (w n u : V) : V :=
  Classical.epsilon (fun a : V => ∀ p, p ∈ a ↔ Entry w n u p)

variable {w n u p f x y : V}

theorem mem_code : p ∈ code w n u ↔ Entry w n u p := by
  have ar : ℒₒᵣ-predicate (Entry w n u) := by
    apply DefinableRel₄.comp (P := Entry) <;> infer_instance
  obtain ⟨a,h⟩ := finite_part ar (square w)
  have ex : ∃ a : V, ∀ i, i ∈ a ↔ Entry w n u i :=
    ⟨a,fun i => (h i).trans ⟨And.right,fun v =>
      ⟨lt_of_mem (mem_product_iff'.mpr v.1),v⟩⟩⟩
  exact Classical.epsilon_spec ex p

instance code_def : ℒₒᵣ-function₃[V] code := by
  have ar : ℒₒᵣ-relation₄[V] (fun a w n u => ∀ p, p ∈ a ↔ Entry w n u p) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := Entry) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = code (v 1) (v 2) (v 3) ↔ _
  constructor
  · intro eq z
    rw [eq,mem_code]
  intro h
  exact mem_ext fun z => (h z).trans mem_code.symm

theorem code_le (w n u : V) : code w n u ≤ square w :=
  le_of_subset fun _ h => mem_product_iff'.mpr (mem_code.mp h).1

theorem code_pair : ⟪x,y⟫ ∈ code w n u ↔
    x ∈ carrier w ∧ y ∈ carrier w ∧ y = Internal.run n (graph w) u x := by
  rw [mem_code]
  simp only [Entry,Legal,pi₁_pair,pi₂_pair,and_assoc]

theorem map_code (w n u : V) : IsMapping (code w n u) := by
  intro x hx
  obtain ⟨a,ha⟩ := mem_domain_iff.mp hx
  refine ⟨a,ha,fun b hb => ?_⟩
  exact (code_pair.mp hb).2.2.trans (code_pair.mp ha).2.2.symm

theorem lookup (t : Valid false (graph w) (unit w) (carrier w))
    (valid : ValidWord (carrier w) u n) (hx : x ∈ carrier w) :
    zget (code w n u) x = Internal.run n (graph w) u x :=
  (map_code w n u).zget_eq_of_mem (code_pair.mpr ⟨hx,closed t valid hx,rfl⟩)

def fixedThrough (w f : V) := ∀ i ∈ carrier w, leq w i (base w) → level w (zget f i) i
def active (w f : V) := fixedThrough w f ∧
  ∃ n u, ValidWord (carrier w) u n ∧ f = code w n u

instance active_def : ℒₒᵣ-relation[V] active := by
  unfold active fixedThrough
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := carrier); infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := leq)
      · infer_instance
      · infer_instance
      apply DefinableFunction₁.comp (F := base); infer_instance
    apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  iterate 2 apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := ValidWord)
    · apply DefinableFunction₁.comp (F := carrier); infer_instance
    all_goals infer_instance
  apply DefinableRel.comp (P := Eq)
  · infer_instance
  apply DefinableFunction₃.comp (F := code) <;> infer_instance

/-- The unbounded word quantifier in active can be removed from the
later slot checks by first making this single finite set. -/
def actions (w : V) : V := Classical.epsilon (fun A : V => ∀ f, f ∈ A ↔ active w f)

theorem mem_actions : f ∈ actions w ↔ active w f := by
  have ar : ℒₒᵣ-predicate (active w) := by
    apply DefinableRel.comp (P := active) <;> infer_instance
  obtain ⟨a,h⟩ := finite_part ar (square w + 1)
  have ex : ∃ a : V, ∀ i, i ∈ a ↔ active w i := by
    refine ⟨a,fun i => (h i).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
    obtain ⟨n,v,_,rfl⟩ := h.2
    exact lt_succ_iff_le.mpr (code_le _ _ _)
  exact Classical.epsilon_spec ex f

instance actions_def : ℒₒᵣ-function₁[V] actions := by
  have ar : ℒₒᵣ-relation[V] (fun a w => ∀ i, i ∈ a ↔ active w i) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel.comp (P := active) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = actions (v 1) ↔ _
  constructor
  · intro eq z
    rw [eq,mem_actions]
  intro h
  exact mem_ext fun z => (h z).trans mem_actions.symm

variable {t : Valid false (graph w) (unit w) (carrier w)} {b : Labels (carrier w)}

theorem eval_action (a : Action t b) (x : Labels (carrier w)) :
    zget (code w a.length a.code) x = (a.fn x).val :=
  lookup t a.allowed.1 x.property

theorem action_iff (hb : b.val = base w) :
    f ∈ actions w ↔ ∃ a : Action t b, f = code w a.length a.code := by
  rw [mem_actions]
  constructor
  · rintro ⟨fix,n,v,valid,rfl⟩
    refine ⟨⟨n,v,valid,?_⟩,rfl⟩
    intro x hx low
    rw [← lookup t valid hx]
    apply fix x hx
    rwa [leq,← hb]
  rintro ⟨a,rfl⟩
  refine ⟨?_,a.length,a.code,a.allowed.1,rfl⟩
  intro x hx low
  rw [lookup t a.allowed.1 hx]
  rw [leq,← hb] at low
  exact a.allowed.2 x hx low

end Cardinals.Triples.Code.Internal.LabelsPA
end
