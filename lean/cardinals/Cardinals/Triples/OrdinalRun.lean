module

public import Cardinals.Triples.Positive

/-! Ordinal recursion specified by a fixed formula on the previous graph and its next value. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.OrdinalRun

set_option maxHeartbeats 2000000

variable (W : Type*) [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

def Functional (σ : SetTheorySemisentence 2) : Prop :=
  ∀ f : W, Seq f → ∀ x y, (W ⊧/![f,x] σ) → (W ⊧/![f,y] σ) → x = y

def Total (σ : SetTheorySemisentence 2) : Prop :=
  ∀ f : W, Seq f → ∃ y, W ⊧/![f,y] σ

variable {W}

def Run (σ : SetTheorySemisentence 2) (f : W) : Prop :=
  Seq f ∧ ∀ b ∈ lh f, W ⊧/![f ↾ b, f ‘ b] σ

def runDef (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  f“f. !seq.dfn f ∧ ∀ b ∈ !lh.dfn f, !σ (!restrict.dfn f b) (!value.dfn f b)”

@[simp] theorem run_iff (σ : SetTheorySemisentence 2) (f : W) :
    (W ⊧/![f] (runDef σ)) ↔ Run σ f := by
  simp [Run,runDef]

instance run_defined (σ : SetTheorySemisentence 2) : ℒₛₑₜ-predicate[W] (Run σ) via runDef σ :=
  ⟨fun v => by simp [Run,runDef]⟩

instance run_definable (σ : SetTheorySemisentence 2) : ℒₛₑₜ-predicate[W] (Run σ) :=
  (run_defined σ).to_definable

variable {σ : SetTheorySemisentence 2} {f g x y a b : W}

theorem value_mem (hf : Seq f) (hb : b ∈ lh f) : ⟨b, f ‘ b⟩ₖ ∈ f := by
  have := hf.IsFunction
  exact (Positive.at_argument (IsFunction.mem_function f) (hf.lt_lh_iff.mp hb)).1

theorem value_of_mem (hf : Seq f) (h : ⟨b,x⟩ₖ ∈ f) : f ‘ b = x := by
  have := hf.IsFunction
  exact Positive.value_at h fun _ e => IsFunction.unique e h

theorem seq_before (hf : Seq f) (hb : b ∈ lh f) : Seq (f ↾ b) :=
  have := Seq.isOrdinal_of_mem_lh hb
  hf.restrict ((isOrdinal_lh _).transitive _ hb)

theorem lh_before (hf : Seq f) (hb : b ∈ lh f) : lh (f ↾ b) = b :=
  have := Seq.isOrdinal_of_mem_lh hb
  hf.lh_restrict ((isOrdinal_lh _).transitive _ hb)

namespace Run

theorem empty (σ : SetTheorySemisentence 2) : Run σ (∅ : W) := by
  simp [Run]

theorem restrict (hf : Run σ f) (o : IsOrdinal a) (sub : a ⊆ lh f) : Run σ (f ↾ a) := by
  refine ⟨hf.1.restrict sub,?_⟩
  rw [hf.1.lh_restrict sub]
  intro b hb
  have v : (f ↾ a) ‘ b = f ‘ b :=
    value_of_mem (hf.1.restrict sub) (kpair_mem_restrict_iff.mpr ⟨value_mem hf.1 (sub b hb),hb⟩)
  rw [v,restrict_restrict_of_subset (o.transitive b hb)]
  exact hf.2 b (sub b hb)

theorem before (hf : Run σ f) (hb : b ∈ lh f) : Run σ (f ↾ b) :=
  hf.restrict (Seq.isOrdinal_of_mem_lh hb) ((isOrdinal_lh _).transitive _ hb)

theorem extend (hf : Run σ f) (next : W ⊧/![f,x] σ) : Run σ (f ⁀' x) := by
  have s := hf.1.seqCons x
  refine ⟨s,?_⟩
  rw [Seq.lh_seqCons x hf.1]
  intro b hb
  have : IsFunction f := hf.1.IsFunction
  have cut : ∀ a : W, a ⊆ lh f → (f ⁀' x) ↾ a = f ↾ a := by
    intro a h
    exact restrict_insert_kpair_eq_restrict_of_not_mem (f := f) (x := lh f) (y := x) (A := a)
      fun m => mem_irrefl _ (h _ m)
  rcases mem_succ_iff.mp hb with rfl|hb
  · rw [cut _ (subset_refl _),IsFunction.restrict_eq_self f _ (subset_of_eq hf.1.domain_eq),
      value_of_mem s (lh_mem_seqCons f x)]
    exact next
  have ht := Seq.subset_seqCons f x _ (value_mem hf.1 hb)
  rw [cut _ ((isOrdinal_lh _).transitive _ hb),value_of_mem s ht]
  exact hf.2 b hb

end Run

end Cardinals.Triples.OrdinalRun
end
