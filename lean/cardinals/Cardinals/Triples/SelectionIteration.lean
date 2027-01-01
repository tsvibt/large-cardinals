module

public import Cardinals.Triples.InternalChains

/-!
# Arithmetic iteration for selection histories

The update may use an arbitrary arithmetic predicate, including openness.
Histories are coded inside the PA model by arrays. Array codes may differ,
but all entries through the requested stage are unique.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language IsMapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {f : M → M → M} {start n x y : M}

def History (f : M → M → M) (start n x : M) : Prop :=
  zget x 0 = start ∧ ∀ i < n, zget x (i+1) = f i (zget x i)

theorem history_def (df : ℒₒᵣ-function₂ f) (start : M) :
    ℒₒᵣ-relation (History f start) := by
  unfold History
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  · apply DefinableFunction₂.comp (F := f)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem history_exists (df : ℒₒᵣ-function₂ f) (start n : M) : ∃ x, History f start n x := by
  refine Descent.induction (P := fun j => ∃ x, History f start j x) ?_ ?_ ?_ n
  · have := history_def df start
    apply Definable.exs
    apply DefinableRel.comp (P := History f start) <;> infer_instance
  · obtain ⟨x,hx⟩ := Code.Internal.constant_array start 1
    exact ⟨x,hx 0 _root_.zero_lt_one,by simp⟩
  intro j ih
  obtain ⟨x,hx,step⟩ := ih
  obtain ⟨w,hw⟩ := Code.Internal.constant_array (f j (zget x j)) 1
  obtain ⟨z,first,last⟩ := Code.Internal.append_letters x (j+1) w 1
  refine ⟨z,(first 0 (by simp)).trans hx,?_⟩
  intro i hi
  rw [first i hi]
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with e | rfl
  · rw [first (i+1) (add_lt_add_left e _), step i e]
  · simpa using (last 0 _root_.zero_lt_one).trans (hw 0 _root_.zero_lt_one)

theorem History.agree (hx : History f start n x) (hy : History f start n y) :
    ∀ i ≤ n, zget x i = zget y i := by
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;>
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · exact fun _ => hx.1.trans hy.1.symm
  intro i ih hi
  have lt := lt_iff_succ_le.mpr hi
  rw [hx.2 i lt, hy.2 i lt, ih lt.le]

def run (f : M → M → M) (start n : M) : M :=
  Classical.epsilon (fun v => ∃ x, History f start n x ∧ v = zget x n)

theorem run_iff (df : ℒₒᵣ-function₂ f) (start n v : M) :
    v = run f start n ↔ ∃ x, History f start n x ∧ v = zget x n := by
  obtain ⟨x,hx⟩ := history_exists df start n
  have hr : ∃ y, History f start n y ∧ run f start n = zget y n :=
    Classical.epsilon_spec (show ∃ v, ∃ y, History f start n y ∧ v = zget y n from
      ⟨_,x,hx,rfl⟩)
  constructor
  · rintro rfl
    exact hr
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb,eq⟩ := hr
    exact (ha.agree hb n le_rfl).trans eq.symm

theorem History.at_run (hx : History f start n x) (df : ℒₒᵣ-function₂ f) {i : M} (hi : i ≤ n) :
    run f start i = zget x i :=
  ((run_iff df start i _).mpr ⟨x,⟨hx.1,fun j hj => hx.2 j (hj.trans_le hi)⟩,rfl⟩).symm

theorem run_zero (df : ℒₒᵣ-function₂ f) (start : M) : run f start 0 = start := by
  obtain ⟨x,hx⟩ := history_exists df start 0
  exact (hx.at_run df le_rfl).trans hx.1

theorem run_succ (df : ℒₒᵣ-function₂ f) (start n : M) :
    run f start (n+1) = f n (run f start n) := by
  obtain ⟨x,hx⟩ := history_exists df start (n+1)
  rw [hx.at_run df le_rfl, hx.2 n (lt_add_one n), hx.at_run df (lt_add_one n).le]

theorem run_def (df : ℒₒᵣ-function₂ f) (start : M) :
    ℒₒᵣ-function₁ (run f start) := by
  have := history_def df start
  have d : ℒₒᵣ-relation[M] (fun v n => ∃ x, History f start n x ∧ v = zget x n) := by
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := History f start) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  exact d.of_iff (fun v => run_iff df start (v 1) (v 0))

end Cardinals.Triples.Selection
end
