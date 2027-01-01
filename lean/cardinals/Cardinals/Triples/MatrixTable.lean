module

public import Cardinals.Triples.MatrixCode

/-!
# Uniform evaluation, including internally long programs

The only data used for recursive queries is the cut at the current
row. This makes every program total. A reference to a later row,
or to the row under evaluation, never sees a positive bit.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


def stage (p v : V) := open Classical in
  if π₁ v < len p then π₁ v else len p

instance stage_def : ℒₒᵣ-function₂[V] stage := by
  have ar : ℒₒᵣ-relation₃[V] (fun a p v =>
      (π₁ v < len p ∧ a = π₁ v) ∨ (¬π₁ v < len p ∧ a = len p)) := by
    apply Definable.or
    · apply Definable.and
      · apply DefinableRel.comp (P := (· < ·))
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        apply DefinableFunction₁.comp (F := len); infer_instance
      apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := len); infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₁.comp (F := len); infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = stage (v 1) (v 2) ↔ _
  by_cases h : π₁ (v 2) < len (v 1) <;> simp [stage,h]

def passes (p M v : V) :=
  π₁ v < len p ∧ Clean (world p) (dep p (π₁ v)) (π₁ (π₂ v)) ∧
  Ok (env p (π₁ v)) (zget (π₁ (π₂ v)) 0) (π₂ (π₂ v)) ∧
  step p M (π₁ v) (π₂ v)

instance passes_def : ℒₒᵣ-relation₃[V] passes := by
  unfold passes
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := len); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Clean)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    · apply DefinableFunction₂.comp (F := dep)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Ok)
    · apply DefinableFunction₂.comp (F := env)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₂.comp (F := zget)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableRel₄.comp (P := step)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def bound (p i : V) := ⟪i,under (⟪dep p i,carrier (world p)⟫+1),π₁ (env p i)⟫

instance bound_def : ℒₒᵣ-function₂[V] bound := by
  unfold bound
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := under)
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
      apply DefinableFunction₁.comp (F := carrier)
      apply DefinableFunction₁.comp (F := world); infer_instance
    infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₂.comp (F := env) <;> infer_instance


theorem small (p M : V) : ∃ B, ∀ v, passes p M v → v < B := by
  have ar : ℒₒᵣ-relation[V] (fun i t => t = bound p i) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := bound) <;> infer_instance
  obtain ⟨B,hB⟩ := bounded_image ar (len p) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨B,fun v yes => ?_⟩
  obtain ⟨_,lt,rfl⟩ := hB _ yes.1
  have h : v ≤ bound p (π₁ v) := by
    have b := pair_le_pair (le_refl (π₁ v))
      (pair_le_pair (clean_le yes.2.1) (lt_of_mem_rng yes.2.2.1).le)
    rwa [pair_unpair,pair_unpair] at b
  exact h.trans_lt lt

def machine : Scheme V where
  stage := stage
  passes := passes
  stage_def := stage_def
  passes_def := passes_def
  small := small
  height p := by
    refine ⟨len p + 1, fun v => ?_⟩
    unfold stage
    split
    · exact lt_succ_iff_le.mpr (by assumption : π₁ v < len p).le
    exact lt_add_one _

def test (p i S a : V) := cell p i S a ∈ machine.table p

instance test_def : ℒₒᵣ-relation₄[V] test := by
  have := (machine (V := V)).table_def
  unfold test
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₄.comp (F := cell) <;> infer_instance
  apply DefinableFunction₁.comp (F := machine.table); infer_instance

def prior (p i : V) := machine.cut p (machine.table p) i

variable {p i j S a : V} {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}

theorem earlier (ji : j < i) (hi : i < len p) :
    cell p j S a ∈ prior p i ↔ test p j S a := by
  rw [prior,machine.mem_cut]
  exact and_iff_left (show stage p (cell p j S a) < i by
    simpa only [stage,cell,pi₁_pair,ite_eq_left (ji.trans hi)] using ji)

theorem no_forward (ij : i ≤ j) (hi : i < len p) :
    cell p j S a ∉ prior p i := by
  intro h
  have lt : stage p (cell p j S a) < i := (machine.mem_cut.mp h).2
  simp only [stage,cell,pi₁_pair] at lt
  split at lt
  · exact ij.not_gt lt
  exact hi.asymm lt

theorem equation (hi : i < len p) (c : Column t (dep p i) S)
    (ok : Ok (env p i) (zget S 0) a) :
    test p i S a ↔ step p (prior p i) i ⟪clip (world p) (dep p i) S,a⟫ := by
  rw [test,machine.correct p]
  change passes p (machine.cut p (machine.table p) (stage p (cell p i S a))) (cell p i S a) ↔ _
  simp only [passes,stage,cell,pi₁_pair,pi₂_pair,ite_eq_left hi]
  have o : Ok (env p i) (zget (clip (world p) (dep p i) S) 0) a := by
    rwa [get_clip c zero_le]
  exact (and_iff_right hi).trans ((and_iff_right (clean_clip c)).trans (and_iff_right o))

end Cardinals.Triples.Code.Internal.MatrixPA
end
