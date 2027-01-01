module

public import Cardinals.Triples.MatrixPrefix

/-!
# Instructions for the arithmetic matrix

A program is ⟪trial,length,rows⟫. Row i is ⟪rank,frame,opcode,left,right⟫.
A frame consists of the valid pairs and a table of transports keyed by
the graph of an action, the two times and the assignment. The machine
can run on arbitrary data. Its semantic rules require correct inputs.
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

def world (p : V) := π₁ p

instance world_def : ℒₒᵣ-function₁[V] world := by
  unfold world
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

def len (p : V) := π₁ (π₂ p)

instance len_def : ℒₒᵣ-function₁[V] len := by
  unfold len
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def row (p i : V) := zget (π₂ (π₂ p)) i

instance row_def : ℒₒᵣ-function₂[V] row := by
  unfold row
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def dep (p i : V) := π₁ (row p i)

instance dep_def : ℒₒᵣ-function₂[V] dep := by
  unfold dep
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₂.comp (F := row) <;> infer_instance

def env (p i : V) := π₁ (π₂ (row p i))

instance env_def : ℒₒᵣ-function₂[V] env := by
  unfold env
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := row) <;> infer_instance

def op (p i : V) := π₁ (π₂ (π₂ (row p i)))

instance op_def : ℒₒᵣ-function₂[V] op := by
  unfold op
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := row) <;> infer_instance

def src (p i : V) := π₁ (π₂ (π₂ (π₂ (row p i))))

instance src_def : ℒₒᵣ-function₂[V] src := by
  unfold src
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := row) <;> infer_instance

def arg (p i : V) := π₂ (π₂ (π₂ (π₂ (row p i))))

instance arg_def : ℒₒᵣ-function₂[V] arg := by
  unfold arg
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := row) <;> infer_instance

def Ok (d x a : V) := ⟪x,a⟫ ∈ π₁ d

instance Ok_def : ℒₒᵣ-relation₃[V] Ok := by
  unfold Ok
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

def move (d f xy a : V) := zget (π₂ d) ⟪f,π₁ xy,π₂ xy,a⟫

instance move_def : ℒₒᵣ-function₄[V] move := by
  unfold move
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def cell (p i S a : V) := ⟪i,clip (world p) (dep p i) S,a⟫

instance cell_def : ℒₒᵣ-function₄[V] cell := by
  unfold cell
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₃.comp (F := clip)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
    infer_instance
  infer_instance

def Moved (w f r v : V) :=
  ∀ j ≤ r, level w (zget f (zget (π₁ v) j)) (zget (π₂ v) j)

instance Moved_def : ℒₒᵣ-relation₄[V] Moved := by
  unfold Moved
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def Bad (p M i v : V) :=
  ∃ f ∈ actions (world p), ∃ U, Clean (world p) (dep p i) U ∧
    Moved (world p) f (dep p i) ⟪π₁ v,U⟫ ∧
    cell p (src p i) U (move (env p i) f ⟪zget (π₁ v) 0,zget U 0⟫ (π₂ v)) ∈ M

instance Bad_def : ℒₒᵣ-relation₄[V] Bad := by
  unfold Bad
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := actions)
    apply DefinableFunction₁.comp (F := world); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := Clean)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := Moved)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₄.comp (F := cell)
    · infer_instance
    · apply DefinableFunction₂.comp (F := src) <;> infer_instance
    · infer_instance
    apply DefinableFunction₄.comp (F := move)
    · apply DefinableFunction₂.comp (F := env) <;> infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₂.comp (F := zget)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def existsArg (p M i v : V) :=
  ∃ z, Ok (arg p i) (zget (π₁ v) 0) z ∧ cell p (src p i) (π₁ v) ⟪π₂ v,z⟫ ∈ M

instance existsArg_def : ℒₒᵣ-relation₄[V] existsArg := by
  unfold existsArg
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := Ok)
    · apply DefinableFunction₂.comp (F := arg) <;> infer_instance
    · apply DefinableFunction₂.comp (F := zget)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₄.comp (F := cell)
    · infer_instance
    · apply DefinableFunction₂.comp (F := src) <;> infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  infer_instance

def step (p M i v : V) :=
  (op p i = 0 ∧ v ∈ src p i) ∨
  (op p i = 1 ∧ cell p (src p i) (π₁ v) (π₂ v) ∈ M) ∨
  (op p i = 2 ∧ cell p (src p i) (π₁ v) (π₂ v) ∈ M ∧
    cell p (arg p i) (π₁ v) (π₂ v) ∈ M) ∨
  (op p i = 3 ∧ ¬Bad p M i v) ∨
  (op p i = 4 ∧ existsArg p M i v)

instance step_def : ℒₒᵣ-relation₄[V] step := by
  unfold step
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := op) <;> infer_instance
      infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := src) <;> infer_instance
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := op) <;> infer_instance
      infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₄.comp (F := cell)
      · infer_instance
      · apply DefinableFunction₂.comp (F := src) <;> infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := op) <;> infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·))
      · apply DefinableFunction₄.comp (F := cell)
        · infer_instance
        · apply DefinableFunction₂.comp (F := src) <;> infer_instance
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₄.comp (F := cell)
      · infer_instance
      · apply DefinableFunction₂.comp (F := arg) <;> infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := op) <;> infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel₄.comp (P := Bad) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := op) <;> infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := existsArg) <;> infer_instance


end Cardinals.Triples.Code.Internal.MatrixPA
end
