module

public import Cardinals.Triples.LabelMaps

/-!
# Checking the slot array in a single candidate

Layout of a label: ⟪top,observations,slots⟫. The observation field
is a bit set of bounded tuples. A slot entry is ⟪⟪action,time⟫,label⟫.
Only strict future entries are stored. Equality of times in the level
preorder returns the current label without a recursive lookup.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


def data (a : V) := π₁ (π₂ a)
def slots (a : V) := π₂ (π₂ a)

instance data_def : ℒₒᵣ-function₁[V] data := by
  unfold data
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance
instance slots_def : ℒₒᵣ-function₁[V] slots := by
  unfold slots
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def jump (w f x y a : V) := open Classical in
  if leq w y x then a else zget (slots a) ⟪f,y⟫

instance jump_def : Language.DefinableFunction₅ ℒₒᵣ (jump (V := V)) := by
  have ar : Language.Definable ℒₒᵣ (fun v : Fin 6 → V =>
      (leq (v 1) (v 4) (v 3) ∧ v 0 = v 5) ∨
      (¬leq (v 1) (v 4) (v 3) ∧ v 0 = zget (slots (v 5)) ⟪v 2,v 4⟫)) := by
    apply Definable.or
    · apply Definable.and
      · apply DefinableRel₃.comp (P := leq) <;> infer_instance
      apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₃.comp (P := leq) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₁.comp (F := slots); infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = jump (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  by_cases le : leq (v 1) (v 4) (v 3) <;> simp [jump,le]

def Live (w f x y : V) :=
  f ∈ actions w ∧ y ∈ carrier w ∧ (¬y = unit w) ∧ leq w (zget f x) y

def Fixes (w f x : V) :=
  ∀ i ∈ carrier w, (¬leq w x i) → level w (zget f i) i

def Composite (w f g c : V) :=
  ∀ i ∈ carrier w, zget c i = zget g (zget f i)

instance live_def : ℒₒᵣ-relation₄[V] Live := by
  unfold Live
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := actions); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₁.comp (F := unit); infer_instance
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance

instance fixes_def : ℒₒᵣ-relation₃[V] Fixes := by
  unfold Fixes
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance

instance composite_def : ℒₒᵣ-relation₄[V] Composite := by
  unfold Composite
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

/-- Test the whole slot array extensionally. In particular an unused
word code or a duplicate representation cannot carry extra information. -/
def Safe (w S x a : V) :=
  (∀ f y, Live w f x y → (¬leq w y x) → ⟪y,jump w f x y a⟫ ∈ S) ∧
  (∀ p, p ∈ slots a ↔ ∃ f y, Live w f x y ∧ (¬leq w y x) ∧
    p = ⟪⟪f,y⟫,jump w f x y a⟫) ∧
  (∀ f y, Live w f x y → Fixes w f x → jump w f x y a = jump w (code w 0 0) x y a) ∧
  ∀ f y g z c, Live w f x y → Live w g y z → c ∈ actions w → Composite w f g c →
    jump w g y z (jump w f x y a) = jump w c x z a

set_option maxHeartbeats 800000 in
instance safe_def : ℒₒᵣ-relation₄[V] Safe := by
  unfold Safe
  apply Definable.and
  · apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel₄.comp (P := Live) <;> infer_instance
    apply Definable.imp
    · apply Definable.not
      apply DefinableRel₃.comp (P := leq) <;> infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₅.comp (F := jump) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := slots); infer_instance
    apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Live) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₃.comp (P := leq) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel₄.comp (P := Live) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Fixes) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₅.comp (F := jump) <;> infer_instance
    apply DefinableFunction₅.comp (F := jump)
    · infer_instance
    · apply DefinableFunction₃.comp (F := code) <;> infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := actions); infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Composite) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₅.comp (F := jump)
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply DefinableFunction₅.comp (F := jump) <;> infer_instance

end Cardinals.Triples.Code.Internal.LabelsPA
end
