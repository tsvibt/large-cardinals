module

public import Cardinals.Triples.TreeInteraction
public import Cardinals.Triples.TreeFormulas

/-!
# Membership formulas for tree interaction

The enumeration is characterized by its members, including for raw
codes with no enumeration. The endpoint convention is built into the
root action. The interaction formula has only width and label as inputs.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace Cardinals.Triples.Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

def Shape.dfn : SetTheorySemisentence 2 :=
  f“s x. !isEmpty x ∨ !MaskCross.dfn (!mask.dfn x) (!len.dfn x) s”

instance Shape.defined : ℒₛₑₜ-relation[V] Shape via Shape.dfn :=
  ⟨fun _ => by simp [dfn, Shape, isEmpty_iff_eq_empty]⟩

def enumGraph.dfn : SetTheorySemisentence 2 :=
  f“g x. ∀ p, p ∈ g ↔ ∃ a, !MaskEnum.dfn a (!len.dfn x) (!mask.dfn x) ∧ p ∈ a”

instance enumGraph.defined : ℒₛₑₜ-function₁[V] enumGraph via enumGraph.dfn :=
  ⟨fun v => by simp [dfn, mem_ext_iff (x := v 0), mem_enumGraph]⟩

def rootAct.dfn : SetTheorySemisentence 4 :=
  f“z s x i. (i ∈ !len.dfn x ∧ z = !value.dfn (!enumGraph.dfn x) i) ∨
    (i ∉ !len.dfn x ∧ z = s)”

instance rootAct.defined : ℒₛₑₜ-function₃[V] rootAct via rootAct.dfn :=
  ⟨fun _ => by simp [dfn, rootAct, eq_ite_iff]⟩

def act.dfn : SetTheorySemisentence 4 :=
  f“z s x i. (!isEmpty x ∧ z = i) ∨ (¬!isEmpty x ∧ z = !rootAct.dfn s x i)”

instance act.defined : ℒₛₑₜ-function₃[V] act via act.dfn :=
  ⟨fun _ => by simp [dfn, act, isEmpty_iff_eq_empty, eq_ite_iff]⟩

def maskAt.dfn : SetTheorySemisentence 3 :=
  f“m s x. (!isEmpty x ∧ m = s) ∨ (¬!isEmpty x ∧ m = !mask.dfn x)”

instance maskAt.defined : ℒₛₑₜ-function₂[V] maskAt via maskAt.dfn :=
  ⟨fun _ => by simp [dfn, maskAt, isEmpty_iff_eq_empty, eq_ite_iff]⟩

def firstMove.dfn : SetTheorySemisentence 3 :=
  f“d s x. (!isEmpty x ∧ d = s) ∨
    (¬!isEmpty x ∧ d = !sInter.dfn (!sdiff.dfn s (!mask.dfn x)))”

instance firstMove.defined : ℒₛₑₜ-function₂[V] firstMove via firstMove.dfn :=
  ⟨fun _ => by simp [dfn, firstMove, isEmpty_iff_eq_empty, eq_ite_iff]⟩

def Interaction.dfn : SetTheorySemisentence 2 :=
  f“s x. ∀ b ∈ !domain.dfn (!rule.dfn x),
    (∀ i ∈ !succ.dfn (!len.dfn x),
      !act.dfn s (!child.dfn x b) (!rootAct.dfn s x i) =
        !rootAct.dfn s x (!act.dfn (!len.dfn x) b i)) ∧
    !firstMove.dfn s (!child.dfn x b) = !rootAct.dfn s x (!firstMove.dfn (!len.dfn x) b) ∧
    (∀ y, y ∈ !maskAt.dfn s (!child.dfn x b) ∧ y ∈ !mask.dfn x ↔
      ∃ i ∈ !len.dfn x, i ∈ !maskAt.dfn (!len.dfn x) b ∧ y = !rootAct.dfn s x i)”

instance Interaction.defined : ℒₛₑₜ-relation[V] Interaction via Interaction.dfn :=
  ⟨fun _ => by simp [dfn, Interaction, mem_inter_iff]⟩

end Cardinals.Triples.Trees
end
