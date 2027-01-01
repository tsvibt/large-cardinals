module

public import Cardinals.Triples.TreeInteractionFormula
public import Cardinals.Triples.TreeAgreement

/-!
# One parameter-free formula for a legal trajectory

The formula quantifies over the width recursion. Agreement at common
widths means the particular recursion chosen cannot affect its truth.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

def Law.dfn : SetTheorySemisentence 3 :=
  f“E s x. !MaskCross.dfn (!mask.dfn x) (!len.dfn x) s ∧ !Interaction.dfn s x ∧
    (∃ e, !isEmpty e ∧ !child.dfn x e = e) ∧
    (!mask.dfn x = !len.dfn x → ∀ b ∈ !domain.dfn (!rule.dfn x), !child.dfn x b = b) ∧
    !Prefixes.dfn E s x ∧ !ChildHom.dfn E s x”

instance Law.defined : ℒₛₑₜ-relation₃[V] (Law Interaction) via Law.dfn :=
  ⟨fun _ => by simp [dfn,Law,isEmpty_iff_eq_empty]⟩

def stage (E s x : V) := Admit s E (Law Interaction E s) (E ‘ s) x

def stage.dfn : SetTheorySemisentence 3 :=
  f“E s x. !isEmpty x ∨ !Raw.dfn E x ∧ !mask.dfn x ⊆ s ∧ !len.dfn x ∈ s ∧
    !Law.dfn E s x ∧ ∀ i ∈ !value.dfn E (!len.dfn x), !child.dfn x i ∈ !value.dfn E s”

instance stage.defined : ℒₛₑₜ-relation₃[V] stage via stage.dfn :=
  ⟨fun _ => by simp [dfn,stage,Admit,isEmpty_iff_eq_empty]⟩

def Forest.dfn : SetTheorySemisentence 2 :=
  f“I E. !IsOrdinal.dfn I ∧ ∀ s ∈ I, ∀ x, x ∈ !value.dfn E s ↔ !stage.dfn E s x”

instance Forest.defined :
    ℒₛₑₜ-relation[V] (fun I E => Forest I E Interaction) via Forest.dfn := by
  constructor
  intro v
  simp [dfn]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.ord,h.stage⟩⟩

def Runs.dfn : SetTheorySemisentence 6 :=
  f“s x i j k l. !firstMove.dfn s x = i ∧ !act.dfn s x i = j ∧
    !act.dfn s x j = k ∧ !act.dfn s x k = l ∧ i ∈ s ∧ j ∈ s ∧ k ∈ s ∧ l ∈ s”

instance Runs.defined : Defined (fun v : Fin 6 → V =>
    Runs (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) Runs.dfn :=
  ⟨fun _ => by simp [dfn,Runs]⟩

/-- d is the final ordinary point, not the endpoint of the extended action. -/
def row : SetTheorySemisentence 6 :=
  “d x i j k l. ∃ s, !isSucc s d ∧
    (∃ S, !isSucc S s ∧ ∃ E, !Forest.dfn S E ∧ ∃ X, !value.dfn X E s ∧ x ∈ X) ∧ !Runs.dfn s x i j k l”

theorem row_iff {d x i j k l : V} :
    (V ⊧/![d,x,i,j,k,l] row) ↔ Realized (succ d) x i j k l := by
  simp [row,Realized]

end Cardinals.Triples.Trees
end
