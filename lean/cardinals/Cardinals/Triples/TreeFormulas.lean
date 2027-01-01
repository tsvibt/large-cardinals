module

public import Cardinals.Triples.TreeLaw

/-!
# Uniform formulas for tree labels and their structural laws

The width history E and each restriction certificate are sets in the
model. None of the formulas require parameters from a particular model.
In particular Cert uses a single graph p for all recursive calls.
-/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

def node.dfn : SetTheorySemisentence 4 :=
  f“x A r f. x = !kpair.dfn A (!kpair.dfn r f)”

instance node.defined : ℒₛₑₜ-function₃[V] node via node.dfn :=
  ⟨fun _ => by simp [dfn,node]⟩

def mask.dfn : SetTheorySemisentence 2 :=
  f“A x. A = !kpair.π₁.dfn x”

instance mask.defined : ℒₛₑₜ-function₁[V] mask via mask.dfn :=
  ⟨fun _ => by simp [dfn,mask]⟩

def len.dfn : SetTheorySemisentence 2 :=
  f“r x. r = !kpair.π₁.dfn (!kpair.π₂.dfn x)”

instance len.defined : ℒₛₑₜ-function₁[V] len via len.dfn :=
  ⟨fun _ => by simp [dfn,len]⟩

def rule.dfn : SetTheorySemisentence 2 :=
  f“f x. f = !kpair.π₂.dfn (!kpair.π₂.dfn x)”

instance rule.defined : ℒₛₑₜ-function₁[V] rule via rule.dfn :=
  ⟨fun _ => by simp [dfn,rule]⟩

def child.dfn : SetTheorySemisentence 3 :=
  f“y x i. y = !value.dfn (!rule.dfn x) i”

instance child.defined : ℒₛₑₜ-function₂[V] child via child.dfn :=
  ⟨fun _ => by simp [dfn,child]⟩

def Root.dfn : SetTheorySemisentence 1 :=
  f“x. x = !node.dfn (!mask.dfn x) (!len.dfn x) (!rule.dfn x) ∧ !IsFunction.dfn (!rule.dfn x)”

instance Root.defined : ℒₛₑₜ-predicate[V] Root via Root.dfn :=
  ⟨fun _ => by simp [dfn,Root]⟩

def Raw.dfn : SetTheorySemisentence 2 :=
  f“E x. !Root.dfn x ∧ !domain.dfn (!rule.dfn x) = !value.dfn E (!len.dfn x)”

instance Raw.defined : ℒₛₑₜ-relation[V] Raw via Raw.dfn :=
  ⟨fun _ => by simp [dfn,Raw,Root,and_assoc]⟩

def Cert.dfn : SetTheorySemisentence 3 :=
  f“E t p. ∀ x y, !kpair.dfn x y ∈ p →
    (!isEmpty x ∧ !isEmpty y) ∨ !Root.dfn x ∧ (
      (!inter.dfn (!mask.dfn x) t = t ∧ !isEmpty y) ∨
      (!inter.dfn (!mask.dfn x) t ≠ t ∧ !Raw.dfn E y ∧
        !mask.dfn y = !inter.dfn (!mask.dfn x) t ∧
        !MaskPrefix.dfn (!mask.dfn x) t (!len.dfn y) ∧ !len.dfn y ∈ t ∧
        !value.dfn E (!len.dfn y) ⊆ !domain.dfn (!rule.dfn x) ∧
        ∀ i ∈ !value.dfn E (!len.dfn y), !kpair.dfn (!child.dfn x i) (!child.dfn y i) ∈ p))”

instance Cert.defined : ℒₛₑₜ-relation₃[V] Cert via Cert.dfn :=
  ⟨fun _ => by simp [dfn,Cert,Clause,isEmpty_iff_eq_empty]⟩

def Cut.dfn : SetTheorySemisentence 4 :=
  f“E t x y. ∃ p, !Cert.dfn E t p ∧ !kpair.dfn x y ∈ p”

instance Cut.defined : ℒₛₑₜ-relation₄[V] Cut via Cut.dfn :=
  ⟨fun _ => by simp [dfn,Cut]⟩

def Product.dfn : SetTheorySemisentence 4 :=
  f“E x y z. (!isEmpty x ∧ z = y) ∨
    (¬ !isEmpty x ∧ ∃ i, !Cut.dfn E (!len.dfn x) y i ∧ z = !child.dfn x i)”

instance Product.defined : ℒₛₑₜ-relation₄[V] Product via Product.dfn :=
  ⟨fun _ => by simp [dfn,Product,isEmpty_iff_eq_empty]⟩

def AtWidth.dfn : SetTheorySemisentence 5 :=
  f“E s x y z. (!isEmpty x ∨ !len.dfn x ∈ s) ∧ !Product.dfn E x y z”

instance AtWidth.defined : Defined (fun v : Fin 5 → V =>
    AtWidth (v 0) (v 1) (v 2) (v 3) (v 4)) AtWidth.dfn :=
  ⟨fun _ => by simp [dfn,AtWidth,isEmpty_iff_eq_empty]⟩

def Commutes.dfn : SetTheorySemisentence 4 :=
  f“E t x y. !Cut.dfn E t x y ∧ ∀ b ∈ !domain.dfn (!rule.dfn x),
    (!isEmpty y ∧ ∃ c, !Cut.dfn E t b c ∧ !Cut.dfn E t (!child.dfn x b) c) ∨
    (¬ !isEmpty y ∧ !len.dfn y ∈ t ∧ ∃ i, !Cut.dfn E (!len.dfn y) b i ∧
      !Cut.dfn E t (!child.dfn x b) (!child.dfn y i))”

instance Commutes.defined : ℒₛₑₜ-relation₄[V] Commutes via Commutes.dfn :=
  ⟨fun _ => by simp [dfn,Commutes,isEmpty_iff_eq_empty]⟩

def Prefixes.dfn : SetTheorySemisentence 3 :=
  f“E s x. ∀ t ∈ s, ∃ y ∈ !value.dfn E t, !Commutes.dfn E t x y”

instance Prefixes.defined : ℒₛₑₜ-relation₃[V] Prefixes via Prefixes.dfn :=
  ⟨fun _ => by simp [dfn,Prefixes]⟩

def ChildHom.dfn : SetTheorySemisentence 3 :=
  “E s x. ∃ f D, !rule.dfn f x ∧ !domain.dfn D f ∧
    ∀ b ∈ D, ∀ c ∈ D, ∃ d ∈ D, !AtWidth.dfn E s b c d ∧
      ∃ u v w, !child.dfn u x b ∧ !child.dfn v x c ∧ !child.dfn w x d ∧
      !AtWidth.dfn E s u v w”

instance ChildHom.defined : ℒₛₑₜ-relation₃[V] ChildHom via ChildHom.dfn :=
  ⟨fun _ => by simp [dfn,ChildHom]⟩

end Cardinals.Triples.Trees
