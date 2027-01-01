module

public import Cardinals.Triples.TreeCut
public import Cardinals.Triples.MaskOrderCross

/-!
# Local filter-tree laws

A remains a parameter for the purely ordinal interaction tests. The
structural requirements, including the exact label equations at proper
and full prefixes and preservation of products by the child map, are
checked before admitting a node. Every family lookup is strictly earlier
than the width being built.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E D s t x y z w : V}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

/-- The same tree has the same product whenever both evaluations exist. -/
def Product (E x y z : V) : Prop :=
  (x = ∅ ∧ z = y) ∨ (x ≠ ∅ ∧ ∃ i, Cut E (len x) y i ∧ z = child x i)

instance product_def : ℒₛₑₜ-relation₄[V] Product := by unfold Product; tree_def

theorem Product.unit : Product E ∅ y y := .inl ⟨rfl,rfl⟩

theorem Product.unique (h : Product E x y z) (k : Product E x y w) : z = w := by
  rcases h with ⟨m,rfl⟩ | ⟨n,i,p,rfl⟩
  · exact (k.resolve_right (fun a => a.1 m)).2.symm
  obtain ⟨_,j,q,rfl⟩ := k.resolve_left (fun a => n a.1)
  rw [p.unique q]

def AtWidth (E s x y z : V) : Prop :=
  (x = ∅ ∨ len x ∈ s) ∧ Product E x y z

instance atWidth_def : ℒₛₑₜ-relation₅[V] AtWidth := by unfold AtWidth; tree_def

theorem AtWidth.change [os : IsOrdinal s] (eq : ∀ r ∈ s, E ‘ r = D ‘ r)
    (p : AtWidth E s x y z) : AtWidth D s x y z := by
  refine ⟨p.1,p.2.imp id ?_⟩
  rintro ⟨n,i,c,h⟩
  exact ⟨n,i,c.change (fun r hr => eq r (os.transitive _ (p.1.resolve_left n) r hr)),h⟩

def Commutes (E t x y : V) : Prop :=
  Cut E t x y ∧
  ∀ b ∈ domain (rule x), (y = ∅ ∧ ∃ c, Cut E t b c ∧ Cut E t (child x b) c) ∨
    (y ≠ ∅ ∧ len y ∈ t ∧ ∃ i, Cut E (len y) b i ∧ Cut E t (child x b) (child y i))

instance commute_def : ℒₛₑₜ-relation₄[V] Commutes := by unfold Commutes; tree_def

theorem Commutes.change [ot : IsOrdinal t] (eq : ∀ r ∈ t, E ‘ r = D ‘ r)
    (h : Commutes E t x y) : Commutes D t x y := by
  refine ⟨h.1.change eq,?_⟩
  intro b hb
  rcases h.2 b hb with ⟨m,c,p,q⟩ | ⟨n,l,i,p,q⟩
  · exact .inl ⟨m,c,p.change eq,q.change eq⟩
  exact .inr ⟨n,l,i,p.change (fun r hr => eq r (ot.transitive _ l _ hr)),q.change eq⟩

def ChildHom (E s x : V) : Prop :=
  ∀ b ∈ domain (rule x), ∀ c ∈ domain (rule x), ∃ d ∈ domain (rule x),
    AtWidth E s b c d ∧ AtWidth E s (child x b) (child x c) (child x d)

instance childHom_def : ℒₛₑₜ-relation₃[V] ChildHom := by unfold ChildHom; tree_def

def Prefixes (E s x : V) : Prop := ∀ t ∈ s, ∃ y ∈ E ‘ t, Commutes E t x y

instance prefixes_def : ℒₛₑₜ-relation₃[V] Prefixes := by unfold Prefixes; tree_def

/-- The argument A handles the ordinal-action equations at a node. -/
def Law (A : V → V → Prop) (E s x : V) : Prop :=
  MaskCross (mask x) (len x) s ∧ A s x ∧ child x ∅ = ∅ ∧
    (mask x = len x → ∀ b ∈ domain (rule x), child x b = b) ∧
    Prefixes E s x ∧ ChildHom E s x

variable {A : V → V → Prop}

theorem law_def (dA : ℒₛₑₜ-relation A) : ℒₛₑₜ-relation₃ (Law A) := by unfold Law; tree_def

theorem Law.change [os : IsOrdinal s] (eq : ∀ r ∈ s, E ‘ r = D ‘ r)
    (a : Law A E s x) : Law A D s x := by
  obtain ⟨m,r,e,o,p,h⟩ := a
  refine ⟨m,r,e,o,?_,?_⟩
  · intro t ht
    have ot := IsOrdinal.of_mem ht
    obtain ⟨y,hy,c⟩ := p t ht
    exact ⟨y,by rwa [← eq _ ht],c.change (fun i hi => eq i (os.transitive _ ht _ hi))⟩
  intro b hb c hc
  obtain ⟨i,hi,g,k⟩ := h b hb c hc
  exact ⟨i,hi,g.change eq,k.change eq⟩

end Cardinals.Triples.Trees
end

