module

public import Cardinals.Triples.TreeHom

/-!
# Raw padding and surjectivity

There is no change of code during padding. At a new prefix between the
old and new widths the root itself is the restriction. Its legality at
that prefix follows by width induction. Its children at the new width
are handled separately by induction on the raw tree.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E s t u I x y z : V} {A : V → V → Prop}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

def Stable (A : V → V → Prop) : Prop :=
  ∀ s t x : V, IsOrdinal s → IsOrdinal t → s ⊆ t → MaskCross (mask x) (len x) s →
    A s x → (∀ i ∈ domain (rule x), child x i = ∅ ∨
      MaskCross (mask (child x i)) (len (child x i)) s) → A t x

theorem AtWidth.pad (p : AtWidth E s x y z) (st : s ⊆ t) : AtWidth E t x y z :=
  ⟨p.1.imp_right (st _),p.2⟩

theorem ChildHom.pad (p : ChildHom E s x) (st : s ⊆ t) : ChildHom E t x := by
  intro b hb c hc
  obtain ⟨d,hd,i,j⟩ := p b hb c hc
  exact ⟨_,hd,i.pad st,j.pad st⟩

namespace Forest
variable (a : Forest I E A)
include a

theorem same_prefix (hs : s ∈ I) (st : s ⊆ t) (hx : x ∈ E ‘ s) (ne : x ≠ ∅) :
    Commutes E t x x := by
  have rs := a.len_mem hs hx ne
  have hi := a.earlier hs rs
  refine ⟨a.fixes hs st hx,?_⟩
  intro b hb
  rw [(a.raw hs hx ne).2.2] at hb
  exact .inr ⟨ne,st _ rs,_,a.fixes hi (subset_refl _) hb,
    a.fixes hs st (a.child_mem hs hx ne hb)⟩

theorem inner_pad (stable : Stable A) (ht : t ∈ I) (st : s ∈ t)
    (ih : ∀ u ∈ t, ∀ v ∈ u, E ‘ v ⊆ E ‘ u) : E ‘ s ⊆ E ‘ t := by
  have ot := a.ord_at ht
  have hs := a.earlier ht st
  have os := a.ord_at hs
  have sub := ot.transitive _ st
  refine descend (fun x => x ∈ E ‘ s → x ∈ E ‘ t) (by tree_def) ?_
  intro x children hx
  by_cases ne : x = ∅
  · subst x; exact a.empty ht
  have r := a.raw hs hx ne
  have d := a.len_mem hs hx ne
  obtain ⟨m,o,e,b,p,h⟩ := a.law hs hx ne
  have valid : A t x := by
    apply stable _ _ _ os ot sub m o
    intro i hi
    rw [r.2.2] at hi
    exact or_iff_not_imp_left.mpr fun q => (a.law hs (a.child_mem hs hx ne hi) q).1
  refine (a.stage _ ht x).mpr (.inr ⟨r,(m.pad sub).2.1,sub _ d,
    ⟨m.pad sub,valid,e,b,?_,h.pad sub⟩,fun i hi => children _ (r.below hi) (a.child_mem hs hx ne hi)⟩)
  intro u hu
  have ou := IsOrdinal.of_mem hu
  rcases IsOrdinal.mem_trichotomy u s with lt | eq | gt
  · exact p _ lt
  · subst u
    exact ⟨_,hx,a.same_prefix hs (subset_refl _) hx ne⟩
  exact ⟨_,ih _ hu _ gt _ hx,a.same_prefix hs (ou.transitive _ gt) hx ne⟩

/-- All earlier labels pad to all later widths as literally the same sets. -/
theorem pad (stable : Stable A) (ht : t ∈ I) (hs : s ∈ t) : E ‘ s ⊆ E ‘ t := by
  refine Huge.set_induction (fun v => v ∈ I → ∀ u ∈ v, E ‘ u ⊆ E ‘ v)
    (by tree_def) ?_ t ht s hs
  intro v ih hv u hu
  exact a.inner_pad stable hv hu (fun w hw => ih w hw (a.earlier hv hw))

theorem pad_le [IsOrdinal s] (stable : Stable A) (ht : t ∈ I) (sub : s ⊆ t) :
    E ‘ s ⊆ E ‘ t := by
  have ot := a.ord_at ht
  rcases IsOrdinal.subset_iff.mp sub with eq | lt
  · rw [eq]
  exact a.pad stable ht lt

theorem onto [IsOrdinal s] (stable : Stable A) (ht : t ∈ I) (sub : s ⊆ t) (hx : x ∈ E ‘ s) :
    ∃ y ∈ E ‘ t, Cut E s y x :=
  ⟨x,a.pad_le stable ht sub _ hx,a.fixes (a.within ht sub) (subset_refl s) hx⟩

/-- When both inputs come from a shorter width the product at the
larger width is the padded old product. -/
theorem pad_product (stable : Stable A) (ht : t ∈ I) (st : s ∈ t)
    (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s) (p : Product E x y z) :
    z ∈ E ‘ t ∧ AtWidth E t x y z := by
  have hs := a.earlier ht st
  refine ⟨a.pad stable ht st _ (a.product_mem hs hx hy p),?_,p⟩
  exact or_iff_not_imp_left.mpr fun ne => (a.ord_at ht).transitive _ st _ (a.len_mem hs hx ne)

end Forest
end Cardinals.Triples.Trees
end

