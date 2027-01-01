module

public import Cardinals.Triples.TreeWidths
public import Cardinals.Triples.TreeLaw

/-!
# Building the filter families and their operations

The local constructor only sees the preceding widths. Its cut tests
are absolute between that history and the completed width graph. Thus a
single graph suffices in the statements of the algebraic laws.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E D s t u I x y z i : V} {A : V → V → Prop}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

structure Forest (I E : V) (A : V → V → Prop) : Prop where
  ord : IsOrdinal I
  stage : ∀ s ∈ I, ∀ x, x ∈ E ‘ s ↔ Admit s E (Law A E s) (E ‘ s) x

theorem admit_change {L : V} [IsOrdinal s] (eq : ∀ r ∈ s, E ‘ r = D ‘ r)
    (h : Admit s E (Law A E s) L x) : Admit s D (Law A D s) L x := by
  refine h.imp id ?_
  rintro ⟨r,m,l,a,c⟩
  exact ⟨⟨r.1,r.2.1,r.2.2.trans (eq _ l)⟩,m,l,a.change eq,by rwa [← eq _ l]⟩

theorem forest_exists (ord : IsOrdinal I) (dA : ℒₛₑₜ-relation A) :
    ∃ E, Forest I E A := by
  obtain ⟨E,hf,dom,h⟩ := width_graph (Law A) (law_def dA) I ord
  refine ⟨E,ord,?_⟩
  intro s hs x
  have os := IsOrdinal.of_mem hs
  have eq : ∀ r ∈ s, (E ↾ s) ‘ r = E ‘ r := by
    intro r hr
    have rd : r ∈ domain E := by rw [dom]; exact ord.transitive _ hs _ hr
    obtain ⟨b,_,p⟩ := exists_of_mem_function (isFunction_iff.mp hf) _ rd
    have hf' : IsFunction (E ↾ s) := IsFunction.ofSubset E _ (restrict_subset E s)
    exact (Huge.value_eq (isFunction_iff.mp hf') (kpair_mem_restrict_iff.mpr ⟨p,hr⟩)).trans
      (Huge.value_eq (isFunction_iff.mp hf) p).symm
  rw [h _ hs]
  exact ⟨admit_change eq,admit_change (fun r hr => (eq r hr).symm)⟩

namespace Forest

variable (a : Forest I E A)
include a

theorem empty (hs : s ∈ I) : ∅ ∈ E ‘ s := (a.stage s hs _).mpr (.inl rfl)

theorem raw (hs : s ∈ I) (hx : x ∈ E ‘ s) (ne : x ≠ ∅) : Raw E x :=
  (((a.stage s hs _).mp hx).resolve_left ne).1

theorem len_mem (hs : s ∈ I) (hx : x ∈ E ‘ s) (ne : x ≠ ∅) : len x ∈ s :=
  (((a.stage s hs _).mp hx).resolve_left ne).2.2.1

theorem law (hs : s ∈ I) (hx : x ∈ E ‘ s) (ne : x ≠ ∅) : Law A E s x :=
  (((a.stage s hs _).mp hx).resolve_left ne).2.2.2.1

theorem child_mem (hs : s ∈ I) (hx : x ∈ E ‘ s) (ne : x ≠ ∅)
    (hi : i ∈ E ‘ (len x)) : child x i ∈ E ‘ s :=
  (((a.stage s hs _).mp hx).resolve_left ne).2.2.2.2 i hi

theorem ord_at (hs : s ∈ I) : IsOrdinal s := by
  have o := a.ord
  exact IsOrdinal.of_mem hs

theorem earlier (hs : s ∈ I) (ht : t ∈ s) : t ∈ I := a.ord.transitive _ hs _ ht

theorem within [IsOrdinal t] (hs : s ∈ I) (sub : t ⊆ s) : t ∈ I := by
  have os := a.ord_at hs
  exact (IsOrdinal.subset_iff.mp sub).elim (fun h => h.symm ▸ hs) (a.earlier hs)

/-- Restricting an old raw label at any larger width gives exactly the
same tree. No prior knowledge of padding or surjectivity is used. -/
theorem fixes (hs : s ∈ I) (st : s ⊆ t) (hx : x ∈ E ‘ s) : Cut E t x x := by
  refine descend (fun z => z ∈ E ‘ s → Cut E t z z) (by tree_def) ?_ x hx
  intro z ih hz
  by_cases ne : z = ∅
  · subst z; exact Cut.empty
  have r := a.raw hs hz ne
  have l := a.len_mem hs hz ne
  have cross := (a.law hs hz ne).1
  have sub := subset_trans cross.2.1 st
  have proper : mask z ∩ t ≠ t := by
    rw [inter_eq_left_of_subset sub]
    exact fun eq => cross.proper (subset_antisymm cross.2.1 (by rwa [eq]))
  have ol := cross.1
  refine Cut.intro (.inr ⟨r.root,.inr ⟨proper,r,(inter_eq_left_of_subset sub).symm,
    MaskPrefix.whole cross.orderType sub,st _ l,?_,?_⟩⟩)
  · rw [r.2.2]
  intro i hi
  exact ih _ (r.below hi) (a.child_mem hs hz ne hi)

theorem cut [IsOrdinal t] (hs : s ∈ I) (sub : t ⊆ s) (hx : x ∈ E ‘ s) :
    ∃ y ∈ E ‘ t, Cut E t x y := by
  have os := a.ord_at hs
  rcases IsOrdinal.subset_iff.mp sub with eq | lt
  · subst t
    exact ⟨x,hx,a.fixes hs (subset_refl s) hx⟩
  by_cases ne : x = ∅
  · subst x
    exact ⟨_,a.empty (a.earlier hs lt),Cut.empty⟩
  obtain ⟨y,hy,c⟩ := (a.law hs hx ne).2.2.2.2.1 t lt
  exact ⟨y,hy,c.1⟩

theorem product (hs : s ∈ I) (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s) :
    ∃ z ∈ E ‘ s, Product E x y z := by
  by_cases ne : x = ∅
  · subst x; exact ⟨y,hy,Product.unit⟩
  have os := a.ord_at hs
  have l := a.len_mem hs hx ne
  have ol := IsOrdinal.of_mem l
  obtain ⟨i,hi,c⟩ := a.cut hs (os.transitive _ l) hy
  exact ⟨_,a.child_mem hs hx ne hi,.inr ⟨ne,i,c,rfl⟩⟩

theorem zero (hs : s ∈ I) (hx : x ∈ E ‘ s) : Product E x ∅ ∅ := by
  by_cases h : x = ∅
  · subst x; exact Product.unit
  exact .inr ⟨h,_,Cut.empty,(a.law hs hx h).2.2.1.symm⟩

end Forest
end Cardinals.Triples.Trees
end

