module

public import Cardinals.Triples.TreeImage

/-!
# Admission of the image node

Induction on the prefix width is internal to the membership model.
The proof uses literal equality of the restricted children, including
when the restricted mask is full or is an initial segment.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees.Image
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {I E s t u x y z i b q w : V}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

variable (h : Image E s x) (a : Forest I E Interaction)
include h a

theorem slice_child [IsOrdinal t] (hs : s ∈ I) (ts : t ⊆ s)
    (v : Slice E t x y) (hb : b ∈ E ‘ (len y)) : child y b ∈ E ‘ t := by
  have os := a.ord_at hs
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have sub := v.2.2.1.le_length h.cross.orderType
  have hb' := a.pad_le interaction_stable (a.earlier hs h.cross.lt) sub b hb
  exact a.cut_mem hs ts (h.children b hb') (v.2.2.2 b hb)

/-- Rᵤ(Cₜ(b)) = Rᵤ(J(R_q b)), also at gaps in the enumeration. -/
theorem down [ot : IsOrdinal t] [IsOrdinal u] (hs : s ∈ I) (ts : t ⊆ s) (ut : u ⊆ t)
    (v : Slice E t x y) (p : MaskPrefix (mask x) u q)
    (hb : b ∈ E ‘ (len y)) (c : Cut E q b i) (d : Cut E u (child x i) w) :
    Cut E u (child y b) w := by
  have os := a.ord_at hs
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have sub := v.2.2.1.le_length h.cross.orderType
  have hb' := a.pad_le interaction_stable (a.earlier hs h.cross.lt) sub b hb
  have direct := h.natural (subset_trans ut ts) p hb' c d
  obtain ⟨w',_,k⟩ := a.cut (a.within hs ts) ut (h.slice_child a hs ts v hb)
  exact ((v.2.2.2 b hb).comp k ut).unique direct ▸ k

theorem proper [ot : IsOrdinal t] [ou : IsOrdinal u]
    (hs : s ∈ I) (ts : t ⊆ s) (ut : u ⊆ t)
    (v : Slice E t x y) (p : Slice E u x z) (ne : mask x ∩ u ≠ u) :
    Commutes E u y z := by
  have os := a.ord_at hs
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have op := p.2.2.1.1
  have hr := a.earlier hs h.cross.lt
  have hq := a.within hr (v.2.2.1.le_length h.cross.orderType)
  have le := p.2.2.1.mono v.2.2.1 ut
  have sub := a.pad_le interaction_stable hq le
  have pu := (h.cross.clip p.2.2.1 (subset_trans ut ts) ne).lt
  have eq : mask y ∩ u = mask x ∩ u := by
    rw [v.2.1,inter_assoc,inter_eq_right_of_subset ut]
  constructor
  · apply Cut.intro
    refine .inr ⟨v.1.root,.inr ⟨by rwa [eq],p.1,p.2.1.trans eq.symm,?_,pu,?_,?_⟩⟩
    · rw [v.2.1]
      exact p.2.2.1.nested ut
    · rwa [v.1.2.2]
    intro i hi
    exact h.down a hs ts ut v p.2.2.1 (sub _ hi)
      (a.fixes (a.within hq le) (subset_refl _) hi) (p.2.2.2 i hi)
  intro b hb
  rw [v.1.2.2] at hb
  obtain ⟨i,hi,c⟩ := a.cut hq le hb
  exact .inr ⟨p.1.ne,pu,i,c,h.down a hs ts ut v p.2.2.1 hb c (p.2.2.2 i hi)⟩

theorem full [ot : IsOrdinal t] [ou : IsOrdinal u]
    (hs : s ∈ I) (ts : t ⊆ s) (ut : u ⊆ t)
    (v : Slice E t x y) (eq : mask x ∩ u = u) : Commutes E u y ∅ := by
  have os := a.ord_at hs
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have p : MaskPrefix (mask x) u u :=
    ⟨ou,by rw [eq]; exact (MaskEnum.initial _).orderType⟩
  have m := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (p.le_length h.cross.orderType))
  have sub : u ⊆ mask x := fun j hj =>
    (mem_inter_iff.mp (show j ∈ mask x ∩ u by rwa [eq])).1
  refine ⟨Cut.full v.1.root (by rw [v.2.1,inter_assoc,inter_eq_right_of_subset ut,eq]),?_⟩
  intro b hb
  rw [v.1.2.2] at hb
  have hq := a.within (a.earlier hs h.cross.lt) (v.2.2.1.le_length h.cross.orderType)
  obtain ⟨i,hi,c⟩ := a.cut hq (p.mono v.2.2.1 ut) hb
  refine .inl ⟨rfl,i,c,h.down a hs ts ut v p hb c ?_⟩
  rw [h.fixed _ m sub _ hi]
  exact a.fixes (a.within hs (subset_trans ut ts)) (subset_refl _) hi

theorem hom [ot : IsOrdinal t] (hs : s ∈ I) (ts : t ⊆ s)
    (v : Slice E t x y) (qt : len y ∈ t) : ChildHom E t y := by
  have os := a.ord_at hs
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have ht := a.within hs ts
  have hq := a.earlier ht qt
  have hr := a.earlier hs h.cross.lt
  have sub := a.pad_le interaction_stable hr (v.2.2.1.le_length h.cross.orderType)
  intro b hb c hc
  rw [v.1.2.2] at hb hc
  obtain ⟨d,hd,p⟩ := a.product hq hb hc
  have lift := h.product b (sub _ hb) c (sub _ hc) d p
  have prod := a.cut_product hs ts (h.children b (sub _ hb)) (h.children c (sub _ hc))
    lift (v.2.2.2 b hb) (v.2.2.2 c hc) (v.2.2.2 d hd)
  refine ⟨d,by rwa [v.1.2.2],(a.pad_product interaction_stable ht qt hb hc p).2,?_,prod⟩
  exact or_iff_not_imp_left.mpr (a.len_mem ht (h.slice_child a hs ts v hb))

theorem legal_slice (hs : s ∈ I) (ts : t ⊆ s) [IsOrdinal t]
    (ne : mask x ∩ t ≠ t) (v : Slice E t x y) : y ∈ E ‘ t := by
  have os := a.ord_at hs
  refine Huge.set_induction
    (fun t => IsOrdinal t → t ⊆ s → mask x ∩ t ≠ t → ∀ y, Slice E t x y → y ∈ E ‘ t)
    (by tree_def) ?_ t (by assumption) ts ne y v
  intro t ih ot ts ne y v
  have ht := a.within hs ts
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have cr : MaskCross (mask y) (len y) t := by
    rw [v.2.1]
    exact h.cross.clip v.2.2.1 ts ne
  have hq := a.earlier ht cr.lt
  refine (a.stage t ht y).mpr (.inr ⟨v.1,cr.2.1,cr.lt,
    ⟨cr,h.interacts a hs ts v,?_,?_,?_,h.hom a hs ts v cr.lt⟩,
    fun _ hb => h.slice_child a hs ts v hb⟩)
  · have c := v.2.2.2 ∅ (a.empty hq)
    rw [h.unit] at c
    exact c.on_empty
  · intro init b hb
    rw [v.1.2.2] at hb
    have sub := v.2.2.1.le_length h.cross.orderType
    have m := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp sub)
    have low : len y ⊆ mask x := by
      rw [← init,v.2.1]
      exact fun _ u => (mem_inter_iff.mp u).1
    have c := v.2.2.2 b hb
    rw [h.fixed _ m low _ hb] at c
    exact a.uncut hq hb (ot.transitive _ cr.lt) c
  intro u ut
  have ou := IsOrdinal.of_mem ut
  have le := ot.transitive _ ut
  by_cases eq : mask x ∩ u = u
  · exact ⟨∅,a.empty (a.earlier ht ut),h.full a hs ts le v eq⟩
  have us := subset_trans le ts
  obtain ⟨z,p⟩ := h.slice a hs us
  exact ⟨z,ih u ut ou us eq z p,h.proper a hs ts le v p eq⟩

/-- The full image graph passes all the recursive tests. -/
theorem legal (hs : s ∈ I) : x ∈ E ‘ s := by
  have os := a.ord_at hs
  apply h.legal_slice a hs (subset_refl _) _ (h.whole a hs)
  rw [inter_eq_left_of_subset h.cross.2.1]
  exact h.cross.proper

end Cardinals.Triples.Trees.Image
end
