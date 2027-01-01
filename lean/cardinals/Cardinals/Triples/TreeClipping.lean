module

public import Cardinals.Triples.TreeAction

/-!
# Clipping the ordinal action, and the two remaining product equations

For an image child the input may be the *endpoint* of the prefix.
The restricted action there must return the prefix marker. The exact
intersection equation excludes saturated values from the image.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Classical

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {I E s t x y z i : V}

theorem Shape.extensive [os : IsOrdinal s] (h : Shape s x) (hi : i ∈ succ s) :
    i ⊆ act s x i := by
  by_cases ne : x = ∅
  · rw [ne,act_unit]
  have c := h.resolve_left ne
  have ol := c.1
  rw [act_proper ne]
  by_cases il : i ∈ len x
  · rw [rootAct_at il]
    exact (enumGraph_spec c).extensive c.2.1 i il
  rw [rootAct_sat il]
  rcases mem_succ_iff.mp hi with rfl | m
  · exact subset_refl _
  exact os.transitive _ m

theorem Shape.endpoint [os : IsOrdinal s] (h : Shape s x) : act s x s = s := by
  by_cases ne : x = ∅
  · rw [ne,act_unit]
  have lt := (h.resolve_left ne).lt
  rw [act_proper ne,rootAct_sat (fun z => mem_irrefl s (os.transitive _ lt _ z))]

theorem Cut.mask_eq (c : Cut E t x y) (sub : t ⊆ s) :
    maskAt t y = maskAt s x ∩ t := by
  by_cases ne : x = ∅
  · subst x
    rw [c.on_empty,maskAt_unit,maskAt_unit,inter_eq_right_of_subset sub]
  rw [maskAt_proper ne]
  rcases (c.out.resolve_left (fun p => ne p.1)).2 with ⟨full,rfl⟩ | ⟨_,r,eq,_⟩
  · rw [maskAt_unit,full]
  rw [maskAt_proper r.ne,eq]

theorem Cut.action [os : IsOrdinal s] [ot : IsOrdinal t] (c : Cut E t x y)
    (sub : t ⊆ s) (h : Shape s x) (hi : i ∈ succ t) :
    act t y i = if act s x i ∈ t then act s x i else t := by
  have small (u : i ∈ succ t) : i = if i ∈ t then i else t := by
    rcases mem_succ_iff.mp u with rfl | m
    · rw [ite_eq_right (mem_irrefl _)]
    rw [ite_eq_left m]
  by_cases ne : x = ∅
  · subst x
    rw [c.on_empty,act_unit,act_unit]
    exact small hi
  have cr := h.resolve_left ne
  have ol := cr.1
  have e := enumGraph_spec cr
  rcases (c.out.resolve_left (fun p => ne p.1)).2 with ⟨full,rfl⟩ | ⟨_,r,eq,p,_⟩
  · rw [act_unit]
    rcases mem_succ_iff.mp hi with eq | m
    · subst i
      have hi' : t ∈ succ s := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp sub)
      exact (ite_eq_right (fun u => mem_irrefl _ (h.extensive hi' _ u))).symm
    have sub' : t ⊆ mask x := fun j hj =>
      (mem_inter_iff.mp (show j ∈ mask x ∩ t by rwa [full])).1
    have p : MaskPrefix (mask x) t t :=
      ⟨ot,by rw [full]; exact (MaskEnum.initial _).orderType⟩
    rw [act_proper ne,rootAct_at (p.le_length cr.orderType _ m),e.fix_below sub' m,
      ite_eq_left m]
  have on := p.1
  rw [act_proper ne,act_proper r.ne]
  by_cases im : i ∈ len y
  · obtain ⟨il,u⟩ := (p.mem_iff e i).mp im
    obtain ⟨g,k⟩ := p.clip e
    rw [← eq] at g
    rw [rootAct_at im,rootAct_at il,ite_eq_left u,enumGraph_eq g,k i im]
  rw [rootAct_sat im]
  apply Eq.symm
  apply ite_eq_right
  by_cases il : i ∈ len x
  · rw [rootAct_at il]
    exact fun u => im ((p.mem_iff e i).mpr ⟨il,u⟩)
  rw [rootAct_sat il]
  exact fun u => mem_irrefl _ (sub _ u)

theorem Forest.act_product (a : Forest I E Interaction)
    (hs : s ∈ I) (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s) (p : Product E x y z)
    (hi : i ∈ succ s) : act s z (act s x i) = act s x (act s y i) := by
  have os := a.ord_at hs
  have hz := a.shape hs (a.product_mem hs hx hy p)
  rcases p with ⟨rfl,rfl⟩ | ⟨ne,b,c,rfl⟩
  · simp
  have l := a.len_mem hs hx ne
  have ol := IsOrdinal.of_mem l
  have sub := os.transitive _ l
  have dom : b ∈ domain (rule x) := by
    rw [(a.raw hs hx ne).2.2]
    exact a.cut_mem hs sub hy c
  rw [act_proper ne,act_proper ne]
  by_cases il : i ∈ len x
  · have m := mem_subset_refl (len x) i il
    rw [((a.law hs hx ne).2.1 b dom).1 _ m,c.action sub (a.shape hs hy) m]
    by_cases u : act s y i ∈ len x
    · rw [ite_eq_left u]
    rw [ite_eq_right u,rootAct_sat (mem_irrefl _),rootAct_sat u]
  have os' : IsOrdinal (succ s) := IsOrdinal.succ
  have oi := IsOrdinal.of_mem hi
  have oy := IsOrdinal.of_mem ((a.shape hs hy).act_mem hi)
  have u : act s y i ∉ len x := fun h =>
    il (IsOrdinal.subset_iff.mp ((a.shape hs hy).extensive hi) |>.elim
      (fun eq => eq.symm ▸ h) (ol.transitive _ h i))
  rw [rootAct_sat il,hz.endpoint,rootAct_sat u]

theorem Forest.mask_product (a : Forest I E Interaction)
    (hs : s ∈ I) (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s) (p : Product E x y z)
    (v : V) : v ∈ maskAt s z ∩ maskAt s x ↔
      ∃ i ∈ maskAt s y, act s x i ∈ s ∧ v = act s x i := by
  rcases p with ⟨rfl,rfl⟩ | ⟨ne,b,c,rfl⟩
  · simp only [maskAt_unit,act_unit,mem_inter_iff]
    exact ⟨fun h => ⟨v,h.1,h.2,rfl⟩,by rintro ⟨i,hi,u,rfl⟩; exact ⟨hi,u⟩⟩
  have os := a.ord_at hs
  have l := a.len_mem hs hx ne
  have ol := IsOrdinal.of_mem l
  have sub := os.transitive _ l
  have dom : b ∈ domain (rule x) := by
    rw [(a.raw hs hx ne).2.2]
    exact a.cut_mem hs sub hy c
  have law := a.law hs hx ne
  rw [maskAt_proper ne,(law.2.1 b dom).2.2 v,c.mask_eq sub]
  simp only [act_proper ne,mem_inter_iff]
  constructor
  · rintro ⟨i,hi,⟨m,_⟩,rfl⟩
    exact ⟨i,m,law.1.2.1 _ (rootAct_mem law.1 hi),rfl⟩
  rintro ⟨i,m,u,rfl⟩
  have hi : i ∈ len x := by
    by_contra h
    rw [rootAct_sat h] at u
    exact mem_irrefl _ u
  exact ⟨i,hi,⟨m,hi⟩,rfl⟩

end Cardinals.Triples.Trees
end
