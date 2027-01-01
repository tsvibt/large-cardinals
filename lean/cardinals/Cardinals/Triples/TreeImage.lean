module

public import Cardinals.Triples.TreeClipping
public import Cardinals.Triples.TreeAgreement

/-!
# Prefixes of a proposed image graph

An image is specified at the full width only. The child map preserves
restriction at the enumerated widths and fixes the labels below an
initial segment of the mask. No prefix nodes or prefix rules are assumed.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Classical

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {I E s t u x y z i b q : V}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

/-- At width s, the graph stored in x plays the role of b ↦ J(b).
In particular its cut law is for the image width, not every prefix. -/
structure Image (E s x : V) : Prop where
  raw : Raw E x
  cross : MaskCross (mask x) (len x) s
  children : ∀ b ∈ E ‘ (len x), child x b ∈ (E ‘ s)
  unit : child x ∅ = ∅
  interaction : Interaction s x
  product : ∀ b ∈ E ‘ (len x), ∀ c ∈ E ‘ (len x), ∀ d,
    Product E b c d → Product E (child x b) (child x c) (child x d)
  restrict : ∀ q ∈ succ (len x), ∀ b ∈ E ‘ (len x), ∀ i,
    Cut E q b i → Cut E (rootAct s x q) (child x b) (child x i)
  fixed : ∀ q ∈ succ (len x), q ⊆ mask x → ∀ i ∈ E ‘ q, child x i = i

/-- The graph on the shorter domain is assembled pointwise by restriction. -/
def Slice (E t x y : V) : Prop :=
  Raw E y ∧ mask y = mask x ∩ t ∧ MaskPrefix (mask x) t (len y) ∧
    ∀ i ∈ E ‘ (len y), Cut E t (child x i) (child y i)

instance slice_def : ℒₛₑₜ-relation₄[V] Slice := by unfold Slice; tree_def

namespace Image
variable (h : Image E s x)
include h

theorem whole (a : Forest I E Interaction) (hs : s ∈ I) : Slice E s x x := by
  have ol := h.cross.1
  exact ⟨h.raw,(inter_eq_left_of_subset h.cross.2.1).symm,
    MaskPrefix.whole h.cross.orderType h.cross.2.1,
    fun i hi => a.fixes hs (subset_refl _) (h.children i hi)⟩

theorem slice [IsOrdinal t] (a : Forest I E Interaction) (hs : s ∈ I)
    (ts : t ⊆ s) : ∃ y, Slice E t x y := by
  have os := a.ord_at hs
  have ol := h.cross.1
  have hr := a.earlier hs h.cross.lt
  obtain ⟨q,p,_⟩ := mask_prefix h.cross.orderType t
  have oq := p.1
  have sub := a.pad_le interaction_stable hr (p.le_length h.cross.orderType)
  obtain ⟨f,hf,w⟩ := Huge.bounded_choice (E ‘ q) (E ‘ t)
    (fun i y => Cut E t (child x i) y) (by tree_def)
    (fun i hi => a.cut hs ts (h.children i (sub i hi)))
  refine ⟨node (mask x ∩ t) q f,?_⟩
  simp only [Slice,Raw,mask_node,len_node,rule_node,child_node]
  exact ⟨⟨trivial,IsFunction.of_mem hf,domain_eq_of_mem_function hf⟩,trivial,p,w⟩

theorem bound [os : IsOrdinal s] [ot : IsOrdinal t] (ts : t ⊆ s)
    (p : MaskPrefix (mask x) t q) : t ⊆ rootAct s x q := by
  have ol := h.cross.1
  have oq := p.1
  by_cases m : q ∈ len x
  · have e := enumGraph_spec h.cross
    have u := IsOrdinal.of_mem (h.cross.2.1 _ (e.bij.into m))
    rw [rootAct_at m]
    have ne : (enumGraph x) ‘ q ∉ t :=
      fun n => mem_irrefl q ((p.mem_iff e q).mpr ⟨m,n⟩)
    rcases IsOrdinal.mem_trichotomy t ((enumGraph x) ‘ q) with lt | eq | gt
    · exact u.transitive _ lt
    · rw [eq]
    exact (ne gt).elim
  rwa [rootAct_sat m]

theorem natural [IsOrdinal s] [IsOrdinal t] (ts : t ⊆ s)
    (p : MaskPrefix (mask x) t q) (hb : b ∈ E ‘ (len x))
    (c : Cut E q b i) (d : Cut E t (child x i) z) : Cut E t (child x b) z := by
  have ol := h.cross.1
  have oq := p.1
  have m := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (p.le_length h.cross.orderType))
  exact (h.restrict q m b hb i c).comp d (h.bound ts p)

theorem on_mask [IsOrdinal t] (v : Slice E t x y) (hi : i ∈ len y) :
    rootAct t y i = rootAct s x i ∧ rootAct s x i ∈ t := by
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have e := enumGraph_spec h.cross
  obtain ⟨m,n⟩ := (v.2.2.1.mem_iff e i).mp hi
  obtain ⟨g,k⟩ := v.2.2.1.clip e
  rw [← v.2.1] at g
  rw [rootAct_at hi,rootAct_at m,enumGraph_eq g]
  exact ⟨k i hi,n⟩

theorem shifted [IsOrdinal t] (ts : t ⊆ s) (v : Slice E t x y) (hi : i ∈ succ (len y)) :
    rootAct t y i =
      if rootAct s x (shiftMarker (len y) (len x) i) ∈ t then
        rootAct s x (shiftMarker (len y) (len x) i) else t := by
  rcases mem_succ_iff.mp hi with eq | m
  · subst i
    rw [shiftMarker_top,rootAct_sat (mem_irrefl _),rootAct_sat (mem_irrefl _),
      ite_eq_right (fun p => mem_irrefl _ (ts _ p))]
  obtain ⟨eq,u⟩ := h.on_mask v m
  rw [shiftMarker_mem m,ite_eq_left u,eq]

theorem interacts [ot : IsOrdinal t] (a : Forest I E Interaction) (hs : s ∈ I)
    (ts : t ⊆ s) (v : Slice E t x y) : Interaction t y := by
  have os := a.ord_at hs
  have ol := h.cross.1
  have oq := v.2.2.1.1
  have sub := v.2.2.1.le_length h.cross.orderType
  have hr := a.earlier hs h.cross.lt
  intro b hb
  rw [v.1.2.2] at hb
  have hb' := a.pad_le interaction_stable hr sub b hb
  have sh := a.shape (a.within hr sub) hb
  have sc := a.shape hs (h.children b hb')
  have cut := v.2.2.2 b hb
  obtain ⟨eq,first,inter⟩ := h.interaction b (by rwa [h.raw.2.2])
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases mem_succ_iff.mp hi with e | m
    · subst i
      have w := a.shape (a.within hs ts) (a.cut_mem hs ts (h.children b hb') cut)
      rw [rootAct_sat (mem_irrefl _),w.endpoint,sh.endpoint,rootAct_sat (mem_irrefl _)]
    obtain ⟨k,u⟩ := h.on_mask v m
    have l := mem_subset_refl (len x) i (sub _ m)
    have shift := sh.act_pad sub i
    rw [shiftMarker_mem m] at shift
    rw [k,cut.action ts sc (mem_subset_refl _ _ u),eq _ l,shift,
      h.shifted ts v (sh.act_mem (mem_subset_refl _ _ m))]
  · rw [cut.first ts sc,first,sh.first_pad sub,h.shifted ts v sh.first_mem]
  intro z
  rw [cut.mask_eq ts,v.2.1]
  constructor
  · intro m
    obtain ⟨u,f⟩ := mem_inter_iff.mp m
    obtain ⟨n,w⟩ := mem_inter_iff.mp u
    obtain ⟨i,hi,k,rfl⟩ := (inter z).mp (mem_inter_iff.mpr ⟨n,(mem_inter_iff.mp f).1⟩)
    rw [rootAct_at hi] at w
    have p := (v.2.2.1.mem_iff (enumGraph_spec h.cross) i).mpr ⟨hi,w⟩
    refine ⟨i,p,?_,(h.on_mask v p).1.symm⟩
    rw [← sh.mask_pad sub]
    exact mem_inter_iff.mpr ⟨k,p⟩
  rintro ⟨i,hi,k,rfl⟩
  rw [← sh.mask_pad sub] at k
  obtain ⟨e,n⟩ := h.on_mask v hi
  obtain ⟨p,l⟩ := mem_inter_iff.mp ((inter _).mpr ⟨i,sub _ hi,(mem_inter_iff.mp k).1,rfl⟩)
  rw [e]
  exact mem_inter_iff.mpr ⟨mem_inter_iff.mpr ⟨p,n⟩,mem_inter_iff.mpr ⟨l,n⟩⟩

end Image
end Cardinals.Triples.Trees
end
