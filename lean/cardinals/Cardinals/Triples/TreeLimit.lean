module

public import Cardinals.Triples.TreeLabelClosure

/-!
# Bounds at an inaccessible limit and its successor

Assume the earlier levels have cardinality strictly below μ. Regularity
bounds the root mask and the widths needed for the children. At a single
larger proper prefix the original node is then its own restriction.
The argument does not require padding or an external notion of tree rank.
At μ+1, stopping at the unique node of length μ gives a single bound
below μ for the remaining lengths and all mask entries except μ.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {μ b X Y I E x k l n U : V} {A : V → V → Prop}

/-- Convert the cardinal bound used by Inaccessible to the enumeration
condition. Empty sets and unused positions need no extra assumption. -/
theorem cover_of_cardLE (h : CardLE X Y) : ∃ e, ∀ i ∈ X, ∃ j ∈ Y, e ‘ j = i := by
  obtain ⟨f,hf,inj⟩ := h
  obtain ⟨e,val,_⟩ := partial_map Y (fun j i => i ∈ X ∧ f ‘ i = j)
    (by definability) (fun _ _ _ _ a b => Huge.inj_eval hf inj a.1 b.1 (a.2.trans b.2.symm))
  refine ⟨e,fun i hi => ?_⟩
  have m := (Cardinals.Triples.Positive.at_argument hf hi).2
  exact ⟨_,m,val _ m i ⟨hi,rfl⟩⟩

private theorem above_both (h : Iteration.Inaccessible μ) {x y : V}
    (hx : x ∈ μ) (hy : y ∈ μ) : ∃ u ∈ μ, x ∈ u ∧ y ∈ u := by
  have lim := Cardinals.Triples.Positive.limit_of_inaccessible h
  rcases h.1.trichotomy _ hx _ hy with lt|rfl|gt
  · obtain ⟨u,hu,m⟩ := lim _ hy
    have o := h.1
    exact ⟨_,hu,(IsOrdinal.of_mem hu).transitive _ m _ lt,m⟩
  · obtain ⟨u,hu,m⟩ := lim _ hx
    exact ⟨_,hu,m,m⟩
  obtain ⟨u,hu,m⟩ := lim _ hx
  have o := h.1
  exact ⟨_,hu,m,(IsOrdinal.of_mem hu).transitive _ m _ gt⟩

/-- Simultaneously bound a definable choice of earlier widths. The
relation need only be total on X, which may be empty. -/
theorem bound_choices (h : Iteration.Inaccessible μ) (hb : b ∈ μ) (small : CardLE X b)
    (R : V → V → Prop) (dR : ℒₛₑₜ-relation R) (tot : ∀ i ∈ X, ∃ v ∈ μ, R i v) :
    ∃ d ∈ μ, ∀ i ∈ X, ∃ v ∈ d, R i v := by
  obtain ⟨e,enum⟩ := cover_of_cardLE small
  obtain ⟨g,hg,choose⟩ := Huge.bounded_choice b μ (fun j y => e ‘ j ∈ X → R (e ‘ j) y)
    (by definability) (by
      intro j _
      by_cases m : e ‘ j ∈ X
      · obtain ⟨v,hv,w⟩ := tot _ m
        exact ⟨_,hv,fun _ => w⟩
      exact ⟨_,hb,fun hi => (m hi).elim⟩)
  obtain ⟨d,hd,bd⟩ := h.2.2.1 b hb g hg
  refine ⟨d,hd,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := enum i hi
  exact ⟨_,bd _ hj,choose _ hj hi⟩

namespace Forest
variable (a : Forest I E A)
include a

theorem occurs_earlier (h : Iteration.Inaccessible μ) (hi : μ ∈ I)
    (small : ∀ r ∈ μ, ∃ b ∈ μ, CardLE (E ‘ r) b)
    (hx : x ∈ E ‘ μ) : ∃ u ∈ μ, x ∈ E ‘ u := by
  have om := h.1
  refine descend (fun z => z ∈ E ‘ μ → ∃ u ∈ μ, z ∈ E ‘ u) (by definability) ?_ x hx
  intro z ih hz
  by_cases ne : z = ∅
  · subst z
    exact ⟨_,h.2.1,a.empty (a.earlier hi h.2.1)⟩
  have raw := a.raw hi hz ne
  have lenM := a.len_mem hi hz ne
  have cross := (a.law hi hz ne).1
  have ol := cross.1
  obtain ⟨b,hb,bd⟩ := small _ lenM
  obtain ⟨c,hc,children⟩ := bound_choices h hb bd (fun i u => child z i ∈ E ‘ u)
    (by definability) (fun _ m => ih _ (raw.below m) (a.child_mem hi hz ne m))
  obtain ⟨f,enum,_⟩ := cross.orderType
  have seq : f ∈ μ ^ (len z) := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨i,ip,y,yp,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp enum.1).1 p hp)
      exact kpair_mem_iff.mpr ⟨ip,cross.2.1 _ yp⟩
    exact (mem_function_iff.mp enum.1).2
  obtain ⟨d,hd,maskBd⟩ := h.2.2.1 _ lenM f seq
  have md : mask z ⊆ d := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := enum.onto hy
    exact maskBd j hj
  obtain ⟨v,hv,cv,dv⟩ := above_both h hc hd
  obtain ⟨u,hu,vu,lu⟩ := above_both h hv lenM
  have ou := IsOrdinal.of_mem hu
  have du := ou.transitive _ vu _ dv
  have mu := subset_trans md (ou.transitive _ du)
  have proper : mask z ∩ u ≠ u := by
    rw [inter_eq_left_of_subset mu]
    exact fun eq => mem_irrefl d (md _ (eq.symm ▸ du))
  have self : Cut E u z z := by
    refine Cut.intro (.inr ⟨raw.root,.inr ⟨proper,raw,(inter_eq_left_of_subset mu).symm,
      MaskPrefix.whole cross.orderType mu,lu,?_,?_⟩⟩)
    · rw [raw.2.2]
    intro i m
    obtain ⟨w,wc,hit⟩ := children i m
    have wu := ou.transitive _ (ou.transitive _ vu _ cv) _ wc
    exact a.fixes (a.earlier hi (om.transitive _ hu _ wu)) (ou.transitive _ wu) hit
  obtain ⟨y,hy,cut⟩ := a.cut hi (om.transitive _ hu) hz
  exact ⟨u,hu,cut.unique self ▸ hy⟩

end Forest
/-- The stopping rule at μ+1. The exceptional node of length μ is
kept as one symbol. Every other proper node has its whole child graph
in the same family and all mask entries below d except possibly μ. -/
def Stopped (E μ d x : V) : Prop :=
  ∃ Y, x ∈ Y ∧ Y ⊆ E ‘ (succ μ) ∧ ∀ z ∈ Y, z = ∅ ∨ len z = μ ∨
    (len z ∈ d ∧ mask z ∩ μ ⊆ d ∧ ∀ i ∈ E ‘ (len z), child z i ∈ Y)

instance stopped_def : ℒₛₑₜ-relation₄[V] Stopped := by
  unfold Stopped
  aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])

theorem Stopped.mono {c d : V} (t : Stopped E μ c x) (le : c ⊆ d) : Stopped E μ d x := by
  obtain ⟨Y,hx,sub,p⟩ := t
  refine ⟨Y,hx,sub,fun z hz => (p z hz).imp_right fun h => h.imp_right ?_⟩
  exact fun a => ⟨le _ a.1,subset_trans a.2.1 le,a.2.2⟩

/-- A local description of the entire stopped slice. The reverse
implication collects witnesses by separation inside the old level. -/
theorem stopped_iff {d : V} (hx : x ∈ E ‘ (succ μ)) :
    Stopped E μ d x ↔ x = ∅ ∨ len x = μ ∨
      (len x ∈ d ∧ mask x ∩ μ ⊆ d ∧ ∀ i ∈ E ‘ (len x), Stopped E μ d (child x i)) := by
  constructor
  · rintro ⟨Y,xy,sub,p⟩
    exact (p _ xy).imp_right fun h => h.imp_right fun a =>
      ⟨a.1,a.2.1,fun _ hi => ⟨Y,a.2.2 _ hi,sub,p⟩⟩
  intro h
  obtain ⟨Y,hY⟩ := separation_exists (E ‘ (succ μ)) (Stopped E μ d) (by definability)
  have take (z : V) (hz : Stopped E μ d z) : z ∈ insert x Y := by
    obtain ⟨T,zt,sub,p⟩ := hz
    exact mem_insert.mpr (.inr ((hY _).mpr ⟨sub _ zt,T,zt,sub,p⟩))
  refine ⟨insert x Y,by simp,?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|m
    · exact hx
    exact ((hY z).mp m).1
  intro z hz
  rcases mem_insert.mp hz with rfl|m
  · exact h.imp_right fun g => g.imp_right fun a =>
      ⟨a.1,a.2.1,fun _ hi => take _ (a.2.2 _ hi)⟩
  obtain ⟨T,zt,sub,p⟩ := ((hY _).mp m).2
  exact (p _ zt).imp_right fun g => g.imp_right fun a =>
    ⟨a.1,a.2.1,fun _ hi => take _ ⟨T,a.2.2 _ hi,sub,p⟩⟩

namespace Forest
variable (a : Forest I E A)
include a

/-- Distinguishing the exceptional symbol from the empty node suffices.
Two proper nodes of the exceptional length have equal raw codes. -/
theorem exceptional_unique {y : V} (h : Iteration.Inaccessible μ) (hi : succ μ ∈ I)
    (hx : x ∈ E ‘ (succ μ)) (nx : x ≠ ∅) (lx : len x = μ)
    (hy : y ∈ E ‘ (succ μ)) (ny : y ≠ ∅) (ly : len y = μ) : x = y := by
  have om := h.1
  have init (z : V) (hz : z ∈ E ‘ (succ μ)) (nz : z ≠ ∅) (lz : len z = μ) :
      mask z = μ ∧ ∀ i ∈ E ‘ μ, child z i = i := by
    have law := a.law hi hz nz
    have m := law.1
    rw [lz] at m
    have eq := m.canonical (Cardinals.Triples.Positive.limit_of_inaccessible h)
    refine ⟨eq,fun i hm => law.2.2.2.1 (eq.trans lz.symm) _ ?_⟩
    rwa [(a.raw hi hz nz).2.2,lz]
  obtain ⟨mx,cx⟩ := init _ hx nx lx
  obtain ⟨my,cy⟩ := init _ hy ny ly
  refine (a.raw hi hx nx).ext (a.raw hi hy ny) (mx.trans my.symm) (lx.trans ly.symm) ?_
  rw [lx]
  exact fun i m => (cx i m).trans (cy i m).symm

/-- Uniform support at successor width. There is one d below μ for
the entire stopped tree, even if μ is in some masks. -/
theorem stopped_bound (h : Iteration.Inaccessible μ) (hi : succ μ ∈ I)
    (small : ∀ r ∈ μ, ∃ b ∈ μ, CardLE (E ‘ r) b)
    (hx : x ∈ E ‘ (succ μ)) : ∃ d ∈ μ, Stopped E μ d x := by
  have om := h.1
  refine descend (fun z => z ∈ E ‘ (succ μ) → ∃ d ∈ μ, Stopped E μ d z)
    (by definability) ?_ x hx
  intro z ih hz
  by_cases ne : z = ∅
  · exact ⟨_,h.2.1,(stopped_iff hz).mpr (.inl ne)⟩
  rcases mem_succ_iff.mp (a.len_mem hi hz ne) with eq|lt
  · exact ⟨_,h.2.1,(stopped_iff hz).mpr (.inr (.inl eq))⟩
  have raw := a.raw hi hz ne
  have cross := (a.law hi hz ne).1
  have ol := cross.1
  obtain ⟨b,hb,bd⟩ := small _ lt
  obtain ⟨c,hc,children⟩ := bound_choices h hb bd (fun i u => Stopped E μ u (child z i))
    (by definability) (fun _ m => ih _ (raw.below m) (a.child_mem hi hz ne m))
  obtain ⟨f,enum,_⟩ := cross.orderType
  have hf := IsFunction.of_mem enum.1
  have short : CardLE (mask z ∩ μ) (len z) := by
    apply Cardinals.Triples.Positive.cardLE_of_covered (f := f)
    intro y hy
    obtain ⟨j,hj,rfl⟩ := enum.onto (mem_inter_iff.mp hy).1
    exact ⟨_,hj,(Cardinals.Triples.Positive.at_argument enum.1 hj).1⟩
  obtain ⟨v,hv,bdv⟩ := bound_choices h lt short (· = ·) (by definability)
    (fun _ m => ⟨_,(mem_inter_iff.mp m).2,rfl⟩)
  obtain ⟨w,hw,cw,vw⟩ := above_both h hc hv
  obtain ⟨d,hd,wd,ld⟩ := above_both h hw lt
  have od := IsOrdinal.of_mem hd
  refine ⟨_,hd,(stopped_iff hz).mpr (.inr (.inr ⟨ld,?_,?_⟩))⟩
  · intro i m
    obtain ⟨j,hj,rfl⟩ := bdv i m
    exact od.transitive _ (od.transitive _ wd _ vw) _ hj
  intro i m
  obtain ⟨u,hu,sub⟩ := children i m
  exact sub.mono (od.transitive _ (od.transitive _ (od.transitive _ wd _ cw) _ hu))

end Forest

end Cardinals.Triples.Trees
end
