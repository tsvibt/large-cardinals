module

public import Cardinals.Triples.TreeSeed

/-!
# From agreement on the old trees to the new row

Only compare the target with the source through the old width. Larger
target widths are handled by elementarity and the internal prefix proof.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U E : V}

namespace Huge.Witness
variable (H : Witness k l d U)

abbrev oldFamily (E : V) := (H.J' E) ‘ H.oldWidth

theorem target_forest (f : Forest (succ (succ d)) E Interaction) :
    Forest (succ H.newWidth) (H.J' E) Interaction := by
  have a := H.elem.forest f
  rwa [H.elem.succ_map,H.elem.succ_map] at a

/-- The membership comparison only refers to the original width. Every
equation of values below goes from the target to the source. -/
structure Agreement (E : V) : Prop where
  labels : (H.oldFamily E).val = E ‘ (succ d)
  first : ∀ b ∈ H.oldFamily E, (firstMove H.oldWidth b).val = firstMove (succ d) b.val
  action : ∀ b ∈ H.oldFamily E, ∀ i ∈ H.oldWidth,
    (act H.oldWidth b i).val = act (succ d) b.val i.val
  masks : ∀ b ∈ H.oldFamily E, ∀ i ∈ H.oldWidth,
    i ∈ maskAt H.oldWidth b ↔ i.val ∈ maskAt (succ d) b.val
  cuts : ∀ b ∈ H.oldFamily E, ∀ q ∈ succ H.oldWidth, ∀ i,
    Cut (H.J' E) q b i → Cut E q.val b.val i.val
  products : ∀ b ∈ H.oldFamily E, ∀ c ∈ H.oldFamily E, ∀ z,
    Product (H.J' E) b c z → Product E b.val c.val z.val
  fixed : ∀ b ∈ (H.J' E) ‘ H.gap, H.J' b.val = b

variable {H}

theorem Agreement.member (w : H.Agreement E) {b : ↥H.Target} (hb : b ∈ H.oldFamily E) :
    b.val ∈ E ‘ (succ d) := by rw [← w.labels]; exact hb

theorem Agreement.old (w : H.Agreement E) (f : Forest (succ (succ d)) E Interaction) :
    H.OldRows := by
  intro x a b c t r
  obtain ⟨hx,first,u,v,z,ha,hb,hc,ht⟩ := (f.realized_iff (mem_succ_self _)).mp r
  rw [← w.labels] at hx
  let X : ↥H.Target := ⟨x,H.ultra.transitive H.well (H.oldFamily E).property hx⟩
  have xm : X ∈ H.oldFamily E := hx
  have at_old (i : V) (hi : i ∈ succ d) : ∃ j ∈ H.oldWidth, j.val = i := by
    rw [← H.val_old] at hi
    exact ⟨⟨i,H.ultra.transitive H.well H.oldWidth.property hi⟩,hi,rfl⟩
  obtain ⟨A,m,rfl⟩ := at_old a ha
  obtain ⟨B,n,rfl⟩ := at_old b hb
  obtain ⟨C,p,rfl⟩ := at_old c hc
  obtain ⟨T,q,rfl⟩ := at_old t ht
  refine ⟨H.oldEnd,A,B,C,T,X,H.image_middle,rfl,rfl,rfl,rfl,row_iff.mpr ?_⟩
  have o := H.old_ordinal
  have j := H.target_forest f
  refine (j.realized_iff (j.within (mem_succ_self _) H.old_sub)).mpr ⟨xm,?_,?_,?_,?_,m,n,p,q⟩
  · exact Subtype.ext ((w.first X xm).trans first)
  · exact Subtype.ext ((w.action X xm A m).trans u)
  · exact Subtype.ext ((w.action X xm B n).trans v)
  exact Subtype.ext ((w.action X xm C p).trans z)

theorem Agreement.image (w : H.Agreement E) (f : Forest (succ (succ d)) E Interaction)
    {x : ↥H.Target} (r : Raw (H.J' E) x) (cr : MaskCross (Trees.mask x) (len x) H.newWidth)
    (le : len x = H.oldWidth) (miss : H.gap ∉ Trees.mask x)
    (ev : ∀ i ∈ succ H.oldWidth, rootAct H.newWidth x i = H.J' i.val)
    (g : ∀ b ∈ H.oldFamily E, child x b = H.J' b.val) :
    Trees.Image (H.J' E) H.newWidth x := by
  have j := H.target_forest f
  have o := H.old_ordinal
  have ho := j.within (mem_succ_self _) H.old_sub
  have m : ∀ i ∈ H.oldWidth, rootAct H.newWidth x i = H.J' i.val :=
    fun i hi => ev i (mem_subset_refl _ _ hi)
  have dom : domain (rule x) = H.oldFamily E := by rw [r.2.2,le]
  refine ⟨r,cr,?_,?_,?_,?_,?_,?_⟩
  · rw [le]
    intro b hb
    rw [g _ hb]
    have arg := H.elem.tree_mem (w.member hb)
    rwa [H.elem.succ_map] at arg
  · rw [g _ (j.empty ho),H.val_empty,H.elem.empty]
  · intro b hb
    rw [dom] at hb
    rw [g _ hb,le]
    have sh := j.shape ho hb
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rcases mem_succ_iff.mp hi with eq | mi
      · subst i
        have sc := H.elem.tree_mem (w.member hb)
        rw [H.elem.succ_map] at sc
        have sx := H.new_ordinal
        have top : rootAct H.newWidth x H.oldWidth = H.newWidth :=
          rootAct_sat (by rw [le]; exact mem_irrefl _)
        rw [top,(j.shape (mem_succ_self _) sc).endpoint,sh.endpoint,top]
      rw [m _ mi,ev _ (sh.act_mem (mem_subset_refl _ _ mi)),w.action _ hb _ mi,
        H.elem.tree_act,H.elem.succ_map]
    · rw [ev _ sh.first_mem,w.first _ hb,H.elem.tree_first,H.elem.succ_map]
    intro y
    have en := enumGraph_spec cr
    constructor
    · intro u
      obtain ⟨u,v⟩ := mem_inter_iff.mp u
      obtain ⟨i,hi,eq⟩ := en.bij.onto v
      have h' : i ∈ H.oldWidth := le ▸ hi
      have e : y = rootAct H.newWidth x i := by rw [rootAct_at hi,eq]
      refine ⟨i,h',?_,e⟩
      rw [e,m _ h',newWidth,← H.elem.succ_map,← H.elem.tree_mask] at u
      exact (w.masks _ hb i h').mpr ((H.elem.mem_iff _ _).mpr u)
    rintro ⟨i,hi,v,rfl⟩
    refine mem_inter_iff.mpr ⟨?_,rootAct_mem cr (by rwa [le])⟩
    rw [m _ hi,newWidth,← H.elem.succ_map,← H.elem.tree_mask]
    exact (H.elem.mem_iff _ _).mp ((w.masks _ hb _ hi).mp v)
  · rw [le]
    intro b hb c hc z p
    rw [g _ hb,g _ hc,g _ (j.product_mem ho hb hc p)]
    exact H.elem.tree_product (w.products _ hb _ hc _ p)
  · rw [le]
    intro q hq b hb i c
    have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
    have oq := IsOrdinal.of_mem hq
    have sub := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hq)
    have hi := j.pad_le interaction_stable ho sub _ (j.cut_mem ho sub hb c)
    rw [ev _ hq,g _ hb,g _ hi]
    exact H.elem.tree_cut (w.cuts _ hb _ hq _ c)
  rw [le]
  intro q hq p i hi
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have oq := IsOrdinal.of_mem hq
  have sub := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hq)
  have ok := IsOrdinal.of_mem H.gap_mem
  have qk : q ⊆ H.gap := by
    rcases IsOrdinal.mem_trichotomy q H.gap with lt | eq | gt
    · exact ok.transitive _ lt
    · rw [eq]
    exact (miss (p _ gt)).elim
  rw [g _ (j.pad_le interaction_stable ho sub _ hi)]
  exact w.fixed _ (j.pad_le interaction_stable (j.earlier ho H.gap_mem) qk _ hi)

/-- Assemble the graph on *all* labels at the old width and apply the
internal legality proof. No prefix assumptions occur in this theorem. -/
theorem Agreement.new_row (w : H.Agreement E) (f : Forest (succ (succ d)) E Interaction)
    {e : V} (enum : Bij e d (E ‘ (succ d))) : H.RowAt row (H.J d) k l d (H.J d) := by
  obtain ⟨A,cross,miss,spec⟩ := H.seed_mask
  obtain ⟨g,fn,dom,eval⟩ := H.target_graph (A := H.oldFamily E) (e := e) (by rwa [w.labels])
  let x := node A H.oldWidth g
  have r : Raw (H.J' E) x := by
    simp only [x,Raw,mask_node,len_node,rule_node]
    exact ⟨trivial,fn,dom⟩
  have cr : MaskCross (Trees.mask x) (len x) H.newWidth := by
    simp only [x,mask_node,len_node]; exact cross
  have h := w.image f (x := x) r cr (len_node _ _ _) (by simpa only [x,mask_node] using miss)
    (spec g).1 (by simpa only [x,child_node] using eval)
  have j := H.target_forest f
  have u := mem_succ_self H.newWidth
  exact ⟨H.J' d,H.gap,H.J' k,H.oldEnd,H.J' d,x,rfl,rfl,H.image_first,H.image_middle,rfl,
    row_iff.mpr ((j.realized_iff u).mpr ⟨h.legal j u,(spec g).2⟩)⟩

end Huge.Witness

/-- The open inputs concern only the size of the old family and
agreement of old labels, operations and fixed points across models. -/
theorem upper_of_tree_agreement
    (compare : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l d U : V, ∀ H : Huge.Witness k l d U, ∀ E : V,
        Forest (succ (succ d)) E Interaction →
          H.Agreement E ∧ ∃ e, Huge.Bij e d (E ‘ (succ d))) :
    twoHuge ⊢ Omega.translation.translate F := by
  apply upper_of_target_trees
  intro V _ _ _ k l d U H
  have od := H.last.1
  obtain ⟨E,f⟩ := concrete_forest (I := succ (succ d)) IsOrdinal.succ
  obtain ⟨w,e,enum⟩ := compare V k l d U H E f
  exact ⟨w.old f,w.new_row f enum⟩

end Cardinals.Triples
end
