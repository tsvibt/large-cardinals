module

public import Cardinals.Triples.TreeComparison

/-!
# Agreement of the prefix test

The candidate root need not belong to the target family yet. Its children
already do, so their restrictions exist there. Uniqueness in the source
identifies each answer. A shorter legal label supplies the order type of
its own mask, allowing the root step of the certificate to be rebuilt.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U : V} (H : Witness k l d U) {E : V}
  {I D t u x y b i : ↥H.Target}

private theorem prefix_read (ht : IsOrdinal t)
    (eq : ∀ q ∈ t, (D ‘ q).val = E ‘ q.val) (hu : u ∈ t)
    (c : Cut D u b i) : Cut E u.val b.val i.val :=
  H.val_cut (fun q hq => eq q (ht.transitive _ hu q hq)) c

/-- On legal inputs the target can compute its own answer. -/
private theorem prefix_lift (j : Forest I D Interaction) (ht : t ∈ I)
    (eq : ∀ q ∈ t, (D ‘ q).val = E ‘ q.val) (hu : u ∈ t)
    (hb : b ∈ D ‘ t) (c : Cut E u.val b.val i.val) : Cut D u b i := by
  have ot := j.ord_at ht
  have ou := IsOrdinal.of_mem hu
  obtain ⟨z,_,p⟩ := j.cut ht (ot.transitive _ hu) hb
  have same : z = i := Subtype.ext ((H.prefix_read ot eq hu p).unique c)
  exact same ▸ p

/-- Reconstruct the certificate at a possibly unadmitted root. -/
private theorem prefix_root (j : Forest I D Interaction) (ht : t ∈ I)
    (eq : ∀ q ∈ t, (D ‘ q).val = E ‘ q.val) (hu : u ∈ t)
    (r : Raw D x) (children : ∀ b ∈ D ‘ (len x), child x b ∈ D ‘ t)
    (hy : y ∈ D ‘ u) (c : Cut E u.val x.val y.val) : Cut D u x y := by
  have ot := j.ord_at ht
  have iu := j.earlier ht hu
  obtain ⟨rx,mx,_,_,domx⟩ := H.val_root r.root
  have parts := (c.out.resolve_left (fun p => rx.ne p.1)).2
  rw [mx,← H.val_inter] at parts
  rcases parts with ⟨full,emp⟩ | ⟨bad,raw,my,_,_,sub,next⟩
  · have ye : y = ∅ := Subtype.ext (emp.trans H.val_empty.symm)
    rw [ye]
    exact Cut.full r.root (Subtype.ext full)
  have ne : y ≠ ∅ := fun h => raw.ne ((congrArg Subtype.val h).trans H.val_empty)
  have ry := j.raw iu hy ne
  have ly := j.len_mem iu hy ne
  have ty := ot.transitive _ hu _ ly
  obtain ⟨_,masky,leny,_⟩ := H.val_root ry.root
  have same : Trees.mask y = Trees.mask x ∩ u := Subtype.ext (masky.symm.trans my)
  have cross := (j.law iu hy ne).1
  have pref : MaskPrefix (Trees.mask x) u (len y) := by
    refine ⟨cross.1,?_⟩
    rw [← same]
    exact cross.orderType
  rw [leny,← eq _ ty] at sub next
  rw [domx] at sub
  have inc : D ‘ (len y) ⊆ domain (rule x) := fun i hi => sub i.val hi
  refine Cut.intro (.inr ⟨r.root,.inr ⟨fun e => bad (congrArg Subtype.val e),
    ry,same,pref,ly,inc,?_⟩⟩)
  intro i hi
  have ix := inc _ hi
  have iy : i ∈ domain (rule y) := by rwa [ry.2.2]
  have p := next i.val hi
  rw [H.val_child r.root ix,H.val_child ry.root iy] at p
  rw [r.2.2] at ix
  exact H.prefix_lift j ht eq hu (children i ix) p

private theorem prefix_commutes (j : Forest I D Interaction) (ht : t ∈ I)
    (eq : ∀ q ∈ t, (D ‘ q).val = E ‘ q.val) (hu : u ∈ t)
    (r : Raw D x) (lt : len x ∈ t)
    (children : ∀ b ∈ D ‘ (len x), child x b ∈ D ‘ t) (hy : y ∈ D ‘ u) :
    Commutes D u x y ↔ Commutes E u.val x.val y.val := by
  have ot := j.ord_at ht
  have iu := j.earlier ht hu
  have ou := IsOrdinal.of_mem hu
  have domx := (H.val_root r.root).2.2.2.2
  have mem (b : ↥H.Target) (hb : b ∈ domain (rule x)) : b ∈ D ‘ t := by
    rw [r.2.2] at hb
    exact j.pad interaction_stable ht lt b hb
  constructor
  · rintro ⟨p,a⟩
    refine ⟨H.prefix_read ot eq hu p,?_⟩
    intro v hv
    rw [domx] at hv
    obtain ⟨b,hb,rfl⟩ := H.val_mem.mp hv
    rw [H.val_child r.root hb]
    rcases a b hb with ⟨emp,i,c,k'⟩ | ⟨ne,ly,i,c,k'⟩
    · exact .inl ⟨(congrArg Subtype.val emp).trans H.val_empty,i.val,
        H.prefix_read ot eq hu c,H.prefix_read ot eq hu k'⟩
    have ty := ot.transitive _ hu _ ly
    have ol := IsOrdinal.of_mem ty
    have ry := j.raw iu hy ne
    have hi : i ∈ domain (rule y) := by
      rw [ry.2.2]
      exact j.cut_mem ht (ot.transitive _ ty) (mem b hb) c
    obtain ⟨raw,_,leny,_⟩ := H.val_root ry.root
    rw [leny]
    exact .inr ⟨raw.ne,ly,i.val,H.prefix_read ot eq ty c,
      by rw [H.val_child ry.root hi]; exact H.prefix_read ot eq hu k'⟩
  rintro ⟨p,a⟩
  refine ⟨H.prefix_root j ht eq hu r children hy p,?_⟩
  intro b hb
  have arg : b.val ∈ domain (rule x.val) := by rw [domx]; exact hb
  have active := a b.val arg
  rw [H.val_child r.root hb] at active
  have value := children b (by rwa [← r.2.2])
  rcases active with ⟨emp,z,c,k'⟩ | ⟨ne,_,z,c,k'⟩
  · obtain ⟨i,_,q⟩ := j.cut ht (ot.transitive _ hu) (mem b hb)
    have same := (H.prefix_read ot eq hu q).unique c
    rw [← same] at k'
    exact .inl ⟨Subtype.ext (emp.trans H.val_empty.symm),i,q,H.prefix_lift j ht eq hu value k'⟩
  have ny : y ≠ ∅ := fun h => ne ((congrArg Subtype.val h).trans H.val_empty)
  have ry := j.raw iu hy ny
  have ly := j.len_mem iu hy ny
  have ty := ot.transitive _ hu _ ly
  have ol := IsOrdinal.of_mem ty
  obtain ⟨i,hi,q⟩ := j.cut ht (ot.transitive _ ty) (mem b hb)
  rw [(H.val_root ry.root).2.2.1] at c
  have same := (H.prefix_read ot eq ty q).unique c
  rw [← same,H.val_child ry.root (show i ∈ domain (rule y) by rwa [ry.2.2])] at k'
  exact .inr ⟨ny,ly,i,q,H.prefix_lift j ht eq hu value k'⟩

/-- Given agreement at all earlier widths and target legality of the
children, the two models give the same answer to the prefix test. -/
theorem val_prefixes (f : Forest (succ (succ d)) E Interaction)
    (ht : t ∈ succ H.oldWidth)
    (eq : ∀ q ∈ t, ((H.J' E) ‘ q).val = E ‘ q.val)
    (r : Raw (H.J' E) x) (lt : len x ∈ t)
    (children : ∀ b ∈ (H.J' E) ‘ (len x), child x b ∈ (H.J' E) ‘ t) :
    Prefixes (H.J' E) t x ↔ Prefixes E t.val x.val := by
  have j := H.target_forest f
  have o := H.old_ordinal
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have ot := IsOrdinal.of_mem ht
  have it := j.within (mem_succ_self _) (subset_trans
    (IsOrdinal.subset_iff.mpr (mem_succ_iff.mp ht)) H.old_sub)
  constructor
  · intro h q hq
    obtain ⟨u,hu,rfl⟩ := H.val_mem.mp hq
    obtain ⟨y,hy,c⟩ := h u hu
    exact ⟨y.val,by rw [← eq _ hu]; exact hy,
      (H.prefix_commutes j it eq hu r lt children hy).mp c⟩
  intro h u hu
  obtain ⟨b,hb,c⟩ := h u.val hu
  rw [← eq _ hu] at hb
  obtain ⟨y,hy,rfl⟩ := H.val_mem.mp hb
  exact ⟨y,hy,(H.prefix_commutes j it eq hu r lt children hy).mpr c⟩

end Cardinals.Triples.Huge.Witness
end
