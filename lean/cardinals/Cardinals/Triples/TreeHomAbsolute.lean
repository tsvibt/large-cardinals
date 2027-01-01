module

public import Cardinals.Triples.TreeComparison

/-!
# Absoluteness of the child homomorphism test

The products in this test involve the smaller input family and the
already checked children. Pad the inputs to the current width. The
comparison of earlier families then suffices for each product because
the only restriction it uses is strictly below the current width.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U : V} (H : Witness k l d U) {E : V} {t x : ↥H.Target}

/-- A target computation gives a source computation by projecting
the restriction certificate. In reverse, use totality in the target
and uniqueness in the source. -/
private theorem atWidth_iff_val {b c z : ↥H.Target}
    (j : Forest (succ H.newWidth) (H.J' E) Interaction) (m : t ∈ succ H.newWidth)
    (eq : ∀ q ∈ t, ((H.J' E) ‘ q).val = E ‘ q.val)
    (hb : b ∈ (H.J' E) ‘ t) (hc : c ∈ (H.J' E) ‘ t) :
    AtWidth (H.J' E) t b c z ↔ AtWidth E t.val b.val c.val z.val := by
  have ot := j.ord_at m
  have down {u : ↥H.Target} (p : Product (H.J' E) b c u) :
      AtWidth E t.val b.val c.val u.val := by
    rcases p with ⟨rfl,rfl⟩ | ⟨ne,i,cut,rfl⟩
    · rw [H.val_empty]
      exact ⟨.inl rfl,Product.unit⟩
    have r := j.raw m hb ne
    have l := j.len_mem m hb ne
    have ol := IsOrdinal.of_mem l
    have sub := ot.transitive _ l
    have hi : i ∈ domain (rule b) := by
      rw [r.2.2]
      exact j.cut_mem m sub hc cut
    obtain ⟨root,_,n,_⟩ := H.val_root r.root
    refine ⟨.inr ?_,.inr ⟨root.ne,i.val,?_,(H.val_child r.root hi).symm⟩⟩
    · rw [n]
      exact l
    rw [n]
    exact H.val_cut (fun q hq => eq q (sub q hq)) cut
  constructor
  · exact fun p => down p.2
  intro p
  obtain ⟨u,_,q⟩ := j.product m hb hc
  have same : z = u := Subtype.ext (p.2.unique (down q).2)
  rw [same]
  exact ⟨or_iff_not_imp_left.mpr (j.len_mem m hb),q⟩

/-- All inputs and witnesses are read from the actual child graph.
The candidate root need not yet be legal in either model. -/
theorem val_childHom (f : Forest (succ (succ d)) E Interaction)
    (ht : t ∈ succ H.oldWidth) (eq : ∀ q ∈ t, ((H.J' E) ‘ q).val = E ‘ q.val)
    (r : Raw (H.J' E) x) (lt : len x ∈ t)
    (children : ∀ b ∈ (H.J' E) ‘ (len x), child x b ∈ (H.J' E) ‘ t) :
    ChildHom (H.J' E) t x ↔ ChildHom E t.val x.val := by
  have j := H.target_forest f
  have o := H.old_ordinal
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have ot := IsOrdinal.of_mem ht
  have sub : t ⊆ H.oldWidth := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp ht)
  have m := j.within (mem_succ_self _) (subset_trans sub H.old_sub)
  have dom := (H.val_root r.root).2.2.2.2
  have test {b c z : ↥H.Target} (hb : b ∈ domain (rule x)) (hc : c ∈ domain (rule x))
      (hz : z ∈ domain (rule x)) :
      (AtWidth (H.J' E) t b c z ∧ AtWidth (H.J' E) t (child x b) (child x c) (child x z)) ↔
      (AtWidth E t.val b.val c.val z.val ∧
        AtWidth E t.val (child x.val b.val) (child x.val c.val) (child x.val z.val)) := by
    rw [H.val_child r.root hb,H.val_child r.root hc,H.val_child r.root hz]
    rw [r.2.2] at hb hc
    have pad := j.pad interaction_stable m lt
    exact and_congr (H.atWidth_iff_val j m eq (pad _ hb) (pad _ hc))
      (H.atWidth_iff_val j m eq (children _ hb) (children _ hc))
  constructor
  · intro hom b hb c hc
    rw [dom] at hb hc
    obtain ⟨u,hu,rfl⟩ := H.val_mem.mp hb
    obtain ⟨v,hv,rfl⟩ := H.val_mem.mp hc
    obtain ⟨z,hz,p⟩ := hom u hu v hv
    exact ⟨z.val,by rw [dom]; exact hz,(test hu hv hz).mp p⟩
  intro hom b hb c hc
  obtain ⟨z,hz,p⟩ := hom b.val (by rw [dom]; exact hb) c.val (by rw [dom]; exact hc)
  rw [dom] at hz
  obtain ⟨w,hw,rfl⟩ := H.val_mem.mp hz
  exact ⟨w,hw,(test hb hc hw).mpr p⟩

end Cardinals.Triples.Huge.Witness
end
