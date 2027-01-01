module

public import Cardinals.Triples.TreeComparison

/-!
# Reading a candidate node back in the target

A source label known to belong to the transitive target already carries
its rule there. To read it as a raw node, only its domain needs comparison
with an earlier level. There is no assumption that the label has passed
the target legality test.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U E : V} (H : Witness k l d U)
  {t x y i a b f : ↥H.Target}

private theorem pair_components {u v : V} (m : ⟨u,v⟩ₖ ∈ H.Target) :
    u ∈ H.Target ∧ v ∈ H.Target := by
  have pair := H.ultra.transitive H.well m (show ({u,v} : V) ∈ ⟨u,v⟩ₖ by simp [kpair])
  exact ⟨H.ultra.transitive H.well pair (by simp),H.ultra.transitive H.well pair (by simp)⟩

private theorem pair_in :
    ⟨a,b⟩ₖ ∈ f ↔ ⟨a.val,b.val⟩ₖ ∈ f.val := by
  change (⟨a,b⟩ₖ : ↥H.Target).val ∈ f.val ↔ _
  rw [H.val_pair]

private theorem lift_function (h : IsFunction f.val) : IsFunction f := by
  apply isFunction_iff.mpr
  apply mem_function.intro
  · intro p hp
    have m : p.val ∈ f.val := hp
    obtain ⟨u,_,v,_,e⟩ := mem_prod_iff.mp ((mem_function_iff.mp (isFunction_iff.mp h)).1 _ m)
    have w := H.pair_components (e ▸ p.property : ⟨u,v⟩ₖ ∈ H.Target)
    let a : ↥H.Target := ⟨u,w.1⟩
    let b : ↥H.Target := ⟨v,w.2⟩
    have eq : p = ⟨a,b⟩ₖ := Subtype.ext (e.trans (H.val_pair a b).symm)
    rw [eq] at hp ⊢
    exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hp,mem_range_of_kpair_mem hp⟩
  intro a ha
  obtain ⟨b,hb⟩ := mem_domain_iff.mp ha
  refine ⟨b,hb,?_⟩
  intro c hc
  exact Subtype.ext (IsFunction.unique (hf := h) (H.pair_in.mp hc) (H.pair_in.mp hb))

theorem lift_raw (eq : ∀ q ∈ t, ((H.J' E) ‘ q).val = E ‘ q.val)
    (r : Raw E x.val) (l : len x.val ∈ t.val) :
    Raw (H.J' E) x ∧ len x ∈ t := by
  have n : ⟨Trees.mask x.val,⟨len x.val,rule x.val⟩ₖ⟩ₖ ∈ H.Target := by
    change node (Trees.mask x.val) (len x.val) (rule x.val) ∈ H.Target
    rw [← r.1]
    exact x.property
  obtain ⟨ma,p⟩ := H.pair_components n
  obtain ⟨le,fn⟩ := H.pair_components p
  let A : ↥H.Target := ⟨Trees.mask x.val,ma⟩
  let q : ↥H.Target := ⟨len x.val,le⟩
  let g : ↥H.Target := ⟨rule x.val,fn⟩
  have ex : x = node A q g := Subtype.ext (r.1.trans (H.val_node A q g).symm)
  have ht : q ∈ t := l
  have hg := H.lift_function (f := g) r.2.1
  have dom : domain g = (H.J' E) ‘ q := by
    apply Subtype.ext
    rw [eq _ ht,← domain_eq_of_mem_function (H.val_function (isFunction_iff.mp hg))]
    exact r.2.2
  rw [ex]
  simp only [Raw,mask_node,len_node,rule_node]
  exact ⟨⟨trivial,hg,dom⟩,ht⟩

theorem old_width_at (ht : t ∈ succ H.oldWidth) :
    t.val ∈ succ (succ d) ∧ t ∈ succ H.newWidth := by
  constructor
  · rw [← H.val_old,← H.val_succ]
    exact ht
  rcases mem_succ_iff.mp ht with e | u
  · rw [e]
    have o := H.old_ordinal
    have p := H.new_ordinal
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp H.old_sub)
  exact mem_subset_refl _ _ (H.old_sub _ u)

end Cardinals.Triples.Huge.Witness
end
