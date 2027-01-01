module

public import Cardinals.Triples.TreeCardinality
public import Cardinals.Triples.TreeSizeReduction

/-!
# Applying the size bounds to the two-huge argument

The complete sequence of source levels through ν+1 is in the target.
Use that sequence as a parameter for induction there. Only a local
comparison step above κ is needed. The resulting reduction retains the
intermediate theorem for Q before applying the arithmetic cut to F.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Cardinals.Triples.Internal

namespace Cardinals.Triples
open Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U E : V}

namespace Huge.Witness
variable (H : Witness k l d U) (f : Forest (succ (succ d)) E Interaction)
include H f

theorem forest_bounds :
    (∀ r ∈ k, ∃ b ∈ k, CardLE (E ‘ r) b) ∧ CardLE (E ‘ (succ d)) d :=
  ⟨f.short_levels H.first_inaccessible
    (mem_subset_refl _ _ (mem_subset_refl _ _ (H.middle_sub _ H.step₁))),
    f.card_succ H.inaccessible.2.2 (mem_succ_self _)⟩

omit f in
private theorem val_diagonal (a : ↥H.Target) : (identity a).val = identity a.val := by
  apply function_ext (H.val_function (identity_mem_function a)) (identity_mem_function a.val)
  intro x hx y _ p
  obtain ⟨i,hi,rfl⟩ := H.val_mem.mp hx
  have w := value_eq (H.val_function (identity_mem_function a)) p
  rw [H.val_apply (identity_mem_function a) hi,identity_at hi] at w
  exact kpair_mem_identity_iff.mpr ⟨hi,w⟩

/-- At the critical width all old labels are fixed, yet the image of the
whole family has an extra label. The witness is the initial cut at κ. -/
theorem critical_image_extra :
    (∀ b ∈ E ‘ k, H.J b = b) ∧ initial E k ∈ H.J (E ‘ k) ∧ initial E k ∉ E ‘ k := by
  have hk := mem_subset_refl _ _ (mem_subset_refl _ _ (H.middle_sub _ H.step₁))
  have short := (H.forest_bounds f).1
  refine ⟨fun _ m => H.critical_label_fixed short m f hk,?_,?_⟩
  · have step : H.gap ∈ H.J' k := by
      change k ∈ H.J k
      rw [H.image_first]
      exact H.step₁
    have atK := (H.elem.mem_iff _ _).mp hk
    have p := (H.elem.forest f).initial_mem atK step
    have ev : (H.J' E) ‘ (H.J' k) = H.J' (E ‘ k) := by
      simpa [Function.comp_def,eq_comm] using H.elem value.dfn ![E ‘ k,E,k]
    rw [ev] at p
    have id : (initial (H.J' E) H.gap).val = initial E k := by
      unfold initial node
      rw [H.val_pair,H.val_pair,H.val_diagonal,H.levels_through_gap f short _ (mem_succ_self _)]
    rw [← id]
    exact p
  intro h
  have bad := f.len_mem hk h (initial_raw E k).ne
  rw [initial_len] at bad
  exact mem_irrefl k bad

theorem source_graph :
    E ‘ (succ d) ∈ H.Target ∧ ∃ g ∈ H.Target, IsFunction g ∧ domain g = E ‘ (succ d) ∧
      ∀ i ∈ E ‘ (succ d), g ‘ i = H.J i :=
  H.old_level_and_graph f (H.forest_bounds f).2

omit f in
private theorem width_card : CardLE (succ (succ d)) d := by
  have m := H.inaccessible.2.2
  let R (i x : V) := x = succ d ∨ x = d ∨ x = i
  apply card_of_short_layers m R (by unfold R; definability)
  · intro x hx
    rcases mem_succ_iff.mp hx with eq|u
    · exact ⟨_,m.2.1,.inl eq⟩
    rcases mem_succ_iff.mp u with eq|sm
    · exact ⟨_,m.2.1,.inr (.inl eq)⟩
    exact ⟨_,sm,.inr (.inr rfl)⟩
  intro i _
  refine ⟨_,((Short.singleton m i).add_point m d).add_point m (succ d),?_⟩
  intro x _ r
  simpa only [mem_insert,mem_singleton_iff] using r

/-- A single target parameter listing all the original families. This
does not identify these sets with the target's own recursive families. -/
theorem source_history :
    ∃ G : ↥H.Target, ∀ t ∈ succ H.oldWidth, (G ‘ t).val = E ‘ t.val := by
  let A := succ H.oldWidth
  have av : A.val = succ (succ d) := by unfold A; rw [H.val_succ,H.val_old]
  obtain ⟨e,cover⟩ := cover_of_cardLE (show CardLE A.val d by rw [av]; exact H.width_card)
  obtain ⟨g,read⟩ := Graph.exists_of_def A.val (fun t => E ‘ t) (by definability)
  obtain ⟨_,hg⟩ := g.total
  have val (t : ↥H.Target) (ht : t ∈ A) : g.code ‘ t.val = E ‘ t.val := read _ ht
  have inside : g.code ∈ H.Target := by
    apply H.graph_covered cover (fun _ m => H.ultra.transitive H.well A.property m)
      (IsFunction.of_mem hg) (domain_eq_of_mem_function hg)
    intro t ht
    obtain ⟨q,hq,rfl⟩ := H.val_mem.mp ht
    rw [val q hq]
    exact H.old_level_mem f (H.forest_bounds f).2 hq
  let G : ↥H.Target := ⟨g.code,inside⟩
  refine ⟨G,?_⟩
  intro t ht
  let y : ↥H.Target := ⟨E ‘ t.val,H.old_level_mem f (H.forest_bounds f).2 ht⟩
  have pair (b : ↥H.Target) : ⟨t,b⟩ₖ ∈ G ↔ ⟨t.val,b.val⟩ₖ ∈ g.code := by
    change (⟨t,b⟩ₖ : ↥H.Target).val ∈ g.code ↔ _
    rw [H.val_pair]
  have p : ⟨t,y⟩ₖ ∈ G := by
    rw [pair]
    change ⟨t.val,E ‘ t.val⟩ₖ ∈ g.code
    rw [← val t ht]
    exact (Positive.at_argument hg ht).1
  have eq : G ‘ t = y := Positive.value_at p (fun b q =>
    Subtype.ext ((value_eq hg ((pair _).mp q)).symm.trans (val t ht)))
  exact congrArg Subtype.val eq

/-- Equality at all earlier arguments is available at the point of
comparison. The induction is on a formula of the target with parameters
G and J(E). It does not use external well-foundedness. -/
theorem same_of_local
    (step : ∀ t ∈ succ H.oldWidth, H.gap ∈ t → E ‘ t.val ∈ H.Target →
      (∀ q ∈ t, ((H.J' E) ‘ q).val = E ‘ q.val) →
      ((H.J' E) ‘ t).val = E ‘ t.val) : H.SameFamilies E := by
  obtain ⟨G,read⟩ := H.source_history f
  obtain ⟨small,bd⟩ := H.forest_bounds f
  have o := H.old_ordinal
  have os : IsOrdinal (succ H.oldWidth) := IsOrdinal.succ
  have low := H.levels_through_gap f small
  have all : ∀ t ∈ succ H.oldWidth, (H.J' E) ‘ t = G ‘ t := by
    refine set_induction (fun t => t ∈ succ H.oldWidth → (H.J' E) ‘ t = G ‘ t)
      (by aesop (config := { terminal := true, enableSimp := false }) (rule_sets := [Definability])) ?_
    intro t ih ht
    apply Subtype.ext
    rw [read t ht]
    have ot := IsOrdinal.of_mem ht
    have ok := IsOrdinal.of_mem H.gap_mem
    rcases IsOrdinal.mem_trichotomy t H.gap with lt|eq|gt
    · exact low t (mem_subset_refl _ _ lt)
    · exact low t (mem_succ_iff.mpr (.inl eq))
    apply step t ht gt (H.old_level_mem f bd ht)
    intro q hq
    have mem := os.transitive _ ht _ hq
    rw [ih q hq mem,read q mem]
  intro t ht
  rw [all _ ht,read _ ht]

/-- The two cardinal inputs, the old critical level and the full domain
of the new graph are supplied here. This gives actual Q codes at every
request in the arithmetic interpretation of the source. -/
theorem realizes_q_of_same (same : H.SameFamilies E) : Internal.Realizes V true := by
  have od := H.last.1
  have hk := mem_subset_refl _ _ (mem_subset_refl _ _ (H.middle_sub _ H.step₁))
  have w := H.agreement_of_families f same
    (fun _ m => H.critical_label_fixed (H.forest_bounds f).1 m f hk)
  obtain ⟨e,enum⟩ := f.enum_succ H.inaccessible.2.2 (mem_succ_self _)
  have new := (H.new_iff row).mpr (w.new_row f enum)
  have pad := H.pads_of_preserves (H.preserves_of_old (w.old f))
  obtain ⟨a⟩ := hierarchy d
  intro n
  obtain ⟨v,u,h⟩ := H.windows pad new n.val (Internal.nat n)
  obtain ⟨_,⟨t⟩⟩ := a.family.extract a.member a.moves a.reads h
  obtain ⟨_,_,_,_,valid,marks,win⟩ := t.encode
  exact (Code.fill valid marks win).bound

end Huge.Witness

/-- This is a proof obligation on the two recursive hierarchies alone.
The comparison has access both to the source level inside the target
and to the equality of every earlier level. -/
def LocalTreeComparison : Prop :=
  ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
    ∀ k l d U : V, ∀ H : Huge.Witness k l d U, ∀ E : V,
      Forest (succ (succ d)) E Interaction →
      ∀ t ∈ succ H.oldWidth, H.gap ∈ t → E ‘ t.val ∈ H.Target →
        (∀ q ∈ t, ((H.J' E) ‘ q).val = E ‘ q.val) →
        ((H.J' E) ‘ t).val = E ‘ t.val

theorem upper_Q_of_local_tree_comparison (step : LocalTreeComparison) :
    twoHuge ⊢ Omega.translation.translate Q := by
  apply (upper_iff true).mpr
  intro V _ _ _ k l d U H
  have od := H.last.1
  obtain ⟨E,f⟩ := concrete_forest (I := succ (succ d)) IsOrdinal.succ
  exact H.realizes_q_of_same f (H.same_of_local f (step V k l d U H E f))

theorem upper_F_of_local_tree_comparison (step : LocalTreeComparison) :
    twoHuge ⊢ Omega.translation.translate F :=
  upper_of_q base_subset (upper_Q_of_local_tree_comparison step)

end Cardinals.Triples
end
