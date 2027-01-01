module

public import Cardinals.Triples.TreeLimit
public import Cardinals.Triples.TreePadding
public import Cardinals.Triples.CollapsedRows

/-!
# The target's own critical level

Given only source bounds below κ, show that the target's level at κ
has exactly the old labels. In particular every one of its labels
satisfies the fixed-point clause used by the new row. No general
comparison of the forest construction across models is assumed.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {k l n U I E : V} (H : Witness k l n U)
include H

/-- The ordinals below the critical point in the uncollapsed model are
exactly the diagonal ordinals below κ. Compute regularity by collapsing
short sequences, and transfer each strong-limit witness separately. -/
theorem seed_cut_inaccessible :
    Inaccessible (H.ultra.seed ∩ H.ultra.j k) := by
  let h := H.ultra
  let K := h.seed ∩ h.j k
  let c := h.collapse H.well
  have cut : c K = k := H.seed_cut
  have ord := (h.elementary.ordinal_iff k).mp H.first.1
  have src := H.first_inaccessible
  refine ⟨IsOrdinal.of_mem H.critical.2.1,?_,?_,?_⟩
  · rw [← h.elementary.omega_map]
    exact (H.critical.2.2 _).mpr ⟨_,H.first.2.1,rfl⟩
  · intro b hb f hf
    have graph : c f ∈ (c K) ^ (c b) := h.collapse_fun H.well hf
    have sm : c b ∈ c K := (h.collapse_mem H.well _ _).mpr hb
    rw [cut] at graph sm
    obtain ⟨d,hd,p⟩ := src.2.2.1 _ sm _ graph
    rw [← cut] at hd
    obtain ⟨u,hu,rfl⟩ := (h.collapse_down H.well _ _).mp hd
    refine ⟨_,hu,fun i hi => ?_⟩
    apply (h.collapse_mem H.well _ _).mp
    rw [← h.collapse_eval H.well hf hi]
    exact p _ ((h.collapse_mem H.well _ _).mpr hi)
  intro b hb
  obtain ⟨r,hr,rfl⟩ := (H.critical.2.2 _).mp hb
  obtain ⟨d,hd,p⟩ := src.2.2.2 r hr
  refine ⟨_,(H.critical.2.2 _).mpr ⟨_,hd,rfl⟩,?_⟩
  simpa [Function.comp_def,p] using
    h.elementary (f“r d. !CardLE.dfn (!power.dfn r) d”) ![r,d]

theorem critical_inaccessible {K : ↥H.Target} (eq : K.val = k) : Inaccessible K := by
  let B := H.ultra.seed ∩ H.ultra.j k
  have same : H.ultra.iso H.well B = K := Subtype.ext (H.seed_cut.trans eq.symm)
  have p := H.ultra.iso_elementary H.well Inaccessible.dfn ![B]
  rw [← same]
  have old : Inaccessible B := H.seed_cut_inaccessible
  simpa [Function.comp_def,old] using p

private theorem embed_eval (f x : V) :
    (H.ultra.embed H.well f) ‘ (H.ultra.embed H.well x) = H.ultra.embed H.well (f ‘ x) := by
  simpa [Function.comp_def,eq_comm] using H.ultra.embed_elementary H.well value.dfn ![f ‘ x,f,x]

variable {A : V → V → Prop} {K J : ↥H.Target} {B : ↥H.Target → ↥H.Target → Prop}
    (src : Forest I E A) (hk : k ∈ I)
    (tgt : Forest J (H.ultra.embed H.well E) B) (hK : K ∈ J) (eq : K.val = k)
    (small : ∀ r ∈ k, ∃ b ∈ k, CardLE (E ‘ r) b)

include small

theorem critical_label_fixed {x : V} (hx : x ∈ E ‘ k) (f : Forest I E A) (hi : k ∈ I) :
    H.J x = x := by
  apply f.label_fixed H hi (subset_refl _) _ hx
  intro r hr
  obtain ⟨b,hb,bd⟩ := small r hr
  exact ⟨b,hb,cover_of_cardLE bd⟩

include eq

theorem critical_small :
    ∀ r ∈ K, ∃ b ∈ K, CardLE ((H.ultra.embed H.well E) ‘ r) b := by
  intro r hr
  have rk : r.val ∈ k := by simpa only [eq] using (show r.val ∈ K.val from hr)
  have same : H.ultra.embed H.well r.val = r := Subtype.ext (H.fixed _ rk)
  obtain ⟨b,hb,bd⟩ := small _ rk
  refine ⟨H.ultra.embed H.well b,?_,?_⟩
  · change H.J b ∈ K.val
    rwa [eq,H.fixed b hb]
  rw [← same,H.embed_eval]
  simpa [Function.comp_def,bd] using H.ultra.embed_elementary H.well CardLE.dfn ![E ‘ r.val,b]

include src hk tgt hK

/-- This is the fixed field of Agreement, with K the target ordinal
whose underlying set is the source critical point. -/
theorem fixed_on_critical_level :
    ∀ x ∈ (H.ultra.embed H.well E) ‘ K, H.ultra.embed H.well x.val = x := by
  intro x hx
  obtain ⟨r,hr,m⟩ := tgt.occurs_earlier (H.critical_inaccessible eq) hK
    (H.critical_small eq small) hx
  have rk : r.val ∈ k := by simpa only [eq] using (show r.val ∈ K.val from hr)
  have same : H.ultra.embed H.well r.val = r := Subtype.ext (H.fixed _ rk)
  rw [← same,H.embed_eval] at m
  obtain ⟨b,hb,bd⟩ := small _ rk
  obtain ⟨e,enum⟩ := cover_of_cardLE bd
  obtain ⟨y,hy,fy⟩ := (H.short_image hb enum x.val).mp m
  have old := src.label_fixed H (src.earlier hk rk) (H.first.1.transitive _ rk)
    (fun t ht => by
      obtain ⟨u,hu,lim⟩ := small _ (H.first.1.transitive _ rk _ ht)
      exact ⟨u,hu,cover_of_cardLE lim⟩) hy
  have xy : x.val = y := fy.symm.trans old
  exact (congrArg (H.ultra.embed H.well) xy).trans (Subtype.ext fy)

/-- Equality at the critical level needs no prior comparison at later
widths. Below K every family is a short image and both limits are unions. -/
theorem critical_level_eq (stable : Stable A) (stable' : Stable B) :
    ((H.ultra.embed H.well E) ‘ K).val = E ‘ k := by
  ext x
  constructor
  · intro m
    let y : ↥H.Target := ⟨x,H.ultra.transitive H.well
      ((H.ultra.embed H.well E) ‘ K).property m⟩
    obtain ⟨r,hr,p⟩ := tgt.occurs_earlier (H.critical_inaccessible eq) hK
      (H.critical_small eq small) (show y ∈ (H.ultra.embed H.well E) ‘ K from m)
    have rk : r.val ∈ k := by simpa only [eq] using (show r.val ∈ K.val from hr)
    have same : H.ultra.embed H.well r.val = r := Subtype.ext (H.fixed _ rk)
    rw [← same,H.embed_eval,← H.fixed_on_critical_level src hk tgt hK eq small y m] at p
    exact src.pad stable hk rk _ ((H.ultra.embed_elementary H.well).mem_iff _ _ |>.mpr p)
  intro m
  obtain ⟨r,hr,p⟩ := src.occurs_earlier H.first_inaccessible hk small m
  have rk : H.ultra.embed H.well r ∈ K := by
    change H.J r ∈ K.val
    rwa [H.fixed _ hr,eq]
  have im := ((H.ultra.embed_elementary H.well).mem_iff _ _).mp p
  rw [← H.embed_eval] at im
  have mem := tgt.pad stable' hK rk _ im
  change H.J x ∈ ((H.ultra.embed H.well E) ‘ K).val at mem
  rwa [H.critical_label_fixed small m src hk] at mem

end Cardinals.Triples.Huge.Witness
end
