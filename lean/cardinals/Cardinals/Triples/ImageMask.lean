module

public import Cardinals.Triples.CollapsedRows

/-!
# The new mask at every prefix

Let d be the last source cardinal and ξ its image. The new mask contains
the image of d, including the endpoint ξ. Its restriction to t has order
type q, where i belongs to q exactly when i ≤ d and J(i) < t. The proof
uses the graph of the collapsed embedding in the source. It does not
assume continuity at a gap of the image.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {k l d U t v : V} (H : Witness k l d U)

def mask (t : V) : V := (insert (H.J d) (H.ultra.collapse H.well H.ultra.seed)) ∩ t

def width (t : V) : V := sep (succ d) (fun i => H.J i ∈ t) (by unfold J; definability)

include H

theorem in_width (i : V) : i ∈ H.width t ↔ i ∈ succ d ∧ H.J i ∈ t :=
  mem_sep_iff

theorem in_mask (x : V) : x ∈ H.mask t ↔ ∃ i ∈ H.width t, H.J i = x := by
  rw [mask,mem_inter_iff,mem_insert,H.seed]
  constructor
  · rintro ⟨rfl | ⟨i,hi,rfl⟩,hx⟩
    · exact ⟨d,(H.in_width _).mpr ⟨mem_succ_self _,hx⟩,rfl⟩
    exact ⟨i,(H.in_width _).mpr ⟨mem_subset_refl _ _ hi,hx⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨id',it⟩ := (H.in_width i).mp hi
    refine ⟨?_,it⟩
    rcases mem_succ_iff.mp id' with rfl | h
    · exact .inl rfl
    exact .inr ⟨_,h,rfl⟩

theorem width_mono (h : v ⊆ t) : H.width v ⊆ H.width t := by
  intro x hx
  obtain ⟨b,a⟩ := (H.in_width x).mp hx
  exact (H.in_width x).mpr ⟨b,h _ a⟩

theorem width_ordinal [ot : IsOrdinal t] : IsOrdinal (H.width t) := by
  have od := H.last.1
  have os := IsOrdinal.succ (α := d)
  refine IsOrdinal.of_transitive_of_isOrdinal ⟨?_⟩ (fun x hx =>
    IsOrdinal.of_mem ((H.in_width x).mp hx).1)
  intro x hx y hy
  obtain ⟨xd,xt⟩ := (H.in_width x).mp hx
  exact (H.in_width _).mpr ⟨os.transitive _ xd _ hy,
    ot.transitive _ xt _ ((H.ultra.image_mem H.well _ _).mpr hy)⟩

theorem mask_enumeration :
    ∃ f, Bij f (H.width t) (H.mask t) ∧ ∀ i ∈ H.width t, f ‘ i = H.J i := by
  obtain ⟨f,hf,eq⟩ := bounded_choice (H.width t) (H.mask t) (fun i y => y = H.J i)
    (by unfold J; definability) (fun i hi => ⟨_,(H.in_mask _).mpr ⟨i,hi,rfl⟩,rfl⟩)
  refine ⟨f,⟨hf,?_,?_⟩,eq⟩
  · intro a b y ay by'
    have ea := (eq a (mem_of_mem_functions hf ay).1).symm.trans (value_eq hf ay)
    have eb := (eq b (mem_of_mem_functions hf by').1).symm.trans (value_eq hf by')
    exact H.ultra.elementary.injective ((H.ultra.collapse_eq H.well _ _).mp (ea.trans eb.symm))
  · apply subset_antisymm (range_subset_of_mem_function hf)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (H.in_mask _).mp hx
    rw [← eq i hi]
    exact value_mem_range hf hi

theorem mask_orderType : OrderType (H.mask t) (H.width t) := by
  obtain ⟨f,hf,eq⟩ := H.mask_enumeration (t := t)
  refine ⟨f,hf,?_⟩
  intro i hi j hj
  rw [eq _ hi,eq _ hj]
  exact (H.ultra.image_mem H.well _ _).symm

theorem width_full : H.width (succ (H.J d)) = succ d := by
  ext i
  rw [H.in_width]
  refine and_iff_left_of_imp ?_
  intro hi
  rcases mem_succ_iff.mp hi with rfl | h
  · exact mem_succ_self _
  exact mem_subset_refl _ _ ((H.ultra.image_mem H.well _ _).mpr h)

theorem image_succ (x : V) : H.J (succ x) = succ (H.J x) := by
  ext z
  unfold J Ultra.image
  rw [H.ultra.elementary.succ_map,H.ultra.collapse_down,mem_succ_iff,
    H.ultra.collapse_down]
  simp only [mem_succ_iff,or_and_right,exists_or,exists_eq_left]
  exact or_congr eq_comm Iff.rfl

theorem image_ordinal {x : V} (hx : IsOrdinal x) : IsOrdinal (H.J x) :=
  H.ultra.collapse_ord H.well ((H.ultra.elementary.ordinal_iff _).mp hx)

/-- The restriction R_t of an image at width J(q) is defined even at gaps. -/
theorem width_bound [ot : IsOrdinal t] (ht : t ⊆ succ (H.J d)) : t ⊆ H.J (H.width t) := by
  have oq := H.width_ordinal (t := t)
  have od := H.last.1
  have oi := H.image_ordinal oq
  have sub : H.width t ⊆ succ d := fun i hi => ((H.in_width _).mp hi).1
  rcases IsOrdinal.subset_iff.mp sub with eq | lt
  · rwa [eq,H.image_succ]
  rcases IsOrdinal.mem_trichotomy t (H.J (H.width t)) with h | h | h
  · exact oi.transitive _ h
  · exact h ▸ subset_refl _
  exact (mem_irrefl _ ((H.in_width _).mpr ⟨lt,h⟩)).elim

/-- At or below the first image, the width is the part strictly below k. -/
theorem width_low (h : t ⊆ l) (i : V) : i ∈ H.width t ↔ i ∈ t ∧ i ∈ k := by
  rw [H.in_width]
  constructor
  · rintro ⟨_,hit⟩
    have ik := (H.ultra.image_mem H.well _ _).mp
      (show H.J i ∈ H.J k by rw [H.image_first]; exact h _ hit)
    rw [H.fixed _ ik] at hit
    exact ⟨hit,ik⟩
  · rintro ⟨it,ik⟩
    exact ⟨mem_subset_refl _ _ (H.middle_sub _ (H.first_sub _ ik)),by rwa [H.fixed _ ik]⟩

theorem mask_low (h : t ⊆ l) : H.mask t = H.width t := by
  ext x
  rw [H.in_mask]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rwa [H.fixed i ((H.width_low h _).mp hi).2]
  exact fun hx => ⟨x,hx,H.fixed x ((H.width_low h _).mp hx).2⟩

theorem full_below (h : t ⊆ k) : H.mask t = t ∧ H.width t = t := by
  have eq := H.mask_low (subset_trans h H.first_sub)
  rw [eq,and_self]
  ext i
  rw [H.width_low (subset_trans h H.first_sub)]
  exact and_iff_left_of_imp (h i)

theorem first_gap [ot : IsOrdinal t] (kt : k ∈ t) (tl : t ⊆ l) :
    H.mask t = k ∧ H.width t = k := by
  rw [H.mask_low tl,and_self]
  ext i
  rw [H.width_low tl]
  exact and_iff_right_of_imp (ot.transitive _ kt _)

theorem omitted : k ∉ H.mask t := by
  intro h
  obtain ⟨i,_,eq⟩ := (H.in_mask _).mp h
  have ik := (H.ultra.image_mem H.well _ _).mp
    (show H.J i ∈ H.J k by rw [H.image_first,eq]; exact H.step₁)
  rw [H.fixed _ ik] at eq
  exact mem_irrefl k (eq ▸ ik)

/-- If t were contained in its index set, all three successive images
would have to lie below t. The last image cannot be an index. -/
theorem width_lt [ot : IsOrdinal t] (kt : k ∈ t) : H.width t ∈ t := by
  have oq := H.width_ordinal (t := t)
  suffices h : ¬t ⊆ H.width t by
    exact IsOrdinal.mem_iff_subset_and_not_subset.mpr
      ⟨(IsOrdinal.subset_or_supset _ _).resolve_right h,h⟩
  intro h
  have next (x : V) (hx : x ∈ t) := ((H.in_width x).mp (h x hx)).2
  have lt := next k kt
  rw [H.image_first] at lt
  have dt := next l lt
  rw [H.image_middle] at dt
  have jd := ((H.in_width _).mp (h _ (next d dt))).1
  rcases mem_succ_iff.mp jd with eq | lt
  · have hd := H.critical_sequence.2.2.2
    rw [eq] at hd
    exact mem_irrefl d hd
  exact mem_asymm lt H.critical_sequence.2.2.2

theorem past_end : H.J d ∉ H.width t := by
  intro h
  have big := H.critical_sequence.2.2.2
  rcases mem_succ_iff.mp ((H.in_width _).mp h).1 with eq | lt
  · rw [eq] at big
    exact mem_irrefl d big
  exact mem_asymm lt big

/-- The ordinal action of the mask enumeration, saturated at t. -/
def atWidth (t i : V) : V := by
  classical
  exact if i ∈ H.width t then H.J i else t

theorem at_inside {i : V} (hi : i ∈ H.width t) : H.atWidth t i = H.J i := by
  classical
  exact ite_eq_left hi

theorem at_outside {i : V} (hi : i ∉ H.width t) : H.atWidth t i = t := by
  classical
  exact ite_eq_right hi

theorem first_move [ot : IsOrdinal t] (kt : k ∈ t) :
    (∀ i ∈ k, H.atWidth t i = i) ∧ H.atWidth t k ≠ k := by
  constructor
  · intro i hi
    have ins : i ∈ H.width t := (H.in_width _).mpr
      ⟨mem_subset_refl _ _ (H.middle_sub _ (H.first_sub _ hi)),
        by rw [H.fixed _ hi]; exact ot.transitive _ kt _ hi⟩
    rw [H.at_inside ins,H.fixed _ hi]
  intro eq
  by_cases h : k ∈ H.width t
  · exact H.omitted (t := t) ((H.in_mask _).mpr ⟨k,h,(H.at_inside h).symm.trans eq⟩)
  rw [H.at_outside h] at eq
  exact mem_irrefl k (eq ▸ kt)

theorem crossing [IsOrdinal t] (kt : k ∈ t) : (H.atWidth t)^[4] k = t := by
  have stop := H.at_outside (mem_asymm (H.width_lt kt))
  change H.atWidth t (H.atWidth t (H.atWidth t (H.atWidth t k))) = t
  by_cases h : k ∈ H.width t
  · rw [H.at_inside h,H.image_first]
    by_cases j : l ∈ H.width t
    · rw [H.at_inside j,H.image_middle]
      by_cases u : d ∈ H.width t
      · rw [H.at_inside u,H.at_outside H.past_end]
      rw [H.at_outside u,stop]
    rw [H.at_outside j,stop,stop]
  rw [H.at_outside h,stop,stop,stop]

theorem last_window :
    let f := H.atWidth (succ (H.J d))
    f k = l ∧ f l = d ∧ f d = H.J d ∧ f (H.J d) = succ (H.J d) := by
  have inside (i : V) (hi : i ∈ succ d) : H.atWidth (succ (H.J d)) i = H.J i :=
    H.at_inside (by rw [H.width_full]; exact hi)
  exact ⟨(inside _ (mem_subset_refl _ _ (H.middle_sub _ H.step₁))).trans H.image_first,
    (inside _ (mem_subset_refl _ _ H.step₂)).trans H.image_middle,
    inside _ (mem_succ_self _),H.at_outside H.past_end⟩

theorem prefix_mem [IsOrdinal t] (ht : t ⊆ succ (H.J d)) : t ∈ H.Target := by
  have o := H.image_ordinal H.last.1
  have mem : succ (H.J d) ∈ H.Target :=
    (H.ultra.collapse_onto H.well _).mpr ⟨H.ultra.j (succ d),H.image_succ d⟩
  rcases IsOrdinal.subset_iff.mp ht with eq | lt
  · rwa [eq]
  exact H.ultra.transitive H.well mem lt

theorem mask_mem [IsOrdinal t] (ht : t ⊆ succ (H.J d)) : H.mask t ∈ H.Target := by
  obtain ⟨T,rfl⟩ := (H.ultra.collapse_onto H.well _).mp (H.prefix_mem ht)
  apply (H.ultra.collapse_onto H.well _).mpr
  refine ⟨(insert (H.ultra.j d) H.ultra.seed) ∩ T,mem_ext_iff.mpr ?_⟩
  intro x
  rw [H.ultra.collapse_down,mask,mem_inter_iff,mem_insert]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨a,t⟩ := mem_inter_iff.mp hb
    rw [H.ultra.collapse_mem,H.ultra.collapse_mem]
    exact ⟨(mem_insert.mp a).imp (fun eq => congrArg _ eq) id,t⟩
  · rintro ⟨a,t⟩
    obtain ⟨b,hb,rfl⟩ := (H.ultra.collapse_down H.well _ _).mp t
    refine ⟨b,mem_inter_iff.mpr ⟨mem_insert.mpr ?_,hb⟩,rfl⟩
    exact a.imp (H.ultra.collapse_eq H.well _ _).mp (H.ultra.collapse_mem H.well _ _).mp

end Cardinals.Triples.Huge.Witness
end

