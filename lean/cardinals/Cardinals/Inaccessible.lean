module

public import Cardinals.Derived
public import Mathlib.SetTheory.Cardinal.Regular

/-! Calibrating the index order. A normal measure forces the order itself to
be an initial ordinal. In particular an arbitrary critical index cannot be
silently treated as a cardinal. -/
@[expose] public section

open Cardinal Ordinal Order Set Filter

namespace Cardinals.NormalMeasure
universe u
variable {α : Type u} [LinearOrder α] [WellFoundedLT α] (μ : NormalMeasure α)

include μ

/-- A short cofinal enumeration would have a closure point above its entire domain. -/
theorem type_eq : typeLT α = (Order.cof α).ord := by
  have upper : (Order.cof α).ord ≤ typeLT α :=
    Cardinal.ord_le.mpr (by simpa using Order.cof_le_cardinalMk α)
  refine le_antisymm (le_of_not_gt ?_) upper
  intro h
  obtain ⟨S, cofinal, hS⟩ := Ordinal.exists_ord_cof_eq α
  obtain ⟨e⟩ := Ordinal.type_lt_iff.mp (hS.trans_lt h)
  let f := Function.extend e.toRelEmbedding (Subtype.val : S → α) id
  have d := μ.diagonal (fun i => Ioi (f i)) (fun i => μ.tail (f i))
  obtain ⟨b, hb, hd⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem (μ.tail e.top) d)
  obtain ⟨x, hx, hbx⟩ := cofinal b
  let i : S := ⟨x, hx⟩
  have hi : f (e i) < b := hd _ (lt_trans (e.lt_top i) hb)
  rw [show f (e i) = x from e.toRelEmbedding.injective.extend_apply Subtype.val id i] at hi
  exact (not_lt_of_ge hbx) hi

/-- Two indices above the coding segment agree on every bit. -/
theorem strongPrelimit : IsStrongPrelimit (#α) := by
  intro c hc
  let β := c.ord.ToType
  have ht : typeLT β < typeLT α := by
    rw [show typeLT β = c.ord from type_toType _]
    exact (ord_lt_ord.mpr hc).trans_le (ord_le.mpr (by simp))
  obtain ⟨e⟩ := Ordinal.type_lt_iff.mp ht
  have size : #(Set β) = 2 ^ c := by simp [β]
  rw [← size]
  by_contra! h
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp h
  obtain ⟨H, _, coh, hH⟩ := μ.coherent_subset (S := Set.univ) univ_mem
    (fun a => e.toRelEmbedding '' (g a))
  obtain ⟨x, hx, he⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hH (μ.tail e.top))
  obtain ⟨y, hy, hxy⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hH (μ.tail x))
  have eq : g x = g y := by
    ext i
    have equiv := coh x hx y hy hxy (e i) (lt_trans (e.lt_top i) he)
    simpa only [Set.mem_image, e.toRelEmbedding.injective.eq_iff, exists_eq_right] using equiv
  exact (ne_of_lt (show x < y from hxy)) (g.injective eq)

end Cardinals.NormalMeasure

namespace Cardinals.NormalMeasure
universe u
variable {κ : Ordinal.{u}} (μ : NormalMeasure (Set.Iio κ))

include μ

theorem initial_cof : κ = κ.cof.ord := by
  have h := μ.type_eq
  rw [Ordinal.type_lt_Iio, Ordinal.cof_Iio, ← Ordinal.lift_cof, ← Cardinal.lift_ord] at h
  exact Ordinal.lift_inj.mp h

theorem initial : κ.card.ord = κ := by
  have hc : κ.card = κ.cof := by
    simpa only [card_ord] using congrArg Ordinal.card μ.initial_cof
  exact (congrArg Cardinal.ord hc).trans μ.initial_cof.symm

theorem uncountable : ℵ₀ < κ.card := by
  have up (i : Set.Iio κ) : ∃ j : Set.Iio κ, i < j :=
    Ultrafilter.nonempty_of_mem (μ.tail i)
  choose f hf using up
  have d := μ.diagonal (fun i => Ioi (f i)) (fun i => μ.tail (f i))
  obtain ⟨a, _⟩ := Ultrafilter.nonempty_of_mem (f := μ.U) (univ_mem : (univ : Set (Set.Iio κ)) ∈ μ.U)
  obtain ⟨b, hab, hb⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem (μ.tail a) d)
  have lim : IsSuccLimit b.val := by
    refine ⟨fun h => (not_le_of_gt (show a.val < b.val from hab)) (h (le_of_lt hab)),
      isSuccPrelimit_of_succ_lt ?_⟩
    intro x hx
    let i : Set.Iio κ := ⟨x, hx.trans b.property⟩
    exact (Order.succ_le_of_lt (show x < (f i).val from hf i)).trans_lt (hb i hx)
  rw [← ord_lt_ord, ord_aleph0, μ.initial]
  exact (omega0_le_of_isSuccLimit lim).trans_lt b.property

theorem inaccessible : κ.card.IsInaccessible where
  aleph0_lt := μ.uncountable
  le_cof_ord := by
    rw [μ.initial]
    exact le_of_eq (by simpa only [card_ord] using congrArg Ordinal.card μ.initial_cof)
  isStrongPrelimit := by
    intro x hx
    have lt : Cardinal.lift.{u+1} x < #(Set.Iio κ) := by
      rw [cardinalMk_Iio, Cardinal.lift_lt]
      exact hx
    have h := μ.strongPrelimit lt
    rw [cardinalMk_Iio, ← Cardinal.lift_two.{u+1, u}, ← Cardinal.lift_power, Cardinal.lift_lt] at h
    exact h

end Cardinals.NormalMeasure

namespace Cardinals
universe u
variable {κ θ : Ordinal.{u}}

/-- The κ-completeness test uses families indexed by each ordinal δ < κ. -/
def Measurable (c : Cardinal.{u}) : Prop :=
  ℵ₀ < c ∧ ∃ U : Ultrafilter (Iio c.ord),
    (∀ i, {i} ∉ U) ∧ ∀ δ < c.ord, ∀ A : Iio δ → Set (Iio c.ord),
      (∀ i, A i ∈ U) → (⋂ i, A i) ∈ U

theorem NormalMeasure.complete (μ : NormalMeasure (Iio κ)) (δ : Ordinal) (hδ : δ < κ)
    (A : Iio δ → Set (Iio κ)) (hA : ∀ i, A i ∈ μ.U) : (⋂ i, A i) ∈ μ.U := by
  classical
  let B (i : Iio κ) := if h : i.val < δ then A ⟨i.val, h⟩ else univ
  have large (i : Iio κ) : B i ∈ μ.U := by
    unfold B
    split
    · exact hA _
    · exact univ_mem
  apply Filter.mem_of_superset (Filter.inter_mem (μ.tail ⟨δ,hδ⟩) (μ.diagonal B large))
  rintro b ⟨hb, hd⟩
  apply Set.mem_iInter.mpr
  intro i
  have h := hd ⟨i.val, i.property.trans hδ⟩ (show i.val < b.val from lt_trans i.property hb)
  simpa [B, show i.val < δ from i.property] using h

theorem NormalMeasure.measurable (μ : NormalMeasure (Iio κ)) : Measurable κ.card := by
  refine ⟨μ.uncountable, ?_⟩
  rw [μ.initial]
  refine ⟨μ.U, fun i hi => ?_, μ.complete⟩
  obtain ⟨j, hji, hj⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hi (μ.tail i))
  exact (ne_of_lt (show i < j from hj)) (Set.mem_singleton_iff.mp hji).symm

/-- A concrete application to the iterated ineffability target. This gives one
cardinal at every external budget, without asserting a proper class of them. -/
theorem RankMap.consequences (e : RankMap κ θ) :
    κ.card.ord = κ ∧ κ.card.IsInaccessible ∧ Measurable κ.card ∧
      ∀ o : Ordinal.{u}, Positive o (univ : Set (Iio κ)) :=
  ⟨e.measure.initial, e.measure.inaccessible, e.measure.measurable, e.positive⟩

end Cardinals
