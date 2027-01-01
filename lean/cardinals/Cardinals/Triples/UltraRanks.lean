module

public import Cardinals.Triples.UltraInaccessible

/-!
# Placing the old ordinates inside the target

Invert the increasing enumeration of the seed, with one additional value
for the old endpoint. This one graph in the target simultaneously locates
all old ordinals through the endpoint, including both critical images.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {S B D t f g k l d U : V}

/-- Agreement on an initial segment of two increasing enumerations.
Use definable induction in the given structure. -/
theorem index_at_cut [od : IsOrdinal D] [ot : IsOrdinal t] (bd : B ∈ D) (ts : t ∈ S)
    (full : Bij f D S) (fo : ∀ i ∈ D, ∀ j ∈ D, (i ∈ j ↔ f ‘ i ∈ f ‘ j))
    (part : Bij g B (S ∩ t)) (go : ∀ i ∈ B, ∀ j ∈ B, (i ∈ j ↔ g ‘ i ∈ g ‘ j)) :
    f ‘ B = t := by
  have ob := IsOrdinal.of_mem bd
  have sub : B ⊆ D := od.transitive _ bd
  have agree : ∀ i ∈ B, f ‘ i = g ‘ i := by
    refine set_induction (fun i => i ∈ B → f ‘ i = g ‘ i) (by definability) ?_
    intro i ih ib
    have id' := sub _ ib
    obtain ⟨r,rd,eq⟩ := full.onto (mem_inter_iff.mp (part.into ib)).1
    have oi := IsOrdinal.of_mem id'
    have or' := IsOrdinal.of_mem rd
    rcases IsOrdinal.mem_trichotomy (α := i) (β := r) with lt | same | gt
    · have p := (fo _ id' _ rd).mp lt
      rw [eq] at p
      have fit := ot.transitive _ (mem_inter_iff.mp (part.into ib)).2 _ p
      obtain ⟨q,qb,hq⟩ := part.onto (mem_inter_iff.mpr ⟨full.into id',fit⟩)
      have qi := (go _ qb _ ib).mpr (by rwa [hq])
      have eq' := inj_eval full.1 full.2.1 (sub _ qb) id' ((ih q qi qb).trans hq)
      exact (mem_irrefl i (eq' ▸ qi)).elim
    · exact same.symm ▸ eq
    · have rb := ob.transitive _ ib _ gt
      have eq' := inj_eval part.1 part.2.1 rb ib ((ih _ gt rb).symm.trans eq)
      exact (mem_irrefl i (eq' ▸ gt)).elim
  obtain ⟨r,rd,eq⟩ := full.onto ts
  have or' := IsOrdinal.of_mem rd
  rcases IsOrdinal.mem_trichotomy (α := B) (β := r) with lt | same | gt
  · have p := (fo _ bd _ rd).mp lt
    rw [eq] at p
    obtain ⟨q,qb,hq⟩ := part.onto (mem_inter_iff.mpr ⟨full.into bd,p⟩)
    have same := inj_eval full.1 full.2.1 (sub _ qb) bd ((agree q qb).trans hq)
    exact (mem_irrefl B (same ▸ qb)).elim
  · exact same.symm ▸ eq
  · have p := (mem_inter_iff.mp (part.into gt)).2
    rw [← agree _ gt,eq] at p
    exact (mem_irrefl _ p).elim

theorem identity_orderType (X : V) : OrderType X X := by
  obtain ⟨f,hf,h⟩ := bounded_choice X X (fun i y => y = i)
    (by definability) (fun i hi => ⟨i,hi,rfl⟩)
  refine ⟨f,⟨hf,?_,?_⟩,?_⟩
  · intro a b y ay by'
    have x := (h a (mem_of_mem_functions hf ay).1).symm.trans (value_eq hf ay)
    have z := (h b (mem_of_mem_functions hf by').1).symm.trans (value_eq hf by')
    exact x.trans z.symm
  · apply subset_antisymm (range_subset_of_mem_function hf)
    intro a ha
    have p := value_mem_range hf ha
    rwa [h _ ha] at p
  · intro i hi j hj
    rw [h _ hi,h _ hj]

namespace Witness
variable (W : Witness k l d U)

/-- A target graph gives the ordinal named by each source point through d. -/
structure Placement (p : W.ultra.Model) : Prop where
  graph : ∃ Y : W.ultra.Model, p ∈ Y ^ (succ (W.ultra.j d))
  into : ∀ x ∈ succ d, p ‘ (W.ultra.j x) ∈ W.ultra.j d
  strict : ∀ x ∈ succ d, ∀ y ∈ succ d, x ∈ y → p ‘ (W.ultra.j x) ∈ p ‘ (W.ultra.j y)
  inverse : ∃ f, Bij f (W.ultra.j l) W.ultra.seed ∧
    (∀ i ∈ W.ultra.j l, ∀ j ∈ W.ultra.j l, (i ∈ j ↔ f ‘ i ∈ f ‘ j)) ∧
    ∀ x ∈ d, p ‘ (W.ultra.j x) ∈ W.ultra.j l ∧ f ‘ (p ‘ (W.ultra.j x)) = W.ultra.j x
  first : p ‘ (W.ultra.j k) = W.ultra.seed ∩ W.ultra.j k
  middle : p ‘ (W.ultra.j l) = W.ultra.j k
  last : p ‘ (W.ultra.j d) = W.ultra.j l

include W

theorem seed_at_middle (f : W.ultra.Model)
    (hf : Bij f (W.ultra.j l) W.ultra.seed)
    (inc : ∀ i ∈ W.ultra.j l, ∀ j ∈ W.ultra.j l, (i ∈ j ↔ f ‘ i ∈ f ‘ j)) :
    f ‘ (W.ultra.j k) = W.ultra.j l := by
  obtain ⟨g,hg,go⟩ := W.seed_types.1
  have o := W.middle_image.1
  have lt := (W.ultra.elementary.mem_iff _ _).mp W.step₁
  exact index_at_cut lt ((W.seed_iff _).mpr ⟨_,W.step₂,rfl⟩) hf inc hg go

theorem seed_at_first (f : W.ultra.Model)
    (hf : Bij f (W.ultra.j l) W.ultra.seed)
    (inc : ∀ i ∈ W.ultra.j l, ∀ j ∈ W.ultra.j l, (i ∈ j ↔ f ‘ i ∈ f ‘ j)) :
    f ‘ (W.ultra.seed ∩ W.ultra.j k) = W.ultra.j k := by
  obtain ⟨g,hg,go⟩ := identity_orderType (W.ultra.seed ∩ W.ultra.j k)
  have o := W.middle_image.1
  have ok := W.first_image.1
  have lt := o.transitive _ ((W.ultra.elementary.mem_iff _ _).mp W.step₁) _ W.critical.2.1
  exact index_at_cut lt ((W.seed_iff _).mpr ⟨_,W.middle_sub _ W.step₁,rfl⟩) hf inc hg go

/-- Compute the simultaneous placement, including the value at d where
the seed enumeration itself has no inverse. -/
theorem placement : ∃ p, W.Placement p := by
  let h := W.ultra
  obtain ⟨f,hf,inc⟩ := W.seed_types.2
  have hj := h.elementary
  let R (x y : h.Model) := (x = h.j d ∧ y = h.j l) ∨
    (x ≠ h.j d ∧ y ∈ h.j l ∧ f ‘ y = x)
  obtain ⟨Y,p,funP,good⟩ := internal_choice (succ (h.j d)) R (by unfold R; definability)
  have last : p ‘ (h.j d) = h.j l := by
    have eq := good _ (mem_succ_self _) ⟨_,.inl ⟨rfl,rfl⟩⟩
    exact (eq.resolve_right (fun t => t.1 rfl)).2
  have below (x : V) (hx : x ∈ d) :
      p ‘ (h.j x) ∈ h.j l ∧ f ‘ (p ‘ (h.j x)) = h.j x := by
    have ne : h.j x ≠ h.j d := fun e => mem_irrefl d (hj.injective e ▸ hx)
    obtain ⟨z,hz,eq⟩ := hf.onto ((W.seed_iff _).mpr ⟨x,hx,rfl⟩)
    have out := good _ (mem_subset_refl _ _ ((hj.mem_iff _ _).mp hx))
      ⟨z,.inr ⟨ne,hz,eq⟩⟩
    exact (out.resolve_left (fun t => ne t.1)).2
  have jkl := (hj.mem_iff _ _).mp W.step₁
  have jld := (hj.mem_iff _ _).mp W.step₂
  have kd := W.middle_sub _ W.step₁
  refine ⟨p,⟨Y,funP⟩,?_,?_,?_,?_,?_,last⟩
  · intro x hx
    rcases mem_succ_iff.mp hx with rfl | lt
    · rw [last]; exact jld
    exact ((hj.ordinal_iff _).mp W.last.1).transitive _ jld _ (below x lt).1
  · intro x _ y hy xy
    rcases mem_succ_iff.mp hy with rfl | lt
    · rw [last]; exact (below _ xy).1
    obtain ⟨a,ea⟩ := below x (W.last.1.transitive _ lt _ xy)
    obtain ⟨b,eb⟩ := below y lt
    apply (inc _ a _ b).mpr
    rw [ea,eb]
    exact (hj.mem_iff _ _).mp xy
  · exact ⟨f,hf,inc,below⟩
  · exact inj_eval hf.1 hf.2.1 (below _ kd).1 (W.middle_image.1.transitive _ jkl _ W.critical.2.1)
      ((below _ kd).2.trans (W.seed_at_first f hf inc).symm)
  · exact inj_eval hf.1 hf.2.1 (below _ W.step₂).1 jkl
      ((below _ W.step₂).2.trans (W.seed_at_middle f hf inc).symm)

end Witness
end Cardinals.Triples.Huge
end

