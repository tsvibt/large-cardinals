module

public import Cardinals.Triples.UltraCollapse
public import Cardinals.Triples.UltraInaccessible

/-! Exact critical sequence of the collapsed embedding. The increasing
enumerations of the two seed traces can be compared with the original
ordinals by source-model induction, since the embedding is definable. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k l n : V}

namespace Ultra
variable (h : Ultra I U) (well : IsWellFoundedRel (fun _ => True) (Below U))
include h well

theorem collapse_single (x : h.Model) :
    h.collapse well {x} = {h.collapse well x} := by
  ext z
  rw [h.collapse_down]
  simp [eq_comm]

theorem collapse_pair (x y : h.Model) :
    h.collapse well {x,y} = {h.collapse well x,h.collapse well y} := by
  ext z
  rw [h.collapse_down]
  simp [or_and_right,exists_or,eq_comm]

theorem collapse_kpair (x y : h.Model) :
    h.collapse well ⟨x,y⟩ₖ = ⟨h.collapse well x,h.collapse well y⟩ₖ := by
  simp only [kpair,h.collapse_pair well,h.collapse_single well]

theorem collapse_fun {f X Y : h.Model} (hf : f ∈ Y ^ X) :
    h.collapse well f ∈ (h.collapse well Y) ^ (h.collapse well X) := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := (h.collapse_down well _ _).mp hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hf).1 u hu)
    rw [h.collapse_kpair,kpair_mem_iff,h.collapse_mem,h.collapse_mem]
    exact ⟨hx,hy⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (h.collapse_down well _ _).mp ha
    obtain ⟨y,hy,xy⟩ := exists_of_mem_function hf _ hx
    refine ⟨h.collapse well y,?_,?_⟩
    · dsimp only
      rw [← h.collapse_kpair,h.collapse_mem]
      exact xy
    · intro b hb
      obtain ⟨u,hu,eq⟩ := (h.collapse_down well _ _).mp hb
      obtain ⟨v,hv,w,hw,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hf).1 u hu)
      rw [h.collapse_kpair,kpair_iff,h.collapse_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact congrArg _ (IsFunction.unique (hf := IsFunction.of_mem hf) hu xy)

theorem collapse_eval {f X Y x : h.Model} (hf : f ∈ Y ^ X) (hx : x ∈ X) :
    (h.collapse well f) ‘ (h.collapse well x) = h.collapse well (f ‘ x) := by
  apply value_eq (h.collapse_fun well hf)
  rw [← h.collapse_kpair,h.collapse_mem]
  exact (Cardinals.Triples.Positive.at_argument hf hx).1

theorem collapse_ord {B : h.Model} (ord : IsOrdinal B) :
    IsOrdinal (h.collapse well B) := by
  apply isOrdinal_iff.mpr
  constructor
  · constructor
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := (h.collapse_down well _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (h.collapse_down well _ _).mp hy
    exact (h.collapse_mem well _ _).mpr (ord.toIsTransitive.mem_trans hb ha)
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := (h.collapse_down well _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (h.collapse_down well _ _).mp hy
    rw [h.collapse_mem,h.collapse_eq,h.collapse_mem]
    exact ord.trichotomy _ ha _ hb

/-- Rigidity of the comparison map. The argument uses induction in V
over a definable predicate involving the collapsed graph. -/
theorem enum_eq {B e S : h.Model} (ok : IsOrdinal k) (ob : IsOrdinal B)
    (bij : Bij e B S)
    (inc : ∀ x ∈ B, ∀ y ∈ B, (x ∈ y ↔ e ‘ x ∈ e ‘ y))
    (img : ∀ x, x ∈ S ↔ ∃ a ∈ k, h.j a = x) :
    ∀ a ∈ k, ∀ x ∈ B, e ‘ x = h.j a → h.collapse well x = a := by
  let c := h.collapse well
  let P (a : V) := a ∈ k → ∀ z ∈ c B, (c e) ‘ z = h.image well a → z = a
  have defP : ℒₛₑₜ-predicate P := by unfold P; definability
  have all (a : V) : P a := by
    refine set_induction P defP ?_ a
    intro a ih ha z hz eq
    obtain ⟨x,hx,rfl⟩ := (h.collapse_down well _ _).mp hz
    have ex : e ‘ x = h.j a := (h.collapse_eq well _ _).mp
      ((h.collapse_eval well bij.1 hx).symm.trans eq)
    have fix (b : V) (hb : b ∈ a) (y : h.Model) (hy : y ∈ B)
        (ey : e ‘ y = h.j b) : c y = b :=
      ih b hb (ok.toIsTransitive.mem_trans hb ha) (c y) ((h.collapse_mem well _ _).mpr hy)
        ((h.collapse_eval well bij.1 hy).trans (congrArg c ey))
    apply mem_ext_iff.mpr
    intro b
    rw [h.collapse_down]
    constructor
    · rintro ⟨y,yx,rfl⟩
      have hy := ob.toIsTransitive.mem_trans yx hx
      obtain ⟨d,_,ed⟩ := (img _).mp (bij.into hy)
      have da := (h.elementary.mem_iff d a).mpr (by rw [ed,← ex]; exact (inc _ hy _ hx).mp yx)
      change c y ∈ a
      exact (fix d da y hy ed.symm).symm ▸ da
    · intro hb
      obtain ⟨y,hy,ey⟩ := bij.onto ((img _).mpr ⟨b,ok.toIsTransitive.mem_trans hb ha,rfl⟩)
      exact ⟨y,(inc _ hy _ hx).mpr (by rw [ey,ex]; exact (h.elementary.mem_iff _ _).mp hb),
        fix b hb y hy ey⟩
  intro a ha x hx ex
  exact all a ha _ ((h.collapse_mem well _ _).mpr hx)
    ((h.collapse_eval well bij.1 hx).trans (congrArg c ex))

theorem represents_eq {B : h.Model} (ok : IsOrdinal k) (rep : h.Represents k B) :
    h.collapse well B = k := by
  obtain ⟨ob,S,⟨e,bij,inc⟩,img⟩ := rep
  have fix := h.enum_eq well ok ob bij inc img
  apply mem_ext_iff.mpr
  intro a
  rw [h.collapse_down]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨b,hb,eq⟩ := (img _).mp (bij.into hx)
    rwa [fix _ hb _ hx eq.symm]
  · intro ha
    obtain ⟨x,hx,eq⟩ := bij.onto ((img _).mpr ⟨a,ha,rfl⟩)
    exact ⟨x,hx,fix _ ha _ hx eq⟩

end Ultra


namespace Witness

variable (W : Witness k l n U)
include W

theorem well : IsWellFoundedRel (fun _ => True) (Below U) :=
  W.ultra.wf W.complete W.first.2.1

/-- The ambient class function of the H2 embedding. -/
abbrev J : V → V := W.ultra.image W.well

theorem fixed (a : V) (ha : a ∈ k) : W.J a = a := by
  let h := W.ultra
  let P (b : V) := b ∈ k → h.image W.well b = b
  have defP : ℒₛₑₜ-predicate P := by unfold P; definability
  refine set_induction P defP ?_ a ha
  intro b ih hb
  apply mem_ext_iff.mpr
  intro x
  change x ∈ h.collapse W.well (h.j b) ↔ _
  rw [h.collapse_down]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨d,hd,rfl⟩ := (W.critical.1 _ hb y).mp hy
    change h.image W.well d ∈ b
    rw [ih d hd (W.first.1.toIsTransitive.mem_trans hd hb)]
    exact hd
  · intro hx
    exact ⟨h.j x,(h.elementary.mem_iff _ _).mp hx,
      ih x hx (W.first.1.toIsTransitive.mem_trans hx hb)⟩

theorem image_first : W.J k = l :=
  W.ultra.represents_eq W.well W.middle.1 W.first_image

theorem image_middle : W.J l = n :=
  W.ultra.represents_eq W.well W.last.1 W.middle_image

theorem critical_sequence :
    (∀ a ∈ k, W.J a = a) ∧ W.J k = l ∧ W.J l = n ∧ n ∈ W.J n := by
  refine ⟨W.fixed,W.image_first,W.image_middle,?_⟩
  have h : W.J l ∈ W.J n := (W.ultra.image_mem W.well _ _).mpr W.step₂
  rwa [W.image_middle] at h

theorem seed (x : V) :
    x ∈ W.ultra.collapse W.well W.ultra.seed ↔ ∃ a ∈ n, W.J a = x := by
  rw [W.ultra.collapse_down]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := (W.seed_iff y).mp hy
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(W.seed_iff _).mpr ⟨a,ha,rfl⟩,rfl⟩

end Witness
end Cardinals.Triples.Huge
end
