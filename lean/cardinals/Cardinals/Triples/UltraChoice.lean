module

public import Cardinals.Triples.Huge
public import Foundation.FirstOrder.SetTheory.Recursion
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-! Internal collection and choice for the existential step of Łoś's theorem.
The hierarchy below starts with {∅}. Its only purpose is to bound witnesses
by sets of the given model, even when the model is ill-founded externally. -/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.Replacement FFL.FirstOrder.SetTheory.TransitiveClosure

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

/-- Separation inside a transitive closure gives induction on membership
for internally definable predicates. -/
theorem set_induction (P : V → Prop) (defP : ℒₛₑₜ-predicate P)
    (step : ∀ x, (∀ y ∈ x, P y) → P x) (x : V) : P x := by
  let t := transClosure ({x} : V)
  obtain ⟨B,hB⟩ := separation_exists t (fun i => ¬ P i) (by definability)
  by_contra hx
  have : IsNonempty B := ⟨x, (hB x).mpr ⟨self_subset_transClosure x (by simp),hx⟩⟩
  obtain ⟨a,ha,least⟩ := foundation B
  obtain ⟨at',bad⟩ := (hB a).mp ha
  refine bad (step a ?_)
  intro y hy
  by_contra h
  exact least y ((hB y).mpr ⟨isTransitive_transClosure.transitive a at' y hy,h⟩) hy

/-- Collect the least ordinal witnesses. -/
theorem collect_ord (I : V) (P : V → V → Prop) (defP : ℒₛₑₜ-relation P)
    (h : ∀ i ∈ I, ∃ a, IsOrdinal a ∧ P i a) :
    ∃ B : V, (∀ a ∈ B, IsOrdinal a) ∧ ∀ i ∈ I, ∃ a ∈ B, P i a := by
  let R (i a : V) := IsOrdinal a ∧ P i a ∧ ∀ b, IsOrdinal b → P i b → a ⊆ b
  have uniq (i : V) (hi : i ∈ I) : ∃! a, R i a := by
    obtain ⟨a,ha,pa⟩ := h i hi
    obtain ⟨b,pb,least⟩ := exists_minimal (P i) (by definability) ⟨⟨a,ha⟩,pa⟩
    refine ⟨b, ⟨b.ordinal,pb,fun c hc pc => least ⟨c,hc⟩ pc⟩, ?_⟩
    intro c hc
    exact subset_antisymm (hc.2.2 _ b.ordinal pb) (least ⟨c,hc.1⟩ hc.2.1)
  obtain ⟨B,hB⟩ := replacement_rel_exists_of_mem_existsUnique I R uniq (by unfold R; definability)
  refine ⟨B, ?_, ?_⟩
  · intro b hb
    obtain ⟨_,_,r⟩ := (hB b).mp hb
    exact r.1
  · intro i hi
    obtain ⟨a,ra,_⟩ := uniq i hi
    exact ⟨a,(hB _).mpr ⟨i,hi,ra⟩,ra.2.1⟩

def stage : V → V := transfiniteRec (fun f => ℘ (⋃ˢ range f)) (by definability)

instance stage_definable : ℒₛₑₜ-function₁[V] stage :=
  transfiniteRec_definable _

theorem mem_stage {a : V} (ha : IsOrdinal a) (x : V) :
    x ∈ stage a ↔ ∀ y ∈ x, ∃ b ∈ a, y ∈ stage b := by
  rw [show stage a = _ from transfiniteRec_spec (fun f => ℘ (⋃ˢ range f))
    (by definability) ⟨a,ha⟩, mem_power_iff]
  simp [subset_def, mem_sUnion_iff, mem_range_iff, stage]

theorem stage_covers (x : V) : ∃ a : V, IsOrdinal a ∧ x ∈ stage a := by
  refine set_induction (fun y => ∃ a : V, IsOrdinal a ∧ y ∈ stage a) (by definability) ?_ x
  intro y ih
  obtain ⟨B,ord,hB⟩ := collect_ord y (fun z a => z ∈ stage a) (by definability) ih
  obtain ⟨S,hS⟩ := replacement_exists B succ (by definability)
  have top : IsOrdinal (⋃ˢ S) := by
    apply IsOrdinal.sUnion
    intro a ha
    obtain ⟨b,hb,rfl⟩ := (hS a).mp ha
    exact (ord _ hb).succ
  refine ⟨_,top,(mem_stage top y).mpr ?_⟩
  intro z hz
  obtain ⟨a,ha,hza⟩ := hB z hz
  exact ⟨a,mem_sUnion_iff.mpr ⟨succ a,(hS _).mpr ⟨a,ha,rfl⟩,by simp⟩,hza⟩

/-- The collection scheme, derived from the replacement scheme. -/
theorem collect (I : V) (R : V → V → Prop) (defR : ℒₛₑₜ-relation R)
    (h : ∀ i ∈ I, ∃ y, R i y) :
    ∃ Y : V, ∀ i ∈ I, ∃ y ∈ Y, R i y := by
  obtain ⟨B,_,hB⟩ := collect_ord I (fun i a => ∃ y ∈ stage a, R i y) (by definability)
    (fun i hi => by
      obtain ⟨y,hy⟩ := h i hi
      obtain ⟨a,ha,hya⟩ := stage_covers y
      exact ⟨a,ha,y,hya,hy⟩)
  obtain ⟨S,hS⟩ := replacement_exists B stage stage_definable
  refine ⟨⋃ˢ S,?_⟩
  intro i hi
  obtain ⟨a,ha,y,hya,hy⟩ := hB i hi
  exact ⟨y,mem_sUnion_iff.mpr ⟨_,(hS _).mpr ⟨a,ha,rfl⟩,hya⟩,hy⟩

theorem choose_disjoint (X : V) (non : ∀ x ∈ X, IsNonempty x)
    (dis : ∀ x ∈ X, ∀ y ∈ X, (∃ z,z ∈ x ∧ z ∈ y) → x = y) :
    ∃ C : V, ∀ x ∈ X, ∃! z, z ∈ C ∧ z ∈ x := by
  have ac : V↓[ℒₛₑₜ] ⊧ Axiom.choice := Theory.models V 𝗭𝗙𝗖 (by right; rfl)
  simp [Axiom.choice] at ac
  exact ac X non (fun x hx y hy z hz hz₂ => dis x hx y hy ⟨z,hz,hz₂⟩)


/-- An internal choice graph selecting from a definable relation with bounded
witnesses. The tag on each witness makes the family pairwise disjoint. -/
theorem bounded_choice (I Y : V) (R : V → V → Prop) (defR : ℒₛₑₜ-relation R)
    (h : ∀ i ∈ I, ∃ y ∈ Y, R i y) :
    ∃ f ∈ Y ^ I, ∀ i ∈ I, R i (f ‘ i) := by
  let fiber (i X : V) := ∀ p, p ∈ X ↔ ∃ y ∈ Y, R i y ∧ p = ⟨i,y⟩ₖ
  have ex (i : V) (hi : i ∈ I) : ∃! X, fiber i X := by
    obtain ⟨X,hX⟩ := separation_exists (I ×ˢ Y)
      (fun p => ∃ y ∈ Y, R i y ∧ p = ⟨i,y⟩ₖ) (by definability)
    have hx : fiber i X := by
      intro p
      rw [hX]
      apply and_iff_right_of_imp
      rintro ⟨y,hy,_,rfl⟩
      simp [hi,hy]
    exact ⟨X,hx,fun Z hZ => mem_ext_iff.mpr fun p => (hZ p).trans (hx p).symm⟩
  obtain ⟨F,hF⟩ := replacement_rel_exists_of_mem_existsUnique I fiber ex
    (by unfold fiber; definability)
  have ne (X : V) (hx : X ∈ F) : IsNonempty X := by
    obtain ⟨i,hi,hix⟩ := (hF X).mp hx
    obtain ⟨y,hy,r⟩ := h i hi
    exact ⟨_,(hix _).mpr ⟨y,hy,r,rfl⟩⟩
  have dis (X : V) (hx : X ∈ F) (Z : V) (hz : Z ∈ F)
      (p : ∃ z, z ∈ X ∧ z ∈ Z) : X = Z := by
    obtain ⟨i,hi,hix⟩ := (hF X).mp hx
    obtain ⟨j,_,hjz⟩ := (hF Z).mp hz
    obtain ⟨p,px,pz⟩ := p
    obtain ⟨_,_,_,rfl⟩ := (hix p).mp px
    obtain ⟨_,_,_,eq⟩ := (hjz _).mp pz
    obtain rfl := (kpair_iff.mp eq).1
    exact (ex i hi).unique hix hjz
  obtain ⟨C,hC⟩ := choose_disjoint F ne dis
  let f := C ∩ ⋃ˢ F
  have entry (i y : V) : ⟨i,y⟩ₖ ∈ f ↔ ⟨i,y⟩ₖ ∈ C ∧ i ∈ I ∧ y ∈ Y ∧ R i y := by
    rw [mem_inter_iff, mem_sUnion_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨X,hX,hp⟩
      obtain ⟨j,hj,hjX⟩ := (hF _).mp hX
      obtain ⟨z,hz,r,eq⟩ := (hjX _).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
      exact ⟨hj,hz,r⟩
    · rintro ⟨hi,hy,r⟩
      obtain ⟨X,hX,_⟩ := ex _ hi
      exact ⟨X,(hF _).mpr ⟨i,hi,hX⟩,(hX _).mpr ⟨y,hy,r,rfl⟩⟩
  have graph : f ∈ Y ^ I := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨X,hX,hpX⟩ := mem_sUnion_iff.mp (mem_inter_iff.mp hp).2
      obtain ⟨i,hi,hix⟩ := (hF _).mp hX
      obtain ⟨y,hy,_,rfl⟩ := (hix _).mp hpX
      simp [hi,hy]
    · intro i hi
      obtain ⟨X,hX,_⟩ := ex _ hi
      obtain ⟨p,⟨pc,px⟩,uniq⟩ := hC X ((hF _).mpr ⟨i,hi,hX⟩)
      obtain ⟨y,hy,r,rfl⟩ := (hX _).mp px
      refine ⟨y,(entry _ _).mpr ⟨pc,hi,hy,r⟩,?_⟩
      intro z hz
      obtain ⟨zc,_,zy,rz⟩ := (entry _ _).mp hz
      exact (kpair_iff.mp (uniq _ ⟨zc,(hX _).mpr ⟨z,zy,rz,rfl⟩⟩)).2
  refine ⟨f,graph,?_⟩
  intro i hi
  obtain ⟨y,_,hy⟩ := exists_of_mem_function graph i hi
  rw [value_eq graph hy]
  exact ((entry _ _).mp hy).2.2.2

/-- A definable relation can be uniformized on any set, with an arbitrary
default outside its domain. The resulting graph belongs to the model. -/
theorem internal_choice (I : V) (R : V → V → Prop) (defR : ℒₛₑₜ-relation R) :
    ∃ Y : V, ∃ f ∈ Y ^ I, ∀ i ∈ I, (∃ y, R i y) → R i (f ‘ i) := by
  let S (i y : V) := (∃ z, R i z) → R i y
  have total (i : V) (_ : i ∈ I) : ∃ y, S i y := by
    by_cases h : ∃ y, R i y
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ => hy⟩
    · exact ⟨∅,fun t => (h t).elim⟩
  have defS : ℒₛₑₜ-relation S := by unfold S; definability
  obtain ⟨Y,hY⟩ := collect I S defS total
  exact ⟨Y,bounded_choice I Y S defS hY⟩

end Cardinals.Triples.Huge
end
