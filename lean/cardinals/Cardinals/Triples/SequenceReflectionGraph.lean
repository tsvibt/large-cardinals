module

public import Cardinals.Triples.SequenceReflectionWorld

/-! Read a function graph in a transitive class in the ambient membership model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000



namespace InnerClub

variable {V : Type} [SetStructure V] {C : V → Prop} (c : InnerClub C)

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭]
  {x y z f A B : World C}

include c

theorem val_empty : (∅ : World C).val = (∅ : V) := by
  apply mem_ext_iff.mpr
  intro t
  refine iff_of_false (fun h => ?_) not_mem_empty
  obtain ⟨x,hx,_⟩ := c.mem_val.mp h
  exact not_mem_empty hx

theorem val_succ (x : World C) : (succ x).val = succ x.val := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_succ_iff]
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := c.mem_val.mp h
    exact (mem_succ_iff.mp hy).imp (congrArg Subtype.val) (fun u => u)
  rintro (rfl | hx)
  · exact mem_succ_self x
  obtain ⟨y,hy,rfl⟩ := c.mem_val.mp hx
  exact (show y ∈ succ x from mem_succ_iff.mpr (.inr hy))

theorem inductive_iff (x : World C) : IsInductive x.val ↔ IsInductive x := by
  unfold IsInductive
  rw [← c.val_empty]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro g u hu
    change (succ u).val ∈ x.val
    rw [c.val_succ]
    exact g _ hu
  intro g y hy
  obtain ⟨u,hu,rfl⟩ := c.mem_val.mp hy
  rw [← c.val_succ]
  exact g u hu

theorem val_omega : (ω : World C).val = (ω : V) := by
  let w : World C := ⟨ω,c.ord _ inferInstance⟩
  apply subset_antisymm _ ((c.inductive_iff _).mpr ω_isInductive).ω_subset
  exact c.subset_val ((c.inductive_iff w).mp ω_isInductive).ω_subset

theorem val_doubleton (x y : World C) :
    (doubleton x y).val = doubleton x.val y.val := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_doubleton_iff]
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := c.mem_val.mp h
    exact (mem_doubleton_iff.mp hu).imp (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (show x ∈ doubleton x y by simp)
  exact (show y ∈ doubleton x y by simp)

theorem val_pair (x y : World C) : (kpair x y).val = kpair x.val y.val := by
  unfold kpair
  simp only [pair_eq_doubleton]
  simp only [SetTheory.singleton_def,c.val_doubleton]

theorem val_function (h : f ∈ B ^ A) : f.val ∈ B.val ^ A.val := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := c.mem_val.mp hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp h).1 u hu)
    rw [c.val_pair,kpair_mem_iff]
    exact ⟨hx,hy⟩
  intro v hv
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hv
  obtain ⟨w,_,p⟩ := exists_of_mem_function h _ hz
  refine ⟨w.val,?_,?_⟩
  · change ⟨z.val,w.val⟩ₖ ∈ f.val
    rw [← c.val_pair]
    exact p
  intro y hy
  obtain ⟨u,hu,eq⟩ := c.mem_val.mp hy
  obtain ⟨v,_,t,_,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp h).1 u hu)
  rw [c.val_pair,kpair_iff] at eq
  obtain ⟨e,rfl⟩ := eq
  obtain rfl := Subtype.ext e
  exact congrArg Subtype.val (IsFunction.unique (hf := IsFunction.of_mem h) hu p)

theorem val_apply (h : f ∈ B ^ A) (hx : x ∈ A) :
    f.val ‘ x.val = (f ‘ x).val := by
  have t : ⟨x.val,(f ‘ x).val⟩ₖ ∈ f.val := by
    rw [← c.val_pair]
    exact (Positive.at_argument h hx).1
  exact Positive.value_at t (fun _ e => IsFunction.unique (hf := IsFunction.of_mem (c.val_function h)) e t)

theorem val_injective (h : f ∈ B ^ A) (inj : Injective f) : Injective f.val := by
  intro x y z p q
  have graph := c.val_function h
  obtain ⟨u,_,rfl⟩ := c.mem_val.mp (show x ∈ A.val from (mem_of_mem_functions graph p).1)
  obtain ⟨v,_,rfl⟩ := c.mem_val.mp (show y ∈ A.val from (mem_of_mem_functions graph q).1)
  obtain ⟨t,_,rfl⟩ := c.mem_val.mp (show z ∈ B.val from (mem_of_mem_functions graph q).2)
  rw [← c.val_pair] at p q
  exact congrArg Subtype.val (inj u v t p q)

/-- Every subset in the transitive class remains a subset outside it.
The ambient power set may have additional members. -/
theorem val_power (b : World C) : (℘ b).val ⊆ ℘ b.val := by
  intro s hs
  obtain ⟨t,ht,rfl⟩ := c.mem_val.mp hs
  exact mem_power_iff.mpr (c.subset_val (mem_power_iff.mp ht))

end InnerClub
end Cardinals.Triples.Construct
end
