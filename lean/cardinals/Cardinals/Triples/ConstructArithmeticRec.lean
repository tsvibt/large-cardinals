module

public import Cardinals.Triples.SequenceReflectionGraph

/-! Agreement on natural number recursion via an internal graph. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

namespace InnerClub
open Cardinals.Omega

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭] (c : InnerClub C)

include c

theorem numeric (x : World C) : x.val ∈ (ω : V) ↔ x ∈ (ω : World C) := by
  rw [← c.val_omega]
  rfl

theorem val_zero : (0 : World C).val = (0 : V) := c.val_empty

/-- Compare two natural number recursions in the ambient structure. The
inner graph serves as a set parameter for induction, so C may be external. -/
theorem compare_recursions (f : World C → World C) (g : V → V)
    (df : ℒₛₑₜ-function₁ f) (dg : ℒₛₑₜ-function₁ g)
    (bounded : ∀ x ∈ (ω : V), g x ∈ (ω : V))
    (zero : (f 0).val = g 0)
    (step : ∀ x ∈ (ω : World C), (f x).val = g x.val →
      (f (succ x)).val = g (succ x.val))
    {x : World C} (hx : x ∈ (ω : World C)) : (f x).val = g x.val := by
  let graph := SetTheory.sep ((ω : World C) ×ˢ ω) (fun p => f (kpair.π₁ p) = kpair.π₂ p)
  let P (u : V) := ⟨u,g u⟩ₖ ∈ graph.val
  have spec (u : World C) (hu : u ∈ (ω : World C)) : P u.val ↔ (f u).val = g u.val := by
    have hgu := bounded u.val ((c.numeric u).mpr hu)
    rw [← c.val_omega] at hgu
    obtain ⟨v,hv,eq⟩ := c.mem_val.mp hgu
    unfold P
    rw [← eq,← c.val_pair]
    change ⟨u,v⟩ₖ ∈ graph ↔ _
    simp only [graph,mem_sep_iff,kpair_mem_iff,hu,hv,true_and,kpair.π₁_kpair,kpair.π₂_kpair]
    exact Subtype.ext_iff
  apply (spec x hx).mp
  refine naturalNumber_induction P ?_ ?_ ?_ _ ((c.numeric x).mpr hx)
  · unfold P
    definability
  · rw [← c.val_zero]
    exact (spec _ (by simp)).mpr (by rw [c.val_zero,zero])
  intro u hu ih
  rw [← c.val_omega] at hu
  obtain ⟨t,ht,rfl⟩ := c.mem_val.mp hu
  rw [← c.val_succ]
  apply (spec _ (ω_succ_closed ht)).mpr
  rw [c.val_succ]
  exact step t ht ((spec t ht).mp ih)

theorem val_plus {x y : World C} (hx : x ∈ (ω : World C)) (hy : y ∈ (ω : World C)) :
    (plus x y).val = plus x.val y.val := by
  have h := (c.numeric y).mpr hy
  refine c.compare_recursions (fun t => plus t y) (fun t => plus t y.val)
    (by definability) (by definability) (fun _ ht => plus_mem ht h) (by simp) ?_ hx
  intro t ht ih
  rw [plus_succ ht,c.val_succ,plus_succ ((c.numeric t).mpr ht),ih]

theorem val_times {x y : World C} (hx : x ∈ (ω : World C)) (hy : y ∈ (ω : World C)) :
    (times x y).val = times x.val y.val := by
  have h := (c.numeric y).mpr hy
  refine c.compare_recursions (fun t => times t y) (fun t => times t y.val)
    (by definability) (by definability) (fun _ ht => times_mem ht h) (by simp [c.val_zero]) ?_ hx
  intro t ht ih
  rw [times_succ ht,c.val_plus (times_mem ht hy) hy,times_succ ((c.numeric t).mpr ht),ih]

end InnerClub

end Cardinals.Triples.Construct
end
