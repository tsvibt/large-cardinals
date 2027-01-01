module

public import Cardinals.Triples.InnerOmega

/-!
# Agreement of the two arithmetic structures on nonstandard inputs
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Interior

open FFL.FirstOrder.SetTheory Cardinals.Omega
variable {P : V → Prop} (K : Interior P s a d b)
variable [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭] [K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]
local notation "Outer" => K.system.world.Sets

/-- The equation comparing f to g need not itself be definable in
either structure. Use the graph of f as a parameter of outer induction. -/
theorem compare_recursions (f : K.Sets → K.Sets) (g : Outer → Outer)
    (df : ℒₛₑₜ-function₁ f) (dg : ℒₛₑₜ-function₁ g)
    (gf : ∀ x ∈ (ω : Outer), g x ∈ (ω : Outer))
    (zero : (f 0).val = g 0)
    (step : ∀ x ∈ (ω : K.Sets), (f x).val = g x.val →
      (f (SetTheory.succ x)).val = g (SetTheory.succ x.val))
    (x : K.Sets) (hx : x ∈ (ω : K.Sets)) : (f x).val = g x.val := by
  let R : K.Sets := SetTheory.sep ((ω : K.Sets) ×ˢ ω) (fun p => f (kpair.π₁ p) = kpair.π₂ p)
  let Q := fun u : Outer => kpair u (g u) ∈ R.val
  have eq (u : K.Sets) (hu : u ∈ (ω : K.Sets)) : Q u.val ↔ (f u).val = g u.val := by
    have ht := gf u.val ((K.numeric u).mpr hu)
    rw [← K.val_omega] at ht
    let v : K.Sets := ⟨g u.val,K.transitive (ω : K.Sets).property ht⟩
    change kpair u.val v.val ∈ R.val ↔ (f u).val = v.val
    rw [← K.val_pair]
    change kpair u v ∈ R ↔ _
    have hv : v ∈ (ω : K.Sets) := ht
    simp only [R,mem_sep_iff,kpair_mem_iff,hu,hv,true_and,kpair.π₁_kpair,kpair.π₂_kpair]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  apply (eq x hx).mp
  refine naturalNumber_induction Q ?_ ?_ ?_ _ ((K.numeric x).mpr hx)
  · unfold Q
    definability
  · rw [← K.val_zero]
    exact (eq 0 (by simp)).mpr (by rw [K.val_zero,zero])
  intro u hu ih
  rw [← K.val_omega] at hu
  let t : K.Sets := ⟨u,K.transitive (ω : K.Sets).property hu⟩
  have ht : t ∈ (ω : K.Sets) := hu
  change Q (SetTheory.succ t.val)
  rw [← K.val_succ]
  apply (eq _ (ω_succ_closed ht)).mpr
  rw [K.val_succ]
  exact step t ht ((eq t ht).mp ih)

theorem val_plus {x y : K.Sets} (hx : x ∈ (ω : K.Sets)) (hy : y ∈ (ω : K.Sets)) :
    (plus x y).val = plus x.val y.val := by
  have h := (K.numeric y).mpr hy
  refine K.compare_recursions (fun t => plus t y) (fun t => plus t y.val)
    (by definability) (by definability) (fun _ ht => plus_mem ht h) (by simp) ?_ x hx
  intro t ht ih
  rw [plus_succ ht,K.val_succ,plus_succ ((K.numeric t).mpr ht),ih]

theorem val_times {x y : K.Sets} (hx : x ∈ (ω : K.Sets)) (hy : y ∈ (ω : K.Sets)) :
    (times x y).val = times x.val y.val := by
  have h := (K.numeric y).mpr hy
  refine K.compare_recursions (fun t => times t y) (fun t => times t y.val)
    (by definability) (by definability) (fun _ ht => times_mem ht h) (by simp [K.val_zero]) ?_ x hx
  intro t ht ih
  rw [times_succ ht,K.val_plus (times_mem ht hy) hy,times_succ ((K.numeric t).mpr ht),ih]

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
