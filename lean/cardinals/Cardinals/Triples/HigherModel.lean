module

public import Cardinals.Triples.HigherLower

/-! One rank level simultaneously realizes all the standard higher-order instances. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

namespace Higher
open CodedPair TwinRegions

/-- In the larger ZF model a single w works for every external formula,
list of tests and finite type level. -/
def Simultaneous {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] (w : W) : Prop :=
  (∀ R m, Collection w (localTest R m)) ∧
  ∀ (qs : List Query) (P : SetTheorySemisentence 1), (W ⊧/![w] P) →
    (∀ p ∈ w, ∃ b ∈ w, p ∈ b ∧ (W ⊧/![b,w] (within P)) ∧ Match qs b w) ∧
    ∀ q : Query, ∀ p ∈ w, Closed q.form w p → Cof q.form w p (height w) →
      ∃ b ∈ w, p ∈ b ∧ (W ⊧/![b,w] (within P)) ∧ Match qs b w ∧
        (W ⊧/![w,p,height b,height b] q.form)

theorem simultaneous {U W V : Type} [SetStructure U] [SetStructure W] [SetStructure V]
    [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {j : U → W} {i : W → V} {w : W} {D : V} (a : AmbientPair j i w D) :
    Simultaneous w :=
  ⟨collect_inside a,fun qs P h => ⟨(returns_iff _ _ _).mp (return_step a qs P h),
    fun q => (meets_iff _ _ _ _).mp (meet_step a qs P h q)⟩⟩

/-- In the club part of Simultaneous the tested ordinal is exactly
the height of the selected rank segment. -/
theorem height_of_code {U W : Type} [SetStructure U] [SetStructure W]
    [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] {j : U → W} {w κ : W}
    (p : CodedPair j w) (c : Height.Cut j κ) : height w = κ := by
  apply SetTheory.mem_ext_iff.mpr
  intro x
  rw [mem_height,p.code,c.ordinals,and_comm]
end Higher

theorem higher_model_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (U W : Type) (_ : SetStructure U) (_ : SetStructure W) (_ : Nonempty U) (_ : Nonempty W)
      (_ : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (_ : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (j : U → W) (κ : W),
      Height.Cut j κ ∧ CodedPair j (Height.level κ) ∧ Huge.UncountableCardinal κ ∧
      TwinRegions.height (Height.level κ) = κ ∧ Higher.Simultaneous (Height.level κ) := by
  obtain ⟨U,W,_,_,_,_,_,_,_,zu,zw,_,j,i,w,D,p⟩ := ambient_pair_of_triples f
  have a := p.pair
  obtain ⟨κ,c⟩ := Height.exists_cut a.elementary a.transitive a.subsets w a.code
  refine ⟨U,W,inferInstance,inferInstance,inferInstance,inferInstance,zu,zw,j,κ,c,?_⟩
  rw [c.level_eq a.code]
  exact ⟨a,c.uncountable,Higher.height_of_code a c,Higher.simultaneous p⟩

end Cardinals.Triples
end
