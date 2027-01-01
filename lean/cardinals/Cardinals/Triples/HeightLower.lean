module

public import Cardinals.Triples.HeightLevel
public import Cardinals.Triples.InnerPair

/-!
# A set-sized elementary rank level in a model of ZF

The uncountable cardinal and all comparisons of sizes are internal to W.
In particular this gives no assertion of external well-foundedness or
regularity of the cut.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

/-- The finite table principle gives a model W of ZF with an elementary
rank level V_κ. In W no member of that level surjects onto κ, and κ
does not inject into any of its members. -/
theorem height_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (U W : Type) (_ : SetStructure U) (_ : SetStructure W) (_ : Nonempty U) (_ : Nonempty W)
      (_ : U↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (_ : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) (j : U → W) (κ : W),
      Height.Cut j κ ∧ Huge.UncountableCardinal κ ∧ Positive.Limit κ ∧
      (∀ v, v ∈ Height.level κ ↔ ∃ u, j u = v) ∧
      (∀ X ∈ Height.level κ, ¬CardLE κ X ∧ ∀ g ∈ κ ^ X, range g ≠ κ) ∧
      (∀ b ∈ κ, ¬CardLE κ (℘ b) ∧ ∀ g ∈ κ ^ (℘ b), range g ≠ κ) ∧
      ∀ b ∈ κ, ∀ g ∈ κ ^ b, g ∈ Height.level κ → ∃ d ∈ κ, ∀ i ∈ b, g ‘ i ∈ d := by
  obtain ⟨U,W,su,sw,nu,nw,zu,zw,j,hj,ht,hs,w,code,_⟩ := elementary_pair_of_triples f
  obtain ⟨κ,h⟩ := Height.exists_cut hj ht hs w code
  refine ⟨U,W,su,sw,nu,nw,zu,zw,j,κ,h,h.uncountable,h.limit,h.level_iff,
    fun _ hx => ⟨h.level_no_injection hx,h.level_no_surjection hx⟩,
    fun b hb => ⟨h.no_power_injection b hb,h.no_power_surjection b hb⟩,?_⟩
  intro b _ g hg small
  obtain ⟨u,rfl⟩ := (h.level_iff _).mp small
  exact h.bounded_old_map u hg

end Cardinals.Triples
end
