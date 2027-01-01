module

public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.ZF.ZF

/-! Elementarity in the pure membership language, including arbitrary finite tuples.
No assumption that the membership structure is well-founded or satisfies ZFC. -/
@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals

variable {V W X : Type*} [SetStructure V] [SetStructure W] [SetStructure X]

def Elementary (j : V → W) : Prop :=
  ∀ ⦃n⦄ (φ : SetTheorySemisentence n) (e : Fin n → V), (V ⊧/e φ) ↔ (W ⊧/(j ∘ e) φ)

namespace Elementary

variable {j : V → W}

theorem identity : Elementary (id : V → V) := fun _ _ _ => Iff.rfl

theorem comp {k : W → X} (hk : Elementary k) (hj : Elementary j) :
    Elementary (k ∘ j) := fun _ φ e => (hj φ e).trans (hk φ _)

theorem iterate {f : V → V} (hf : Elementary f) (n : ℕ) : Elementary (f^[n]) := by
  induction n with
  | zero => exact identity
  | succ n ih => exact ih.comp hf

theorem mem_iff (hj : Elementary j) (x y : V) : x ∈ y ↔ j x ∈ j y := by
  simpa [Function.comp_def] using hj “a b. a ∈ b” ![x,y]

theorem injective (hj : Elementary j) : Function.Injective j := by
  intro x y
  have h : x = y ↔ j x = j y := by
    simpa [Function.comp_def] using hj “a b. a = b” ![x,y]
  exact h.mpr

theorem subset_iff (hj : Elementary j) (x y : V) : x ⊆ y ↔ j x ⊆ j y := by
  simpa [Function.comp_def, subset_def] using hj “a b. a ⊆ b” ![x,y]

theorem ordinal_iff (hj : Elementary j) (x : V) : IsOrdinal x ↔ IsOrdinal (j x) := by
  simpa [Function.comp_def, isOrdinal_iff, isTransitive_def, subset_def, IsOrdinal.dfn,
    IsTransitive.dfn] using hj IsOrdinal.dfn ![x]

theorem equiv (hj : Elementary j) [Nonempty V] [Nonempty W] : V ≡ₑ[ℒₛₑₜ] W := by
  constructor
  intro σ
  simpa [Matrix.empty_eq] using hj σ ![]

section Z
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

theorem empty (hj : Elementary j) : j ∅ = ∅ := by
  have h := hj “x. ∀ z, z ∉ x” ![∅]
  apply mem_ext_iff.mpr
  simpa [Function.comp_def] using h

theorem succ_map (hj : Elementary j) (x : V) : j (succ x) = succ (j x) := by
  apply mem_ext_iff.mpr
  simpa [Function.comp_def] using hj “a b. ∀ z, z ∈ a ↔ z = b ∨ z ∈ b” ![succ x, x]

theorem numeral (hj : Elementary j) (n : ℕ) : j (ofNat n) = ofNat n := by
  induction n with
  | zero => exact hj.empty
  | succ n ih => rw [ofNat, ofNat, hj.succ_map, ih]

theorem omega_map (hj : Elementary j) : j ω = ω := by
  simpa [Function.comp_def] using hj isω ![ω]

theorem inter (hj : Elementary j) (x y : V) : j (x ∩ y) = j x ∩ j y := by
  apply mem_ext_iff.mpr
  simpa [Function.comp_def] using hj “a b c. ∀ z, z ∈ a ↔ z ∈ b ∧ z ∈ c” ![x ∩ y,x,y]

theorem diff (hj : Elementary j) (x y : V) : j (x \ y) = j x \ j y := by
  apply mem_ext_iff.mpr
  simpa [Function.comp_def] using hj “a b c. ∀ z, z ∈ a ↔ z ∈ b ∧ z ∉ c” ![x \ y,x,y]

theorem singleton_map (hj : Elementary j) (x : V) : j {x} = {j x} := by
  apply mem_ext_iff.mpr
  simpa [Function.comp_def] using hj “a b. ∀ z, z ∈ a ↔ z = b” ![{x},x]

end Z
end Elementary

/-- A critical point for a self-map. We use membership for the upward move,
so the definition also works on rank segments below models of Z. -/
structure Critical (j : V → V) (κ : V) : Prop where
  elementary : Elementary j
  ordinal : IsOrdinal κ
  fixed : ∀ x ∈ κ, j x = x
  moves : κ ∈ j κ

namespace Critical
variable {j : V → V} {κ : V}

theorem orbit_step (c : Critical j κ) (n : ℕ) : j^[n] κ ∈ j^[n+1] κ :=
  ((c.elementary.iterate n).mem_iff _ _).mp c.moves

theorem orbit_ordinal (c : Critical j κ) (n : ℕ) : IsOrdinal (j^[n] κ) :=
  ((c.elementary.iterate n).ordinal_iff _).mp c.ordinal

theorem orbit_lt (c : Critical j κ) {m n : ℕ} (h : m < n) : j^[m] κ ∈ j^[n] κ := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h'
    · exact c.orbit_step _
    · exact (c.orbit_ordinal (n+1)).toIsTransitive.mem_trans (ih h') (c.orbit_step n)

theorem power (c : Critical j κ) (n : ℕ) : Critical (j^[n+1]) κ where
  elementary := c.elementary.iterate _
  ordinal := c.ordinal
  fixed x hx := Function.iterate_fixed (c.fixed x hx) _
  moves := c.orbit_lt (m := 0) (Nat.succ_pos n)

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem of_least (hj : Elementary j) (ho : IsOrdinal κ)
    (hf : ∀ x ∈ κ, j x = x) (hne : j κ ≠ κ) : Critical j κ := by
  refine ⟨hj, ho, hf, ?_⟩
  have : IsOrdinal (j κ) := (hj.ordinal_iff κ).mp ho
  have sub : κ ⊆ j κ := fun x hx => (hf x hx) ▸ (hj.mem_iff x κ).mp hx
  exact (IsOrdinal.subset_iff.mp sub).resolve_left (Ne.symm hne)

theorem ne (c : Critical j κ) : j κ ≠ κ :=
  fun e => mem_irrefl κ (by simpa only [e] using c.moves)

theorem unique {κ₂ : V} (c : Critical j κ) (d : Critical j κ₂) : κ = κ₂ := by
  have := c.ordinal
  have := d.ordinal
  rcases IsOrdinal.mem_trichotomy κ κ₂ with h | h | h
  · exact (c.ne (d.fixed _ h)).elim
  · exact h
  · exact (d.ne (c.fixed _ h)).elim

end Critical
end Cardinals
