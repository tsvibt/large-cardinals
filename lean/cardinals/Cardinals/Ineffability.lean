module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The positive-set version of iterated ineffability. Use the order on the
initial segment below a regular uncountable cardinal for the usual reading. -/
@[expose] public section

open Set Filter

namespace Cardinals
universe u v

variable {α : Type u} [LinearOrder α]

/-- Only the bits below the index can be queried. -/
def Coherent (f : α → Set α) (S : Set α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ i < a, (i ∈ f a ↔ i ∈ f b)

def Thin (P : Set α → Prop) (S : Set α) : Prop :=
  ∀ f : α → Set α, ∃ H ⊆ S, Coherent f H ∧ P H

/-- Asking for all smaller remaining budgets gives a uniform recursion.
The successor and limit laws below recover the usual iteration. -/
def Positive (o : Ordinal.{v}) (S : Set α) : Prop :=
  IsStationary S ∧ ∀ b < o, Thin (Positive b) S
termination_by o

namespace Positive
variable {S T : Set α} {b o : Ordinal.{v}}

theorem stationary (h : Positive o S) : IsStationary S := by
  rw [Positive] at h
  exact h.1

theorem lower (h : Positive o S) (hb : b ≤ o) : Positive b S := by
  rw [Positive] at h ⊢
  exact ⟨h.1, fun i hi => h.2 i (hi.trans_le hb)⟩

theorem mono (h : Positive o S) (sub : S ⊆ T) : Positive o T := by
  rw [Positive] at h ⊢
  refine ⟨h.1.mono sub, fun i hi f => ?_⟩
  obtain ⟨H, hs, hc, hp⟩ := h.2 i hi f
  exact ⟨H, hs.trans sub, hc, hp⟩

@[simp] theorem zero : Positive (0 : Ordinal.{v}) S ↔ IsStationary S := by
  rw [Positive]
  simp

theorem successor : Positive (o + 1) S ↔ Thin (Positive o) S := by
  rw [Positive]
  refine ⟨fun h => h.2 o (lt_add_one o), fun h => ?_⟩
  obtain ⟨H, sub, _, hH⟩ := h (fun _ => ∅)
  refine ⟨hH.stationary.mono sub, fun b hb f => ?_⟩
  obtain ⟨K, hs, hc, hp⟩ := h f
  exact ⟨K, hs, hc, hp.lower (Order.lt_succ_iff.mp hb)⟩

theorem limit (ho : Order.IsSuccLimit o) :
    Positive o S ↔ ∀ b < o, Positive b S := by
  refine ⟨fun h _ hb => h.lower hb.le, fun h => ?_⟩
  rw [Positive]
  refine ⟨(h 0 ho.bot_lt).stationary, fun b hb => ?_⟩
  exact successor.mp (h (b+1) (ho.succ_lt hb))

end Positive

/-- A tail-containing ultrafilter closed under diagonal intersections.
We do not assume that it already contains all clubs. -/
structure NormalMeasure (α : Type u) [LinearOrder α] where
  U : Ultrafilter α
  tail : ∀ a, Ioi a ∈ U
  diagonal : ∀ A : α → Set α, (∀ i, A i ∈ U) → {b | ∀ i < b, b ∈ A i} ∈ U

namespace NormalMeasure
variable (μ : NormalMeasure α) {S : Set α}

theorem club {C : Set α} (hC : IsClub C) : C ∈ μ.U := by
  have above (x : α) : ∃ y ∈ C, x < y := by
    obtain ⟨z, hz⟩ := Ultrafilter.nonempty_of_mem (μ.tail x)
    obtain ⟨y, hy, hzy⟩ := hC.isCofinal z
    exact ⟨y, hy, lt_of_lt_of_le hz hzy⟩
  choose f hf hlt using above
  obtain ⟨a, _⟩ := Ultrafilter.nonempty_of_mem (f := μ.U) (univ_mem : (univ : Set α) ∈ μ.U)
  have d := μ.diagonal (fun i => Ioi (f i)) (fun i => μ.tail (f i))
  refine Filter.mem_of_superset (Filter.inter_mem (μ.tail a) d) ?_
  intro b hb
  obtain ⟨hab, h⟩ := hb
  refine hC.isLUB_mem (t := C ∩ Iio b) inter_subset_left
    ⟨f a, hf a, h a hab⟩ ⟨fun _ hx => hx.2.le, ?_⟩
  intro x hx
  by_contra! hxb
  exact (not_lt_of_ge (hx ⟨hf x, h x hxb⟩)) (hlt x)

theorem stationary (h : S ∈ μ.U) : IsStationary S :=
  fun _ hC => Ultrafilter.nonempty_of_mem (Filter.inter_mem h (μ.club hC))

/-- Decide each column by the ultrafilter, then take one diagonal intersection. -/
theorem coherent_subset (h : S ∈ μ.U) (f : α → Set α) :
    ∃ H ⊆ S, Coherent f H ∧ H ∈ μ.U := by
  classical
  let B (i : α) := {a | i ∈ f a}
  let A (i : α) := {a | i ∈ f a ↔ B i ∈ μ.U}
  have large (i : α) : A i ∈ μ.U := by
    by_cases hi : B i ∈ μ.U
    · simpa [A, hi] using (show {a | i ∈ f a} ∈ μ.U from hi)
    · simpa [A, hi, Set.compl_ofPred] using
        (show {a | i ∈ f a}ᶜ ∈ μ.U from Ultrafilter.compl_mem_iff_notMem.mpr hi)
  refine ⟨S ∩ {a | ∀ i < a, a ∈ A i}, inter_subset_left, ?_,
    Filter.inter_mem h (μ.diagonal A large)⟩
  intro a ha b hb hab i hi
  exact Iff.trans (ha.2 i hi) (Iff.symm (hb.2 i (hi.trans hab)))

theorem positive (h : S ∈ μ.U) (o : Ordinal.{v}) : Positive o S := by
  induction o using WellFoundedLT.induction generalizing S with
  | ind o ih =>
    rw [Positive]
    refine ⟨μ.stationary h, fun b hb f => ?_⟩
    obtain ⟨H, hs, hc, hm⟩ := μ.coherent_subset h f
    exact ⟨H, hs, hc, ih b hb hm⟩

end NormalMeasure
end Cardinals
