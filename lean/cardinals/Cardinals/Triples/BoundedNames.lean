module

public import Cardinals.Triples.BoundedRequest

/-!
# Comparisons and successor on numerical names

The arithmetic interpreted on ω and the arithmetic evaluating
the trial can have different domains. We compare supported tests
on names, without choosing a global map back to the trial.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

namespace Names.Presents.BottomTests
variable {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : D.Presents R V} {P : Plan M} {u : M} {d : s.BottomTests P u}
local notation "N" => translation.Model V

def Rep (d : s.BottomTests P u) (i : M) (x : N) := d.bot i ∧ s.view i = x.val

def Matches (d : s.BottomTests P u) {n : ℕ} (ρ : Fin n → M) (σ : Fin n → N) :=
  ∀ j, d.Rep (ρ j) (σ j)

variable {i j k : M} {x y : translation.Model V} {n : ℕ} {ρ : Fin n → M} {σ : Fin n → translation.Model V}

theorem Matches.cons (h : d.Matches ρ σ) (e : d.Rep i x) :
    d.Matches (i :> ρ) (x :> σ) := by
  intro l
  cases l using Fin.cases with
  | zero => exact e
  | succ l => exact h l

theorem Rep.zero (e : d.Rep i 0) :
    P.Supports u (fun w => d.value w i = 0) :=
  d.zero _ e.1 (e.2.trans Omega.Internal.val_zero)

theorem Rep.step (e : d.Rep i x) (f : d.Rep j (x + 1)) :
    P.Supports u (fun w => d.value w j = d.value w i + 1) := by
  have mem := (dom_iff x.val).mp x.dom
  apply d.step _ _ e.1 f.1 (by rw [e.2]; exact mem)
  rw [e.2,f.2,Omega.Internal.val_add,Omega.Internal.val_one,plus_one mem]

theorem Rep.one (e : d.Rep i 1) :
    P.Supports u (fun w => d.value w i = 1) := by
  obtain ⟨j,hj⟩ : ∃ j, d.Rep j 0 := d.cover _
  have step := Rep.step hj (j := i) (by rw [zero_add]; exact e)
  exact (step.and (Rep.zero hj)).imp fun w h => by rw [h.1,h.2,zero_add]

/-- Positive equality and strict order are enough. -/
structure Ordered (d : s.BottomTests P u) : Prop where
  lands : ∀ i, d.bot i → s.view i ∈ (ω : V)
  same : ∀ {i j : M} {x : N}, d.Rep i x → d.Rep j x →
    P.Supports u (fun w => d.value w i = d.value w j)
  lt : ∀ {i j : M} {x y : N}, d.Rep i x → d.Rep j y → x < y →
    P.Supports u (fun w => d.value w i < d.value w j)

theorem Ordered.rep (o : d.Ordered) (hi : d.bot i) : ∃ x, d.Rep i x :=
  ⟨⟨s.view i,(dom_iff _).mpr (o.lands i hi)⟩,hi,rfl⟩

theorem Ordered.compare (o : d.Ordered) (hi : d.Rep i x) (hj : d.Rep j y) :
    P.Supports u (fun w => (d.value w i = d.value w j ↔ x = y) ∧
      (d.value w i < d.value w j ↔ x < y)) := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact (o.lt hi hj h).imp fun _ e =>
      ⟨iff_of_false e.ne h.ne,iff_of_true e h⟩
  · exact (o.same hi hj).imp fun _ e => by simp [e]
  exact (o.lt hj hi h).imp fun _ e =>
    ⟨iff_of_false e.ne' h.ne',iff_of_false (lt_asymm e) (lt_asymm h)⟩

def Graph (d : s.BottomTests P u) (op : M → M → M) (i j k : M) :=
  P.Supports u (fun w => d.value w k = op (d.value w i) (d.value w j))

structure Arithmetic (d : s.BottomTests P u) : Prop extends Ordered d where
  add : ∀ {i j k : M} {x y : N}, d.Rep i x → d.Rep j y → d.Rep k (x+y) →
    d.Graph (· + ·) i j k
  mul : ∀ {i j k : M} {x y : N}, d.Rep i x → d.Rep j y → d.Rep k (x*y) →
    d.Graph (· * ·) i j k

end Names.Presents.BottomTests

end Cardinals.Triples.Selection
end
