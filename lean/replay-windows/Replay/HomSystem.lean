module
public import Replay.ProjectiveLevel
public import Replay.WMeasurables

@[expose] public section

/-! Homogeneous systems on a game with a finite list of extra tracks.
Level n+1 has seen x through n and y strictly before n. The first
move thus contains no y bit. Subsequent moves contain the preceding
y bit, the current x bit and the current bits of the extra tracks. -/
set_option autoImplicit false
namespace Replay.Hom
open Filter ClosedGame Refutation.Hilbert.W

variable {Y : Type} {P : Predicate}

def tracks (zs : List Stream) (n : ℕ) : List (List Bool) :=
  zs.map (fun z => past z (n+1))

/-- A level ultrafilter is on lists, concentrated on legal witnesses
of the correct length. Prefix restriction preserves measure. On positive
branches every sequence of large sets can be met simultaneously. -/
structure System (Y : Type) (P : Predicate) where
  node : List (Bool × Y) → List Bool → List (List Bool) → Prop
  μ : List Bool → List Bool → List (List Bool) → Ultrafilter (List Y)
  support : ∀ (x y : Stream) zs n,
    ∀ᶠ w in (μ (past x (n+1)) (past y n) (tracks zs n)).toFilter,
      w.length = n+1 ∧ node ((past x (n+1)).zip w) (past y n) (tracks zs n)
  coherent : ∀ (x y : Stream) zs i n, i ≤ n → ∀ E : List Y → Prop,
    (∀ᶠ w in (μ (past x (i+1)) (past y i) (tracks zs i)).toFilter, E w) ↔
    (∀ᶠ w in (μ (past x (n+1)) (past y n) (tracks zs n)).toFilter, E (w.take (i+1)))
  project : ∀ (v : ℕ → Bool × Y) (y : Stream) zs,
    (∀ n, node (past v (n+1)) (past y n) (tracks zs n)) → P (fun i => (v i).1) y zs
  lift : ∀ (x y : Stream) zs, P x y zs → ∀ E : ℕ → List Y → Prop,
    (∀ n, ∀ᶠ w in (μ (past x (n+1)) (past y n) (tracks zs n)).toFilter, E n w) →
    ∃ z : ℕ → Y, ∀ n, E n (past z (n+1))

namespace System
variable (T : System Y P)

/-- Check the previous odd position after II has played. -/
def safe (s : List (Bool × Y)) (t : List Bool) : Prop :=
  match t.reverse with
  | [] => True
  | _ :: r => T.node s r.reverse []

theorem safe_succ (v : ℕ → Bool × Y) (y : Stream) (n : ℕ) :
    T.safe (past v (n+1)) (past y (n+1)) ↔ T.node (past v (n+1)) (past y n) [] := by
  rw [snoc y n]
  simp [safe,List.reverse_append]

/-- Restrict to zero extra tracks. Simultaneously impose the support
tests and the new tests requested by the projected strategy. -/
def tree : Tree Y (fun x y => P x y []) where
  safe := T.safe
  measure := fun xs ys => T.μ xs ys []
  project := by
    intro v y h
    exact T.project v y [] fun n => (T.safe_succ v y n).mp (h (n+1))
  lift := by
    intro x y h E he
    let F := fun (n : ℕ) (w : List Y) =>
      (w.length = n+1 ∧ T.node ((past x (n+1)).zip w) (past y n) []) ∧ E n w
    obtain ⟨z,hz⟩ := T.lift x y [] h F (fun n => (T.support x y [] n).and (he n))
    refine ⟨z,?_,fun n => (hz n).2⟩
    intro n
    cases n with
    | zero => exact True.intro
    | succ n =>
      apply (T.safe_succ _ _ _).mpr
      have hn : T.node ((past x (n+1)).zip (past z (n+1))) (past y n) [] := (hz n).1.2
      rwa [zip_past] at hn

end System

variable {D : Type} (R : D → D → Prop)

/-- Intersect families indexed by the members of a. Using this at a
Woodin a asks for a⁺-completeness. -/
def CompleteAt (a : D) (T : System Y P) : Prop :=
  ∀ (x y : Stream) zs n, ∀ E : Points R a → List Y → Prop,
    (∀ i, ∀ᶠ w in (T.μ (past x (n+1)) (past y n) (tracks zs n)).toFilter, E i w) →
    ∀ᶠ w in (T.μ (past x (n+1)) (past y n) (tracks zs n)).toFilter, ∀ i, E i w

def HomAt (a : D) (P : Predicate) : Prop :=
  ∃ Y : Type, Nonempty Y ∧ ∃ T : System Y P, CompleteAt R a T

def Below (b : D) (P : Predicate) : Prop := ∀ a, R a b → HomAt R a P

theorem represented {a : D} (h : HomAt R a P) :
    Represented (fun x y => P x y []) := by
  obtain ⟨Y,hy,T,_⟩ := h
  exact ⟨Y,hy,⟨T.tree⟩⟩

end Replay.Hom
