module

public import Cardinals.GreedyWords.Scan
public import Mathlib.Order.PiLex
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace Cardinals.GreedyWords

variable {α : Type*} {d : ℕ}

abbrev Table (α : Type*) := α → α → Option α

structure Laws [LinearOrder α] (T : Table α) : Prop where
  below : ∀ {a x u}, T a x = some u → x < a ∧ u < a
  inc : ∀ {a x y u v}, T a x = some u → T a y = some v → x < y → u < v
  copy : ∀ {a x y z u v w}, T a x = some u → T a y = some v → T a z = some w →
    (T x y = some z ↔ T u v = some w)

open Classical in
noncomputable def cut (T : Table α) (L : Set α) : Table α :=
  fun a x => if a ∈ L ∧ x ∈ L then (T a x).filter (fun u => decide (u ∈ L)) else none

theorem cut_some {T : Table α} {L : Set α} {a x u : α} :
    cut T L a x = some u ↔ T a x = some u ∧ a ∈ L ∧ x ∈ L ∧ u ∈ L := by
  classical
  unfold cut
  split
  · rename_i h
    simp [Option.filter_eq_some_iff, h.1, h.2]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun e => h ⟨e.2.1, e.2.2.1⟩

theorem cut_eq {T : Table α} {L : Set α} {a x : α} (ha : a ∈ L) (hx : x ∈ L)
    (out : ∀ u, T a x = some u → u ∈ L) : cut T L a x = T a x := by
  cases e : T a x with
  | none => simp [cut, e]
  | some u => exact cut_some.mpr ⟨e, ha, hx, out u e⟩

theorem Laws.cut [LinearOrder α] {T : Table α} (h : Laws T) (L : Set α) :
    Laws (cut T L) where
  below e := h.below (cut_some.mp e).1
  inc e f := h.inc (cut_some.mp e).1 (cut_some.mp f).1
  copy e f g := by
    obtain ⟨ex, _, x, u⟩ := cut_some.mp e
    obtain ⟨ey, _, y, v⟩ := cut_some.mp f
    obtain ⟨ez, _, z, w⟩ := cut_some.mp g
    simp only [cut_some, x, y, z, u, v, w, and_true, h.copy ex ey ez]

abbrev Word (α : Type*) (d : ℕ) := Lex (Fin d → α)

theorem earlier [LinearOrder α] {v w : Word α d} :
    v < w ↔ ∃ i, (∀ j < i, ofLex v j = ofLex w j) ∧ ofLex v i < ofLex w i :=
  Iff.rfl

/-- Minimize successive coordinates on the fibre of the already chosen prefix. -/
theorem wordWF [LinearOrder α] [WellFoundedLT α] : WellFoundedLT (Word α d) := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro S h
  have aux : ∀ k : ℕ, k ≤ d → ∃ w ∈ S, ∀ v ∈ S, ∀ i : Fin d, i.val < k →
      (∀ j < i, ofLex v j = ofLex w j) → ¬ ofLex v i < ofLex w i := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨h.choose, h.choose_spec, fun _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨w, hw, low⟩ := ih (by omega)
      let p : Fin d := ⟨k, hk⟩
      let F := {v ∈ S | ∀ j < p, ofLex v j = ofLex w j}
      obtain ⟨_, ⟨v, ⟨hv, same⟩, rfl⟩, least⟩ :=
        wellFounded_lt.has_min ((fun v : Word α d => ofLex v p) '' F) ⟨_, w, ⟨hw, fun _ _ => rfl⟩, rfl⟩
      refine ⟨v, hv, ?_⟩
      intro u hu i hi eq
      by_cases l : i < p
      · rw [same i l]
        exact low u hu i l (fun j h => (eq j h).trans (same j (lt_trans h l)))
      have e : i = p := Fin.ext (by change ¬ i.val < k at l; change i.val = k; omega)
      subst i
      exact least _ ⟨u, ⟨hu, fun j h => (eq j h).trans (same j h)⟩, rfl⟩
  obtain ⟨w, hw, least⟩ := aux d le_rfl
  refine ⟨w, hw, fun v hv e => ?_⟩
  obtain ⟨i, hi, lt⟩ := earlier.mp e
  exact least v hv i i.isLt hi lt

scoped instance [LinearOrder α] [WellFoundedLT α] : WellFoundedLT (Word α d) := wordWF

/-- None indexes the *position* of the extra letter. Its value can itself be absent. -/
abbrev Pos (d : ℕ) := Option (Fin d)
abbrev Pattern (d : ℕ) := Finset (Pos d × Pos d)

structure Test (d : ℕ) where
  long : 2 ≤ d
  patterns : List (Pattern d)

namespace Test

variable (P : Test d) (T : Table α)

def read (w : Word α d) : Pos d → Option α
  | some i => some (ofLex w i)
  | none =>
    have := P.long
    T (ofLex w ⟨d-2, by omega⟩) (ofLex w ⟨d-1, by omega⟩)

def hit (w v : Word α d) : Prop :=
  ∃ p ∈ P.patterns, ∀ ij ∈ p, ∃ x, P.read T w ij.1 = some x ∧ P.read T v ij.2 = some x

def scan (D : Set (Word α d)) : Scan (Word α d) := ⟨D, P.hit T⟩

def Covered (L : Set α) (w : Word α d) : Prop :=
  ∀ i x, P.read T w i = some x → x ∈ L

theorem read_cut {L : Set α} {w : Word α d} (h : P.Covered T L w) :
    P.read (cut T L) w = P.read T w := by
  funext i
  cases i with
  | some => rfl
  | none =>
    have all : ∀ i, ofLex w i ∈ L := fun i => h (some i) _ rfl
    exact cut_eq (all _) (all _) (h none)

theorem hit_cut {L : Set α} {w v : Word α d}
    (hw : P.Covered T L w) (hv : P.Covered T L v) :
    P.hit (cut T L) w v ↔ P.hit T w v := by
  unfold hit
  rw [P.read_cut T hw, P.read_cut T hv]

theorem restrict [LinearOrder α] [WellFoundedLT α] {D U : Set (Word α d)} {L : Set α}
    (sub : U ⊆ D) (cov : ∀ w ∈ (P.scan T D).shrink U, P.Covered T L w) :
    let s := P.scan T D
    let t := P.scan (cut T L) (s.shrink U)
    ∀ w ∈ s.shrink U, (t.kept w ↔ s.kept w) ∧ t.rep w = s.rep w :=
  (P.scan T D).restrict (P.scan (cut T L) ((P.scan T D).shrink U))
    ((P.scan T D).shrink_sub sub) ((P.scan T D).shrink_closed sub)
    (fun w hw v hv => P.hit_cut T (cov w hw) (cov v hv))

end Test
end Cardinals.GreedyWords
