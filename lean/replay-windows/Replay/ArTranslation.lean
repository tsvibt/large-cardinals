module
public import Replay.Schemata
public import Replay.Bounded

@[expose] public section

/-!
# Bounded arithmetic in the two-sorted language

A term graph relates the value at number index zero to the parameters at
higher indices. The translation uses only the arithmetic atoms and number
quantifiers of `Two`. It preserves the convention that absent parameters
have value zero, including when a matrix is closed to a sentence.
-/

set_option autoImplicit false
namespace Replay.Product.Family
open Replay.Logic

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

namespace ArTerm

/-- Keep the output at index zero and skip one intervening number. -/
def skip (p : Two) : Two := p.rename (Formula.liftIndex Nat.succ) id

theorem skip_eval (p : Two) (h : Arithmetic G) (hc : G.Cut I)
    (x y : Subtype I) (xs : List (Subtype I)) (sets : List (Domain I)) :
    (skip p).eval h hc (x :: y :: xs) sets ↔ p.eval h hc (x :: xs) sets := by
  apply Two.rename_eval
  · intro i
    cases i <;> rfl
  · exact fun _ => rfl

/-- For binary operations the second input must skip both the first input
and the output. The innermost number list starts with right, left, output. -/
def graph : ArTerm → Two
  | .var i => .eq 0 (i+1)
  | .zero => .isZero 0
  | .succ t => .exNum (.conj (skip t.graph) (.succ 0 1))
  | .add s t => .exNum (.conj (skip s.graph)
      (.exNum (.conj (skip (skip t.graph)) (.plus 1 0 2))))
  | .mul s t => .exNum (.conj (skip s.graph)
      (.exNum (.conj (skip (skip t.graph)) (.times 1 0 2))))

theorem graph_eval (t : ArTerm) (h : Arithmetic G) (hc : G.Cut I)
    (x : Subtype I) (xs : List (Subtype I)) (sets : List (Domain I)) :
    t.graph.eval h hc (x :: xs) sets ↔ x = t.eval (cutOps h hc) xs := by
  induction t generalizing x with
  | var | zero => rfl
  | succ t ih =>
    simp only [graph, Two.eval, skip_eval, ih, List.getD_cons_zero, List.getD_cons_succ,
      exists_eq_left, eval]
    exact eq_comm
  | add s t ih jh | mul s t ih jh =>
    simp only [graph, Two.eval, skip_eval, ih, jh, List.getD_cons_zero, List.getD_cons_succ,
      exists_eq_left, eval]
    exact eq_comm

/-- A completely empty assignment also defaults the output to zero. -/
theorem graph_eval_all (t : ArTerm) (h : Arithmetic G) (hc : G.Cut I)
    (xs : List (Subtype I)) (sets : List (Domain I)) :
    t.graph.eval h hc xs sets ↔ xs.getD 0 (beginning hc) = t.eval (cutOps h hc) xs.tail := by
  rw [← graph_eval t h hc _ _ sets]
  refine (t.graph.rename_eval id id h hc xs xs sets sets (fun _ => rfl) (fun _ => rfl)).symm.trans ?_
  apply Two.rename_eval
  · intro i
    cases xs <;> cases i <;> rfl
  · exact fun _ => rfl

theorem graph_unique (t : ArTerm) (h : Arithmetic G) (hc : G.Cut I)
    (xs : List (Subtype I)) (sets : List (Domain I)) :
    ∃! x, t.graph.eval h hc (x :: xs) sets :=
  ⟨_, (t.graph_eval h hc _ xs sets).mpr rfl, fun x => (t.graph_eval h hc x xs sets).mp⟩

/-- Read the head of the number list as a candidate bounded witness.
The bound itself is computed in the outer environment. -/
def bounds (t : ArTerm) : Two := .exNum (.conj (skip t.graph) (.neg (.lt 0 1)))

theorem bounds_eval (t : ArTerm) (h : Arithmetic G) (hc : G.Cut I)
    (x : Subtype I) (xs : List (Subtype I)) (sets : List (Domain I)) :
    t.bounds.eval h hc (x :: xs) sets ↔ x ≤ t.eval (cutOps h hc) xs := by
  simp only [bounds, Two.eval, skip_eval, graph_eval, List.getD_cons_zero,
    List.getD_cons_succ, exists_eq_left, not_lt]

end ArTerm

namespace ArForm

/-- Compile a matrix with its original de Bruijn indices. -/
def toTwo : ArForm → Two
  | .eq s t => .exNum (.conj s.graph t.graph)
  | .le s t => .exNum (.conj s.graph t.bounds)
  | .neg φ => .neg φ.toTwo
  | .conj φ ψ => .conj φ.toTwo ψ.toTwo
  | .bex t φ => .exNum (.conj t.bounds φ.toTwo)

theorem toTwo_eval (φ : ArForm) (h : Arithmetic G) (hc : G.Cut I)
    (xs : List (Subtype I)) (sets : List (Domain I)) :
    φ.toTwo.eval h hc xs sets ↔ φ.sat (cutOps h hc) xs := by
  induction φ generalizing xs with
  | eq | le =>
    simp only [toTwo, Two.eval, ArTerm.graph_eval, ArTerm.bounds_eval, exists_eq_left, sat]
  | neg φ ih => exact not_congr (ih _)
  | conj φ ψ ih jh => exact and_congr (ih _) (jh _)
  | bex t φ ih => simp only [toTwo, Two.eval, ArTerm.bounds_eval, ih, sat]

/-- Under the three binders the number list begins with zero, b, a.
Route every free index beyond the pair to the bound zero. -/
def pairSlot : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ + 2 => 0

/-- Express ∀ a, ∃ b, φ(b,a), closing even unused higher parameter slots. -/
def piTwo (φ : ArForm) : Two :=
  .allNum (.exNum (.exNum (.conj (.isZero 0) (φ.toTwo.rename pairSlot id))))

theorem piTwo_eval_all (φ : ArForm) (h : Arithmetic G) (hc : G.Cut I)
    (xs : List (Subtype I)) (sets : List (Domain I)) :
    φ.piTwo.eval h hc xs sets ↔ ∀ a : Subtype I, ∃ b : Subtype I, φ.sat (cutOps h hc) [b,a] := by
  simp only [piTwo, Two.allNum_eval, Two.eval, List.getD_cons_zero, exists_eq_left]
  refine forall_congr' fun a => exists_congr fun b => ?_
  rw [← φ.toTwo_eval h hc [b,a] sets]
  apply Two.rename_eval
  · intro i
    match i with
    | 0 | 1 | _ + 2 => rfl
  · exact fun _ => rfl

theorem piTwo_eval (φ : ArForm) (h : Arithmetic G) (hc : G.Cut I) :
    φ.piTwo.eval h hc [] [] ↔ ∀ a : Subtype I, ∃ b : Subtype I, φ.sat (cutOps h hc) [b,a] :=
  φ.piTwo_eval_all h hc [] []

end ArForm
end Replay.Product.Family
