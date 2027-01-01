module
public import Replay.Coded
public import Replay.Schemata

@[expose] public section

/-! Determinacy as a two-sorted formula. A code is one set. Bit zero is
its side and the remaining bits answer histories indexed by length and
binary value. A sees only strictly earlier bits, B also the current bit. -/
set_option autoImplicit false
namespace Replay.Logic.Two
open Replay.Product Replay.Product.Family
noncomputable section
variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}
variable (h : Arithmetic G) (hc : G.Cut I) (ns : List (Subtype I)) (ss : List (Domain I))

def bound (i j : ℕ) : Two := exNum ((power (i+1) 0).conj (lt (j+1) 0).neg)

theorem bound_eval (i j : ℕ) :
    (bound i j).eval h hc ns ss ↔ powTime hc (ns.getD i (beginning hc)) ≤
      ns.getD j (beginning hc) := by
  simp [bound,eval]

/-- Free numbers are the length, then the address. -/
def span : Two := (bound 0 1).conj (exNum ((succ 1 0).conj (bound 0 2).neg))

theorem span_eval (k r : Subtype I) :
    span.eval h hc (k :: r :: ns) ss ↔
      G.exp k.val ≤ r.val ∧ r.val < G.exp (successor k.val) := by
  simp only [span,eval,bound_eval,List.getD_cons_zero,List.getD_cons_succ,not_le,
    exists_eq_left']
  rfl

def lengthTest (b : Bool) : Two := if b then eq 2 0 else succ 2 0

/-- Free numbers are address and time. The first three sets are the
response, the opponent word, and the code. -/
def address (b : Bool) : Two :=
  exNum ((lengthTest b).conj
    (span.conj (allNum ((lt 0 1).imp ((bit 2 0).both (mem 0 1))))))

theorem address_eval (b : Bool) (r j : Subtype I) (y x : Domain I) :
    (address b).eval h hc (r :: j :: ns) (y :: x :: ss) ↔ Addressed b x j r := by
  have vis (l : Subtype I) : l < (if b then j else nextTime h.toRich hc j) ↔ visible b l j := by
    cases b
    · rw [ite_eq_right (by decide),← not_le,nextTime_le_iff,not_lt]
      simp [visible,or_iff_right_of_imp le_of_lt]
    · simp [visible]
  have test (k : Subtype I) :
      (lengthTest b).eval h hc (k :: r :: j :: ns) (y :: x :: ss) ↔
        (if b then j else nextTime h.toRich hc j) = k := by
    cases b <;> rfl
  have ev : (if b then j else nextTime h.toRich hc j).val = extent b j.val := by
    cases b <;> rfl
  simp only [address,eval,test,span_eval,allNum_eval,imp_eval,both_eval,
    List.getD_cons_zero,List.getD_cons_succ,exists_eq_left',vis,ev,and_assoc,← Bool.eq_iff_iff]
  rfl

def follows (b : Bool) : Two :=
  allNum (exNum ((address b).conj ((mem 0 2).both (mem 1 0))))

theorem follows_eval (b : Bool) (c x y : Domain I) (he : c.val (beginning hc) = b) :
    (follows b).eval h hc ns (y :: x :: c :: ss) ↔ Reads hc c b x y := by
  simp only [follows,allNum_eval,eval,address_eval,both_eval,List.getD_cons_zero,
    List.getD_cons_succ,← Bool.eq_iff_iff,Reads,he,true_and]


def sideTest (b : Bool) : Two :=
  let a := exNum ((isZero 0).conj (mem 0 0))
  if b then a else a.neg

theorem sideTest_eval (b : Bool) (c : Domain I) :
    (sideTest b).eval h hc ns (c :: ss) ↔ c.val (beginning hc) = b := by
  cases b <;> simp [sideTest,eval]

/-- Reorder the public tracks and skip the strategy code. -/
def playSlot (b : Bool) : ℕ → ℕ
  | 0 => if b then 0 else 1
  | 1 => if b then 1 else 0
  | i+2 => i+3

def scored (f : Two) (b : Bool) : Two :=
  let p := f.rename id (playSlot b)
  if b then p else p.neg

theorem scored_eval (f : Two) (b : Bool) (c x y : Domain I) :
    (f.scored b).eval h hc ns (y :: x :: c :: ss) ↔
      ((if b then Payoff f h hc ns ss y x else Payoff f h hc ns ss x y) ↔ b = true) := by
  cases b <;> simp only [scored,Bool.false_eq_true,↓reduceIte,iff_true,iff_false,
    eval,Payoff]
  · apply not_congr
    apply rename_eval
    · exact fun _ => rfl
    · intro i
      match i with
      | 0 | 1 | _+2 => rfl
  · apply rename_eval
    · exact fun _ => rfl
    · intro i
      match i with
      | 0 | 1 | _+2 => rfl

def winner (f : Two) (b : Bool) : Two :=
  exSet ((sideTest b).conj (allSet (allSet ((follows b).imp (f.scored b)))))

theorem winner_eval (f : Two) (b : Bool) :
    (f.winner b).eval h hc ns ss ↔ ∃ c, TapeWins hc (Payoff f h hc ns ss) b c := by
  simp only [winner,eval,sideTest_eval,allSet_eval,imp_eval,scored_eval,TapeWins]
  apply exists_congr
  intro c
  apply and_congr_right
  intro he
  simp only [follows_eval h hc ns ss b c _ _ he]

/-- Assert exactly one winning side. Non-vacuity of the play relation is
verified for every code independently by tape_total and tape_duel. -/
def det (f : Two) : Two := (f.winner true).both (f.winner false).neg

theorem det_eval (f : Two) :
    f.det.eval h hc ns ss ↔ DeterminedByCode hc (Payoff f h hc ns ss) := by
  simp only [det,both_eval,eval,winner_eval,DeterminedByCode]
  constructor
  · intro e
    by_cases ht : ∃ c, TapeWins hc (Payoff f h hc ns ss) true c
    · refine ⟨true,ht,?_⟩
      rintro (_ | _) hb
      · exact False.elim ((e.mp ht) hb)
      · rfl
    · refine ⟨false,of_not_not (mt e.mpr ht),?_⟩
      rintro (_ | _) hb
      · rfl
      · exact False.elim (ht hb)
  · rintro ⟨b,hb,hu⟩
    constructor
    · intro ht hf
      exact absurd ((hu true ht).trans (hu false hf).symm) (by decide)
    · intro hf
      cases b
      · exact False.elim (hf hb)
      · exact hb

end
end Replay.Logic.Two
