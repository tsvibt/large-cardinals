module
public import Replay.TwoSorted

@[expose] public section

/-! Instances of the comprehension and induction schemata in the two-sorted
language. The first free number of the input formula is the variable of
the schema. Its remaining free numbers and all its free sets are parameters.
Their values may be arbitrary elements of the corresponding cut domains. -/

set_option autoImplicit false
namespace Replay.Logic.Two
open Replay.Product Replay.Product.Family
noncomputable section

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

/-- Rename free indices independently in each sort. -/
def rename : Two → (ℕ → ℕ) → (ℕ → ℕ) → Two
  | .isZero x, ρ, _ => .isZero (ρ x)
  | .succ x y, ρ, _ => .succ (ρ x) (ρ y)
  | .plus x y z, ρ, _ => .plus (ρ x) (ρ y) (ρ z)
  | .times x y z, ρ, _ => .times (ρ x) (ρ y) (ρ z)
  | .power x y, ρ, _ => .power (ρ x) (ρ y)
  | .bit x y, ρ, _ => .bit (ρ x) (ρ y)
  | .eq x y, ρ, _ => .eq (ρ x) (ρ y)
  | .lt x y, ρ, _ => .lt (ρ x) (ρ y)
  | .mem x X, ρ, σ => .mem (ρ x) (σ X)
  | .neg p, ρ, σ => .neg (p.rename ρ σ)
  | .conj p q, ρ, σ => .conj (p.rename ρ σ) (q.rename ρ σ)
  | .exNum p, ρ, σ => .exNum (p.rename (Formula.liftIndex ρ) σ)
  | .exSet p, ρ, σ => .exSet (p.rename ρ (Formula.liftIndex σ))

theorem rename_eval (p : Two) (ρ σ : ℕ → ℕ) (h : Arithmetic G) (hc : G.Cut I)
    (nums nums' : List (Subtype I)) (sets sets' : List (Domain I))
    (hn : ∀ i, nums'.getD (ρ i) (beginning hc) = nums.getD i (beginning hc))
    (hs : ∀ i, sets'.getD (σ i) (silent I) = sets.getD i (silent I)) :
    (p.rename ρ σ).eval h hc nums' sets' ↔ p.eval h hc nums sets := by
  induction p generalizing ρ σ nums nums' sets sets' with
  | isZero | succ | plus | times | power | bit | eq | lt => simp only [rename, eval, hn]
  | mem => simp only [rename, eval, hn, hs]
  | neg p ih => exact not_congr (ih _ _ _ _ _ _ hn hs)
  | conj p q ih jh => exact and_congr (ih _ _ _ _ _ _ hn hs) (jh _ _ _ _ _ _ hn hs)
  | exNum p ih =>
    rw [rename, eval, eval]
    apply exists_congr
    intro t
    apply ih
    · intro i
      cases i with
      | zero => rfl
      | succ i => exact hn i
    · exact hs
  | exSet p ih =>
    rw [rename, eval, eval]
    apply exists_congr
    intro w
    apply ih
    · exact hn
    · intro i
      cases i with
      | zero => rfl
      | succ i => exact hs i

variable (f : Two) (h : Arithmetic G) (hc : G.Cut I) (nums : List (Subtype I)) (sets : List (Domain I))

theorem imp_eval (p q : Two) :
    (p.imp q).eval h hc nums sets ↔ (p.eval h hc nums sets → q.eval h hc nums sets) := by
  simp only [imp, eval, not_and, not_not]

theorem both_eval (p q : Two) :
    (p.both q).eval h hc nums sets ↔ (p.eval h hc nums sets ↔ q.eval h hc nums sets) := by
  simp only [both, eval, imp_eval, iff_iff_implies_and_implies]

theorem allNum_eval (p : Two) :
    p.allNum.eval h hc nums sets ↔ ∀ t, p.eval h hc (t :: nums) sets := by
  simp only [allNum, eval, not_exists, not_not]

theorem allSet_eval (p : Two) :
    p.allSet.eval h hc nums sets ↔ ∀ w, p.eval h hc nums (w :: sets) := by
  simp only [allSet, eval, not_exists, not_not]

/-- Move set parameters past the fresh set witness. -/
def comp : Two := exSet (allNum ((mem 0 0).both (f.rename id Nat.succ)))

theorem comp_eval :
    f.comp.eval h hc nums sets ↔
      ∃ w : Domain I, ∀ t, w.val t = true ↔ f.eval h hc (t :: nums) sets := by
  simp only [comp, eval, allNum_eval, both_eval, List.getD_cons_zero]
  apply exists_congr
  intro w
  apply forall_congr'
  intro t
  exact iff_congr Iff.rfl (f.rename_eval id Nat.succ h hc _ _ _ _ (fun _ => rfl) (fun _ => rfl))

def base : Two := exNum ((isZero 0).conj f)

/-- Inside the second copy of the formula the new number at index zero
is the successor. Skip the old input at index one when reading parameters. -/
def step : Two :=
  allNum (f.imp (allNum ((succ 1 0).imp (f.rename (Formula.liftIndex Nat.succ) id))))

def induct : Two := f.base.imp (f.step.imp f.allNum)

theorem base_eval :
    f.base.eval h hc nums sets ↔ f.eval h hc (beginning hc :: nums) sets := by
  simp [base, eval]

theorem step_eval :
    f.step.eval h hc nums sets ↔
      ∀ t, f.eval h hc (t :: nums) sets → f.eval h hc (nextTime h.toRich hc t :: nums) sets := by
  simp only [step, allNum_eval, imp_eval, eval, List.getD_cons_succ, List.getD_cons_zero]
  apply forall_congr'
  intro t
  have he (s : Subtype I) :
      (f.rename (Formula.liftIndex Nat.succ) id).eval h hc (s :: t :: nums) sets ↔
        f.eval h hc (s :: nums) sets := by
    apply rename_eval
    · intro i
      cases i <;> rfl
    · exact fun _ => rfl
  simp [he]

theorem induct_eval :
    f.induct.eval h hc nums sets ↔
      (f.eval h hc (beginning hc :: nums) sets →
       (∀ t, f.eval h hc (t :: nums) sets → f.eval h hc (nextTime h.toRich hc t :: nums) sets) →
       ∀ t, f.eval h hc (t :: nums) sets) := by
  simp only [induct, imp_eval, base_eval, step_eval, allNum_eval]

/-- Universal closure over a block of number variables. -/
def allN : ℕ → Two → Two
  | 0, p => p
  | n + 1, p => allNum (allN n p)

/-- Existence and uniqueness for the graphs of zero, successor,
addition and multiplication. -/
def graphs : Two :=
  let zeroGraph := (exNum (isZero 0)).conj
    (allN 2 ((isZero 1).imp ((isZero 0).imp (eq 1 0))))
  let succGraph := (allNum (exNum (succ 1 0))).conj
    (allN 3 ((succ 2 1).imp ((succ 2 0).imp (eq 1 0))))
  let addGraph := (allN 2 (exNum (plus 2 1 0))).conj
    (allN 4 ((plus 3 2 1).imp ((plus 3 2 0).imp (eq 1 0))))
  let mulGraph := (allN 2 (exNum (times 2 1 0))).conj
    (allN 4 ((times 3 2 1).imp ((times 3 2 0).imp (eq 1 0))))
  zeroGraph.conj (succGraph.conj (addGraph.conj mulGraph))

theorem graphs_eval : graphs.eval h hc nums sets := by
  simp only [graphs, allN, allNum_eval, imp_eval, eval, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨⟨⟨_, rfl⟩, fun _ _ hx hy => hx.trans hy.symm⟩, ?_, ?_, ?_⟩
  · exact ⟨fun _ => ⟨_, rfl⟩, fun _ _ _ hx hy => hx.symm.trans hy⟩
  · exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ hx hy => hx.symm.trans hy⟩
  · exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ hx hy => hx.symm.trans hy⟩

/-- Seven relational Robinson axioms, together with the graph laws.
For the recursive equations the five variables in binding order are
the inputs, the successor of the second input, the old result and
the new result. -/
def robinson : Two :=
  let q1 := allN 2 ((succ 1 0).imp (isZero 0).neg)
  let q2 := allN 3 ((succ 2 0).imp ((succ 1 0).imp (eq 2 1)))
  let q3 := allNum ((isZero 0).neg.imp (exNum (succ 0 1)))
  let q4 := allN 2 ((isZero 0).imp (plus 1 0 1))
  let q5 := allN 5 ((succ 3 2).imp ((plus 4 3 1).imp ((succ 1 0).imp (plus 4 2 0))))
  let q6 := allN 2 ((isZero 0).imp (times 1 0 0))
  let q7 := allN 5 ((succ 3 2).imp ((times 4 3 1).imp ((plus 1 4 0).imp (times 4 2 0))))
  graphs.conj (q1.conj (q2.conj (q3.conj (q4.conj (q5.conj (q6.conj q7))))))

theorem robinson_eval : robinson.eval h hc nums sets := by
  refine And.intro (graphs_eval h hc nums sets) ?_
  simp only [allN, allNum_eval, imp_eval, eval, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ rfl
    exact nextTime_ne_beginning h.toRich hc x
  · exact fun _ _ _ hx hy => nextTime_injective h.toRich hc (hx.trans hy.symm)
  · exact fun x hx => previous h.toRich hc x hx
  · rintro x _ rfl
    exact addTime_zero h hc x
  · rintro x y _ _ _ rfl rfl rfl
    exact addTime_next h hc x y
  · rintro x _ rfl
    exact mulTime_zero h hc x
  · rintro x y _ _ _ rfl rfl rfl
    exact mulTime_next h hc x y

/-- The defining recursion for strict order, written with implication
and negation for the disjunction in the successor clause. -/
def order : Two :=
  let atZero := allN 2 ((isZero 0).imp (lt 1 0).neg)
  let atSucc := allN 3 ((succ 1 0).imp ((lt 2 0).both ((lt 2 1).neg.imp (eq 2 1))))
  atZero.conj atSucc

theorem order_eval : order.eval h hc nums sets := by
  simp only [order, allN, allNum_eval, both_eval, imp_eval, eval,
    List.getD_cons_succ, List.getD_cons_zero]
  constructor
  · rintro x _ rfl
    exact not_lt_of_ge (show beginning hc ≤ x from least _)
  · rintro x y _ rfl
    rw [← not_le, nextTime_le_iff, not_lt]
    exact ⟨fun hxy hyx => le_antisymm hxy (le_of_not_gt hyx),
      fun he => le_of_not_gt fun hyx => (ne_of_lt hyx) (he (not_lt_of_ge hyx.le)).symm⟩

end
end Replay.Logic.Two

