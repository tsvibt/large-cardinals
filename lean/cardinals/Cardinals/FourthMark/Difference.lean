module

public import Cardinals.FourthMark.ClosedProjection
public import Cardinals.FourthMark.QuadOrder
public import Mathlib.Order.WithBot
public import Mathlib.Data.Nat.Pairing

/-! A difference class on Cantor space. We use decreasing coanalytic tests
and accept on odd first failure, counting a missing failure as the length.
The tests and the determinacy hypothesis admit arbitrary real parameters. -/

@[expose] public section
namespace Cardinals.FourthMark.DST

/-- Closure under countable unions, with an arbitrary restriction on the index.
One extra entry of the witness names the chosen closed set. -/
theorem analytic_union {I : Type} (code : I → ℕ) (inj : Function.Injective code)
    (S : I → Prop) {A : I → Moves → Prop} (h : ∀ i, Analytic (A i)) :
    Analytic (fun x => ∃ i, S i ∧ A i x) := by
  let R := fun i => Classical.choose (h i)
  have spec (i) : Closed (R i) ∧ ∀ x, A i x ↔ ∃ w, R i x w :=
    Classical.choose_spec (h i)
  refine ⟨fun x w => ∃ i, S i ∧ w 0 = code i ∧ R i x (fun n => w (n+1)),?_,?_⟩
  · intro x w approx
    obtain ⟨_,v,⟨i,si,ei,_⟩,e⟩ := approx 0
    have tag := (e 0 le_rfl).2.symm.trans ei
    refine ⟨i,si,tag,(spec i).1 _ _ ?_⟩
    intro n
    obtain ⟨y,u,⟨j,_,ej,hu⟩,eq⟩ := approx (n+1)
    have same := inj (ej.symm.trans (((eq 0 (Nat.zero_le _)).2).trans tag))
    subst j
    exact ⟨y,fun l => u (l+1),hu,fun l hl =>
      ⟨(eq l (by omega)).1,(eq (l+1) (by omega)).2⟩⟩
  · intro x
    constructor
    · rintro ⟨i,si,hi⟩
      obtain ⟨w,hw⟩ := (spec i).2 x |>.mp hi
      exact ⟨fun n => Nat.casesOn n (code i) w,i,si,rfl,hw⟩
    · rintro ⟨w,i,si,_,hw⟩
      exact ⟨i,si,((spec i).2 x).mpr ⟨_,hw⟩⟩

variable {k : ℕ}

def number (i : Index k) : ℕ :=
  let r := (ofLex i).1
  Nat.pair (ofLex r).1.val (Nat.pair (ofLex (ofLex r).2).1
    (Nat.pair (ofLex (ofLex r).2).2 (ofLex i).2))

theorem number_injective : Function.Injective (number (k := k)) := by
  intro i j h
  simp only [number,Nat.pair_eq_pair] at h
  exact ofLex.injective (Prod.ext (ofLex.injective (Prod.ext (Fin.ext h.1)
    (ofLex.injective (Prod.ext h.2.1 h.2.2.1)))) h.2.2.2)

/-- The stages below ω² · (ω · k) + 1. -/
abbrev Stage (k : ℕ) := WithTop (Index k)

/-- Run starts and the extra endpoint are even. -/
def OddStage (j : Stage k) : Prop :=
  WithTop.recTopCoe False (fun i => (ofLex i).2 % 2 = 1) j

def Accept (T : Stage k → Moves → Prop) (x : Moves) : Prop :=
  (∀ j, T j x) ∨ ∃ j, OddStage j ∧ ¬ T j x ∧ ∀ l, l < j → T l x

/-- (ω² · (ω · k) + 1)-Π¹₁ with a decreasing presentation. -/
def Difference (k : ℕ) (P : Moves → Prop) : Prop :=
  ∃ T : Stage k → Moves → Prop, (∀ j, Coanalytic (T j)) ∧
    (∀ i j, i ≤ j → ∀ x, T j x → T i x) ∧ ∀ x, P x ↔ Accept T x

theorem accept_at {T : Stage k → Moves → Prop} {x : Moves} {j : Stage k}
    (fail : ¬ T j x) (prior : ∀ l, l < j → T l x) : Accept T x ↔ OddStage j := by
  refine ⟨?_,fun odd => .inr ⟨j,odd,fail,prior⟩⟩
  rintro (all | ⟨i,odd,neg,pre⟩)
  · exact (fail (all j)).elim
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (neg (prior i lt)).elim
  · exact eq ▸ odd
  exact (fail (pre j gt)).elim

/-- A priority scan, allowing a finite delay at the start of each ω-run. -/
def delay (f : Run k → ℕ) (i : Index k) : Index k :=
  toLex ((ofLex i).1, f (ofLex i).1 + (ofLex i).2)

theorem delay_le (f : Run k → ℕ) (i j : Index k) :
    delay f i ≤ delay f j ↔ i ≤ j := by
  rw [Prod.Lex.le_iff,Prod.Lex.le_iff (x := i)]
  simp only [delay,ofLex_toLex]
  apply or_congr_right
  apply and_congr_right
  intro eq
  rw [eq,Nat.add_le_add_iff_left]

/-- Exclude all successes through this stage, also requiring the default at top. -/
def tests (A : Index k → Moves → Prop) (f : Run k → ℕ) (d : Prop)
    (j : Stage k) (x : Moves) : Prop :=
  (j = ⊤ → d) ∧ ¬ ∃ i, (delay f i : Stage k) ≤ j ∧ A i x

variable {A : Index k → Moves → Prop} (f : Run k → ℕ) (d : Prop)

theorem tests_coanalytic (h : ∀ i, Analytic (A i)) (j : Stage k) :
    Coanalytic (tests A f d j) := by
  unfold Coanalytic
  by_cases e : j = ⊤ → d
  · simp only [tests,iff_true_intro e,true_and,not_not]
    exact analytic_union number number_injective (fun i => (delay f i : Stage k) ≤ j) h
  simp only [tests,e,false_and,not_false_eq_true]
  exact analytic_const _

theorem tests_decreasing (i j : Stage k) (le : i ≤ j) (x : Moves)
    (h : tests A f d j x) : tests A f d i x := by
  refine ⟨fun hi => h.1 (le_antisymm le_top (hi ▸ le)),?_⟩
  rintro ⟨l,hl,a⟩
  exact h.2 ⟨l,hl.trans le,a⟩

def LeastHit (A : Index k → Moves → Prop) (x : Moves) (i : Index k) : Prop :=
  A i x ∧ ∀ l, A l x → i ≤ l

theorem least_hit {x : Moves} (h : ∃ i, A i x) : ∃ i, LeastHit A x i := by
  obtain ⟨i,a,m⟩ := (index_wellFounded k).has_min {i | A i x} h
  exact ⟨i,a,fun l b => le_of_not_gt (m l b)⟩

theorem accept_hit {x : Moves} {i : Index k} (a : LeastHit A x i) :
    Accept (tests A f d) x ↔ (ofLex (delay f i)).2 % 2 = 1 := by
  apply accept_at (j := (delay f i : Stage k))
  · exact fun h => h.2 ⟨i,le_rfl,a.1⟩
  intro j lt
  refine ⟨fun eq => (not_lt_of_ge (show (delay f i : Stage k) ≤ j by rw [eq]; exact le_top) lt).elim,?_⟩
  rintro ⟨l,le,b⟩
  have ij : (delay f i : Stage k) ≤ delay f l :=
    WithTop.coe_le_coe.mpr ((delay_le f i l).mpr (a.2 l b))
  exact (not_lt_of_ge (ij.trans le)) lt

theorem accept_miss {x : Moves} (a : ¬ ∃ i, A i x) :
    Accept (tests A f d) x ↔ d := by
  have no (j : Stage k) : ¬ ∃ i, (delay f i : Stage k) ≤ j ∧ A i x :=
    fun ⟨i,_,b⟩ => a ⟨i,b⟩
  refine ⟨?_,fun hd => .inl fun j => ⟨fun _ => hd,no j⟩⟩
  intro win
  by_contra nd
  have fail : ¬ tests A f d ⊤ x := fun h => nd (h.1 rfl)
  exact (accept_at fail (fun j lt => ⟨fun e => (lt.ne e).elim,no j⟩)).mp win

/-- A general sufficient condition for difference membership. -/
theorem difference_of_scan (h : ∀ i, Analytic (A i)) {P : Moves → Prop}
    (hit : ∀ x i, LeastHit A x i → (P x ↔ (ofLex (delay f i)).2 % 2 = 1))
    (miss : ∀ x, (¬ ∃ i, A i x) → (P x ↔ d)) : Difference k P := by
  refine ⟨tests A f d,tests_coanalytic f d h,tests_decreasing f d,fun x => ?_⟩
  by_cases ok : ∃ i, A i x
  · obtain ⟨i,a⟩ := least_hit ok
    exact (hit x i a).trans (accept_hit f d a).symm
  exact (miss x ok).trans (accept_miss f d ok).symm

end Cardinals.FourthMark.DST
