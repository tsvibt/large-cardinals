module
public import Replay.HostLogic

@[expose] public section

/-! Evaluate the schemata of the relational presentation independently
of the construction of the number and set domains. -/
set_option autoImplicit false
namespace Replay.Host.Model
open Logic Product.Family
variable {X S : Type} [LinearOrder X] (M : Model X S)

/-- Local arithmetic requirements on the interpretation. Induction
and comprehension are proved separately. -/
structure Basic : Prop where
  succ_ne_zero : ∀ x, M.ops.next x ≠ M.ops.base
  succ_inj : Function.Injective M.ops.next
  pred : ∀ x, x ≠ M.ops.base → ∃ y, M.ops.next y = x
  add_zero : ∀ x, M.ops.plus x M.ops.base = x
  add_next : ∀ x y, M.ops.plus x (M.ops.next y) = M.ops.next (M.ops.plus x y)
  mul_zero : ∀ x, M.ops.times x M.ops.base = M.ops.base
  mul_next : ∀ x y, M.ops.times x (M.ops.next y) = M.ops.plus (M.ops.times x y) x
  least : ∀ x, M.ops.base ≤ x
  next_le : ∀ x y, M.ops.next x ≤ y ↔ x < y
  exp_zero : M.exp M.ops.base = M.ops.next M.ops.base
  exp_next : ∀ x, M.exp (M.ops.next x) = M.ops.plus (M.exp x) (M.exp x)
  parity : ∀ x, M.digit (M.ops.plus x x) M.ops.base = false ∧
    M.digit (M.ops.next (M.ops.plus x x)) M.ops.base = true
  shift : ∀ x i, M.digit (M.ops.plus x x) (M.ops.next i) = M.digit x i ∧
    M.digit (M.ops.next (M.ops.plus x x)) (M.ops.next i) = M.digit x i

open Logic.Two (rename imp both allNum allSet comp base step induct graphs allN robinson order
  binary BinaryLaws)

theorem rename_eval (p : Two) (ρ σ : ℕ → ℕ)
    (nums nums' : List X) (sets sets' : List S)
    (hn : ∀ i, nums'.getD (ρ i) (M.ops.base) = nums.getD i (M.ops.base))
    (hs : ∀ i, sets'.getD (σ i) (M.empty) = sets.getD i (M.empty)) :
    M.eval (p.rename ρ σ) nums' sets' ↔ M.eval p nums sets := by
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

variable (h : M.Basic) (f : Two) (nums : List X) (sets : List S)

theorem imp_eval (p q : Two) :
    M.eval (p.imp q) nums sets ↔ (M.eval p nums sets → M.eval q nums sets) := by
  simp only [imp, eval, not_and, not_not]

theorem both_eval (p q : Two) :
    M.eval (p.both q) nums sets ↔ (M.eval p nums sets ↔ M.eval q nums sets) := by
  simp only [both, eval, imp_eval, iff_iff_implies_and_implies]

theorem allNum_eval (p : Two) :
    M.eval p.allNum nums sets ↔ ∀ t, M.eval p (t :: nums) sets := by
  simp only [allNum, eval, not_exists, not_not]

theorem allSet_eval (p : Two) :
    M.eval p.allSet nums sets ↔ ∀ w, M.eval p nums (w :: sets) := by
  simp only [allSet, eval, not_exists, not_not]

theorem comp_eval :
    M.eval f.comp nums sets ↔
      ∃ w : S, ∀ t, M.mem w t = true ↔ M.eval f (t :: nums) sets := by
  simp only [comp, eval, allNum_eval, both_eval, List.getD_cons_zero]
  apply exists_congr
  intro w
  apply forall_congr'
  intro t
  exact iff_congr Iff.rfl (M.rename_eval f id Nat.succ _ _ _ _ (fun _ => rfl) (fun _ => rfl))

theorem base_eval :
    M.eval f.base nums sets ↔ M.eval f (M.ops.base :: nums) sets := by
  simp [base, eval]

theorem step_eval :
    M.eval f.step nums sets ↔
      ∀ t, M.eval f (t :: nums) sets → M.eval f (M.ops.next t :: nums) sets := by
  simp only [step, allNum_eval, imp_eval, eval, List.getD_cons_succ, List.getD_cons_zero]
  apply forall_congr'
  intro t
  have he (s : X) :
      M.eval (f.rename (Formula.liftIndex Nat.succ) id) (s :: t :: nums) sets ↔
        M.eval f (s :: nums) sets := by
    apply rename_eval
    · intro i
      cases i <;> rfl
    · exact fun _ => rfl
  simp [he]

theorem induct_eval :
    M.eval f.induct nums sets ↔
      (M.eval f (M.ops.base :: nums) sets →
       (∀ t, M.eval f (t :: nums) sets → M.eval f (M.ops.next t :: nums) sets) →
       ∀ t, M.eval f (t :: nums) sets) := by
  simp only [induct, imp_eval, base_eval, step_eval, allNum_eval]

theorem graphs_eval : M.eval graphs nums sets := by
  simp only [graphs, allN, allNum_eval, imp_eval, eval, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨⟨⟨_, rfl⟩, fun _ _ hx hy => hx.trans hy.symm⟩, ?_, ?_, ?_⟩
  · exact ⟨fun _ => ⟨_, rfl⟩, fun _ _ _ hx hy => hx.symm.trans hy⟩
  · exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ hx hy => hx.symm.trans hy⟩
  · exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ hx hy => hx.symm.trans hy⟩

include h in
theorem robinson_eval : M.eval robinson nums sets := by
  refine And.intro (M.graphs_eval nums sets) ?_
  simp only [allN, allNum_eval, imp_eval, eval, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x _ rfl
    exact h.succ_ne_zero x
  · exact fun _ _ _ hx hy => h.succ_inj (hx.trans hy.symm)
  · exact fun x hx => h.pred x hx
  · rintro x _ rfl
    exact h.add_zero x
  · rintro x y _ _ _ rfl rfl rfl
    exact h.add_next x y
  · rintro x _ rfl
    exact h.mul_zero x
  · rintro x y _ _ _ rfl rfl rfl
    exact h.mul_next x y

include h in
theorem order_eval : M.eval order nums sets := by
  simp only [order, allN, allNum_eval, both_eval, imp_eval, eval,
    List.getD_cons_succ, List.getD_cons_zero]
  constructor
  · rintro x _ rfl
    exact not_lt_of_ge (show M.ops.base ≤ x from h.least _)
  · rintro x y _ rfl
    rw [← not_le, h.next_le, not_lt]
    exact ⟨fun hxy hyx => le_antisymm hxy (le_of_not_gt hyx),
      fun he => le_of_not_gt fun hyx => (ne_of_lt hyx) (he (not_lt_of_ge hyx.le)).symm⟩

theorem binary_eval_iff :
    M.eval binary nums sets ↔
      BinaryLaws (M.ops.base) (M.ops.next) (M.ops.plus)
        (fun x y => M.exp x = y) (fun x i => M.digit x i = true) := by
  simp only [binary, allN, allNum_eval, both_eval, imp_eval, eval,
    List.getD_cons_succ, List.getD_cons_zero]
  constructor
  · rintro ⟨hg,hz,hd,hp,hs⟩
    exact ⟨hg,hz _ _ rfl rfl,fun x y e => hd x _ y _ rfl e rfl,
      fun x => hp x _ _ _ rfl rfl rfl,fun x i => hs x _ _ i _ rfl rfl rfl⟩
  · rintro ⟨hg,hz,hd,hp,hs⟩
    refine ⟨hg,?_,?_,?_,?_⟩
    · rintro _ _ rfl rfl
      exact hz
    · rintro x _ y _ rfl he rfl
      exact hd x y he
    · rintro x _ _ _ rfl rfl rfl
      exact hp x
    · rintro x _ _ i _ rfl rfl rfl
      exact hs x i

include h in
theorem binary_eval : M.eval binary nums sets := by
  apply (M.binary_eval_iff nums sets).mpr
  refine ⟨⟨fun _ => ⟨_,rfl⟩,fun _ _ _ hx hy => hx.symm.trans hy⟩,h.exp_zero,?_,?_,?_⟩
  · rintro x _ rfl
    exact h.exp_next x
  · intro x
    simp only [(h.parity x).1,(h.parity x).2,Bool.false_eq_true,not_false_eq_true,and_self]
  · intro x i
    simp only [(h.shift x i).1,(h.shift x i).2]
    exact ⟨trivial,trivial⟩

/-- Conversely, satisfaction of the three arithmetic sentences suffices
for the laws that descend to initial segments. -/
theorem basic_of_axioms (ha : M.eval robinson [] []) (ho : M.eval order [] [])
    (hb : M.eval binary [] []) : M.Basic := by
  have ar := ha.2
  simp only [allN, allNum_eval, imp_eval, eval, List.getD_cons_succ, List.getD_cons_zero] at ar
  simp only [order, allN, allNum_eval, both_eval, imp_eval, eval,
    List.getD_cons_succ, List.getD_cons_zero] at ho
  obtain ⟨a,b,c,d,e,g,i⟩ := ar
  obtain ⟨_,hz,hd,hp,hs⟩ := (M.binary_eval_iff [] []).mp hb
  refine ⟨fun x => a x _ rfl,?_,c,fun x => d x _ rfl,?_,fun x => g x _ rfl,?_,
    fun x => le_of_not_gt (ho.1 x _ rfl),?_,hz,fun x => hd x _ rfl,?_,?_⟩
  · exact fun x y hxy => b x y _ hxy rfl
  · exact fun x y => e x y _ _ _ rfl rfl rfl
  · exact fun x y => i x y _ _ _ rfl rfl rfl
  · intro x y
    rw [← not_lt,ho.2 y x _ rfl]
    constructor
    · intro hxy
      by_contra hy
      exact hxy fun hx => le_antisymm (le_of_not_gt hy) (le_of_not_gt hx)
    · exact fun hxy hEq => (ne_of_lt hxy) (hEq (not_lt_of_ge hxy.le)).symm
  · exact fun x => ⟨Bool.eq_false_iff.mpr (hp x).1,(hp x).2⟩
  · exact fun x j => ⟨Bool.eq_iff_iff.mpr (hs x j).1,Bool.eq_iff_iff.mpr (hs x j).2⟩

open Logic.Two (bound span address lengthTest follows sideTest scored winner det)

theorem bound_eval (i j : ℕ) :
    M.eval (bound i j) nums sets ↔ M.exp (nums.getD i (M.ops.base)) ≤
      nums.getD j (M.ops.base) := by
  simp [bound,eval]

theorem span_eval (k r : X) :
    M.eval span (k :: r :: nums) sets ↔
      M.exp k ≤ r ∧ r < M.exp (M.ops.next k) := by
  simp only [span,eval,bound_eval,List.getD_cons_zero,List.getD_cons_succ,not_le,
    exists_eq_left']

theorem address_eval (b : Bool) (r j : X) (y x : S) :
    M.eval (address b) (r :: j :: nums) (y :: x :: sets) ↔ M.Addressed b x j r := by
  have test (k : X) :
      M.eval (lengthTest b) (k :: r :: j :: nums) (y :: x :: sets) ↔
        (if b then j else M.ops.next j) = k := by
    cases b <;> rfl
  simp only [Two.address,eval,test,span_eval,allNum_eval,imp_eval,both_eval,
    List.getD_cons_zero,List.getD_cons_succ,exists_eq_left',and_assoc,← Bool.eq_iff_iff]
  rfl

theorem follows_eval (b : Bool) (c x y : S) (he : M.mem c M.ops.base = b) :
    M.eval (follows b) nums (y :: x :: c :: sets) ↔ M.Reads b c x y := by
  simp only [follows,allNum_eval,eval,address_eval,both_eval,List.getD_cons_zero,
    List.getD_cons_succ,← Bool.eq_iff_iff,Reads,he,true_and]

theorem sideTest_eval (b : Bool) (c : S) :
    M.eval (sideTest b) nums (c :: sets) ↔ M.mem c M.ops.base = b := by
  cases b <;> simp [sideTest,eval]

theorem scored_eval (b : Bool) (c x y : S) :
    M.eval (f.scored b) nums (y :: x :: c :: sets) ↔
      ((if b then M.eval f nums (y :: x :: sets) else M.eval f nums (x :: y :: sets)) ↔ b = true) := by
  cases b <;> simp only [scored,Bool.false_eq_true,↓reduceIte,iff_true,iff_false,
    eval]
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

theorem winner_eval (b : Bool) :
    M.eval (f.winner b) nums sets ↔ ∃ c, M.TapeWins (fun x y => M.eval f nums (x :: y :: sets)) b c := by
  simp only [winner,eval,sideTest_eval,allSet_eval,imp_eval,scored_eval,TapeWins]
  apply exists_congr
  intro c
  apply and_congr_right
  intro he
  simp only [M.follows_eval nums sets b c _ _ he]

theorem det_eval :
    M.eval f.det nums sets ↔ M.Determined (fun x y => M.eval f nums (x :: y :: sets)) := by
  simp only [det,both_eval,eval,winner_eval,Determined]
  constructor
  · intro e
    by_cases ht : ∃ c, M.TapeWins (fun x y => M.eval f nums (x :: y :: sets)) true c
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

/-- The same structure realizes every axiom instance of this fragment. -/
theorem valid (laws : M.Basic) {d : ℕ}
    (instances : ∀ g : Two, g.depth ≤ d → ∀ ns ss,
      M.eval g.comp ns ss ∧ M.eval g.induct ns ss ∧ M.eval g.det ns ss) :
    ∀ p, TheoryAt d p → ∀ ns ss, M.eval p ns ss := by
  rintro _ ⟨s,hs,rfl⟩ ns ss
  cases s with
  | arithmetic => exact M.robinson_eval laws ns ss
  | order => exact M.order_eval laws ns ss
  | binary => exact M.binary_eval laws ns ss
  | comprehension g => exact (instances g hs ns ss).1
  | induction g => exact (instances g hs ns ss).2.1
  | determinacy g => exact (instances g hs ns ss).2.2

end Replay.Host.Model
