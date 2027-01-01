module
public import Replay.HostLogic
public import Replay.Compiler

@[expose] public section

/-! The compiler only needs a surjection from words onto numbers
assigning zero to the empty word. Least-mark decoding and the prefix
implementation of the tests are separate obligations. -/
set_option autoImplicit false
namespace Replay.Host.Model
open Logic Product.Family
variable {X S : Type} [LinearOrder X] {d : ℕ} (M : Model X S) (decode : S → X)

def meaning (a : Logic.Relation) (xs : List S) : Prop :=
  let w := fun j => xs.getD j M.empty
  let v := fun j => decode (w j)
  match a with
  | .isZero => v 0 = M.ops.base
  | .succ => M.ops.next (v 0) = v 1
  | .plus => M.ops.plus (v 0) (v 1) = v 2
  | .times => M.ops.times (v 0) (v 1) = v 2
  | .power => M.exp (v 0) = v 1
  | .bit => M.digit (v 0) (v 1) = true
  | .eq => v 0 = v 1
  | .lt => v 0 < v 1
  | .mem => M.mem (w 1) (v 0) = true
  | .has => ∃ j, M.mem (w 0) j = true
  | .after => M.mem (w 1) (M.ops.next (v 0)) = true

theorem lowerWith_eval (honto : Function.Surjective decode)
    (f : Two) (ρ σ : ℕ → ℕ) (ns : List X) (ss env : List S)
    (hn : ∀ i, decode (env.getD (ρ i) M.empty) = ns.getD i M.ops.base)
    (hs : ∀ i, env.getD (σ i) M.empty = ss.getD i M.empty) :
    (f.lowerWith ρ σ).eval (M.meaning decode) M.empty env ↔ M.eval f ns ss := by
  induction f generalizing ρ σ ns ss env with
  | isZero | succ | plus | times | power | bit | eq | lt | mem =>
    simp only [Two.lowerWith,Formula.eval,eval,meaning,List.map_cons,List.map_nil,
      List.getD_cons_zero,List.getD_cons_succ,hn,hs]
  | neg p ih => exact not_congr (ih _ _ _ _ _ hn hs)
  | conj p q ih jh => exact and_congr (ih _ _ _ _ _ hn hs) (jh _ _ _ _ _ hn hs)
  | exNum p ih =>
    have aux (v : S) :
        (p.lowerWith (Formula.liftIndex ρ) (Two.bump σ)).eval
          (M.meaning decode) M.empty (v :: env) ↔ M.eval p (decode v :: ns) ss := by
      apply ih
      · intro i
        cases i with
        | zero => rfl
        | succ i => exact hn i
      · exact hs
    rw [Two.lowerWith,Formula.eval,eval]
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨_,(aux v).mp hv⟩
    · rintro ⟨x,hx⟩
      obtain ⟨v,rfl⟩ := honto x
      exact ⟨v,(aux v).mpr hx⟩
  | exSet p ih =>
    rw [Two.lowerWith,Formula.eval,eval]
    apply exists_congr
    intro v
    apply ih
    · exact hn
    · intro i
      cases i with
      | zero => rfl
      | succ i => exact hs i

/-- Interleave the lists of parameters. The two lengths can differ. -/
theorem pack (honto : Function.Surjective decode) (hz : decode M.empty = M.ops.base)
    (ns : List X) (ss : List S) :
    ∃ ps : List S, ∀ i,
      decode (ps.getD (Two.numSlot i) M.empty) = ns.getD i M.ops.base ∧
      ps.getD (Two.setSlot i) M.empty = ss.getD i M.empty := by
  by_cases he : ns = [] ∧ ss = []
  · obtain ⟨rfl,rfl⟩ := he
    exact ⟨[],fun _ => ⟨hz,rfl⟩⟩
  obtain ⟨w,hw⟩ := honto (ns.getD 0 M.ops.base)
  obtain ⟨ps,hp⟩ := pack honto hz ns.tail ss.tail
  refine ⟨w :: ss.getD 0 M.empty :: ps,fun i => ?_⟩
  cases i with
  | zero => exact ⟨hw,rfl⟩
  | succ i =>
    have hn : Two.numSlot (i+1) = Two.numSlot i + 2 := by unfold Two.numSlot; omega
    have hs : Two.setSlot (i+1) = Two.setSlot i + 2 := by unfold Two.setSlot; omega
    rw [hn,hs]
    cases ns <;> cases ss <;> exact hp i
termination_by ns.length + ss.length
decreasing_by cases ns <;> cases ss <;> simp_all; omega

theorem compile_payoff (honto : Function.Surjective decode) (hz : decode M.empty = M.ops.base)
    (f : Two) (hd : f.depth ≤ d) (ns : List X) (ss : List S) :
    ∃ T : TestMatrix, ∃ ps : List S, ∀ x y,
      Alt d true (fun zs => T.eval (M.meaning decode) M.empty (zs ++ x :: y :: ps)) ↔
        M.eval f ns (x :: y :: ss) := by
  obtain ⟨ps,hp⟩ := M.pack decode honto hz ns ss
  refine ⟨f.payoff.compile d,ps,fun x y => ?_⟩
  rw [← Formula.correct _ d (by simpa using hd)]
  apply M.lowerWith_eval decode honto
  · exact fun i => (hp i).1
  · intro i
    match i with
    | 0 | 1 => rfl
    | i+2 => exact (hp i).2

theorem announcement_eval (f : Expr)
    (x y : S) (ps zs : List S) (hz : zs.length = d) :
    (announcement f d).eval (M.meaning decode) M.empty (zs ++ x :: y :: ps) ↔
      ((∃ j, M.mem y j = true) →
        ((M.mem x (M.ops.next (decode y)) = true →
          (f.compile d).eval (M.meaning decode) M.empty (zs ++ x :: y :: ps)) ∧
        (M.mem x (M.ops.next (decode y)) ≠ true →
          (f.neg.compile d).eval (M.meaning decode) M.empty (zs ++ x :: y :: ps)))) := by
  have h0 := Formula.get_shift zs (x :: y :: ps) M.empty 0
  have h1 := Formula.get_shift zs (x :: y :: ps) M.empty 1
  rw [hz,Nat.add_zero] at h0
  rw [hz] at h1
  simp only [announcement,guard_eval,Matrix.eval,meaning,List.map_cons,List.map_nil,
    h0,h1,List.getD_cons_zero,List.getD_cons_succ,ne_eq]

theorem announcement_iff (f : Expr) (hd : f.depth ≤ d)
    (x y : S) (ps : List S) :
    Alt d true (fun zs =>
      (announcement f d).eval (M.meaning decode) M.empty (zs ++ x :: y :: ps)) ↔
      ((∃ j, M.mem y j = true) →
        (M.mem x (M.ops.next (decode y)) = true ↔
          f.eval (M.meaning decode) M.empty (x :: y :: ps))) := by
  let _ : Nonempty S := ⟨M.empty⟩
  by_cases hy : ∃ j, M.mem y j = true
  · by_cases hx : M.mem x (M.ops.next (decode y)) = true
    · simp only [hy,hx,true_implies,true_iff]
      rw [Formula.correct f d hd]
      apply alt_congr
      intro zs hz
      simpa only [hy,hx,true_implies,not_true,false_implies,and_true,ne_eq] using
        M.announcement_eval decode f x y ps zs hz
    · simp only [hy,hx,Bool.false_eq_true,true_implies,false_iff]
      change _ ↔ f.neg.eval (M.meaning decode) M.empty (x :: y :: ps)
      rw [Formula.correct f.neg d hd]
      apply alt_congr
      intro zs hz
      simpa only [hy,hx,Bool.false_eq_true,true_implies,not_false_eq_true,false_implies,true_and,ne_eq] using
        M.announcement_eval decode f x y ps zs hz
  · refine Iff.trans (b := Alt d true (fun _ : List S => True)) ?_ ?_
    · apply alt_congr
      intro zs hz
      simp [M.announcement_eval decode f x y ps zs hz,hy]
    · simp [alt_const,hy]

/-- The marked question names a number through the decoder. No extra
quantified track is charged for testing either answer polarity. -/
theorem compile_announcement (honto : Function.Surjective decode)
    (hz : decode M.empty = M.ops.base) (f : Two) (hd : f.depth ≤ d)
    (ns : List X) (ss : List S) :
    ∃ T : TestMatrix, ∃ ps : List S, ∀ x y,
      Alt d true (fun zs => T.eval (M.meaning decode) M.empty (zs ++ x :: y :: ps)) ↔
        ((∃ j, M.mem y j = true) →
          (M.mem x (M.ops.next (decode y)) = true ↔ M.eval f (decode y :: ns) ss)) := by
  obtain ⟨ps,hp⟩ := M.pack decode honto hz ns ss
  let g := f.unary.pull Nat.succ
  have hg : g.depth ≤ d := by simpa [g] using hd
  refine ⟨announcement g d,ps,fun x y => ?_⟩
  rw [M.announcement_iff decode g hg]
  have he : g.eval (M.meaning decode) M.empty (x :: y :: ps) ↔ M.eval f (decode y :: ns) ss := by
    refine (Formula.pull_eval f.unary Nat.succ (M.meaning decode) M.empty
      (y :: ps) (x :: y :: ps) (fun _ => rfl)).trans ?_
    apply M.lowerWith_eval decode honto
    · intro i
      cases i with
      | zero => rfl
      | succ i => exact (hp i).1
    · exact fun i => (hp i).2
  rw [he]

end Replay.Host.Model
