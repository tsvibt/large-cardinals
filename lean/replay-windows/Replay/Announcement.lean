module
public import Replay.Compiler
public import Replay.TwoSorted

@[expose] public section

/-! Compilation of announcement payoffs. Both possible answer polarities
reuse the same alternating tracks. No extra quantifier is charged for
reading a question, returning the answer, or testing either guard. -/
set_option autoImplicit false
namespace Replay.Product.Family
open Upper Logic
noncomputable section
variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

def guard (p q : TestMatrix) : TestMatrix := .neg (.conj p (.neg q))

theorem guard_eval (p q : TestMatrix) {W : Type} (D : Logic.Relation → List W → Prop)
    (w : W) (env : List W) :
    (guard p q).eval D w env ↔ (p.eval D w env → q.eval D w env) := by
  simp only [guard,Matrix.eval,not_and,not_not]

/-- Both guards live on the two public tracks, after the d quantified ones. -/
def announcement (f : Expr) (d : ℕ) : TestMatrix :=
  let reply : TestMatrix := .atom .after [d+1,d]
  guard (.atom .has [d+1])
    (.conj (guard reply (f.compile d)) (guard (.neg reply) (f.neg.compile d)))

theorem announcement_eval (h : Arithmetic G) (hc : G.Cut I) (f : Expr)
    (x y : Domain I) (ps zs : List (Domain I)) (hz : zs.length = d) :
    (announcement f d).eval (meaning h hc) (silent I) (zs ++ x :: y :: ps) ↔
      ((∃ j, y.val j = true) →
        ((x.val (nextTime h.toRich hc (decode h.toRich hc y)) = true →
          (f.compile d).eval (meaning h hc) (silent I) (zs ++ x :: y :: ps)) ∧
        (x.val (nextTime h.toRich hc (decode h.toRich hc y)) ≠ true →
          (f.neg.compile d).eval (meaning h hc) (silent I) (zs ++ x :: y :: ps)))) := by
  have h0 := Formula.get_shift zs (x :: y :: ps) (silent I) 0
  have h1 := Formula.get_shift zs (x :: y :: ps) (silent I) 1
  rw [hz,Nat.add_zero] at h0
  rw [hz] at h1
  simp only [announcement,guard_eval,Matrix.eval,meaning,List.map_cons,List.map_nil,
    h0,h1,List.getD_cons_zero,List.getD_cons_succ,ne_eq]

theorem announcement_iff (h : Arithmetic G) (hc : G.Cut I) (f : Expr) (hd : f.depth ≤ d)
    (x y : Domain I) (ps : List (Domain I)) :
    Alt d true (fun zs =>
      (announcement f d).eval (meaning h hc) (silent I) (zs ++ x :: y :: ps)) ↔
      ((∃ j, y.val j = true) →
        (x.val (nextTime h.toRich hc (decode h.toRich hc y)) = true ↔
          f.eval (meaning h hc) (silent I) (x :: y :: ps))) := by
  let _ : Nonempty (Domain I) := ⟨silent I⟩
  by_cases hy : ∃ j, y.val j = true
  · by_cases hx : x.val (nextTime h.toRich hc (decode h.toRich hc y)) = true
    · simp only [hy,hx,true_implies,true_iff]
      rw [Formula.correct f d hd]
      apply alt_congr
      intro zs hz
      simpa only [hy,hx,true_implies,not_true,false_implies,and_true,ne_eq] using
        announcement_eval h hc f x y ps zs hz
    · simp only [hy,hx,Bool.false_eq_true,true_implies,false_iff]
      change _ ↔ f.neg.eval (meaning h hc) (silent I) (x :: y :: ps)
      rw [Formula.correct f.neg d hd]
      apply alt_congr
      intro zs hz
      simpa only [hy,hx,Bool.false_eq_true,true_implies,not_false_eq_true,false_implies,true_and,ne_eq] using
        announcement_eval h hc f x y ps zs hz
  · refine Iff.trans (b := Alt d true (fun _ : List (Domain I) => True)) ?_ ?_
    · apply alt_congr
      intro zs hz
      simp [announcement_eval h hc f x y ps zs hz,hy]
    · simp [alt_const,hy]

/-- A word used as a number need not be a singleton. All trailing marks
are irrelevant. Shift the ordinary free variable slots to skip A's track. -/
theorem as_question (f : Two) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets : List (Domain I)) (x y : Domain I) :
    (f.unary.pull Nat.succ).eval (meaning h hc) (silent I) (x :: y :: Two.pack I nums sets) ↔
      f.eval h hc (decode h.toRich hc y :: nums) sets := by
  refine (Formula.pull_eval f.unary Nat.succ (meaning h hc) (silent I) (y :: Two.pack I nums sets) (x :: y :: Two.pack I nums sets) (fun _ => rfl)).trans ?_
  apply Two.lowerWith_eval
  · intro i
    cases i with
    | zero => rfl
    | succ i => exact (Two.pack_eval h hc nums sets i).1
  · exact fun i => (Two.pack_eval h hc nums sets i).2

theorem compile_announcement (h : Arithmetic G) (hc : G.Cut I) (ht : HasTables G)
    (f : Two) (hd : f.depth ≤ d) (nums : List (Subtype I)) (sets : List (Domain I)) :
    Compiles h.toRich hc (fun j => f.eval h hc (j :: nums) sets) := by
  let g := f.unary.pull Nat.succ
  have hg : g.depth ≤ d := by simpa [g] using hd
  obtain ⟨p,hp⟩ := compiled_matrix h hc ht (announcement g d) (Two.pack I nums sets)
  refine ⟨p,fun x y => ?_⟩
  rw [announce_iff]
  refine (alt_congr (hp x y)).trans ((announcement_iff h hc g hg x y _).trans ?_)
  unfold g
  rw [as_question]

end
end Replay.Product.Family
