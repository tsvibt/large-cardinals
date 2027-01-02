module
public import ReplaySteel.OmegaSyntax

@[expose] public section
/-! Syntactic scope, independent of evaluation or existence of a model. -/
open Replay.Refutation.Hilbert Replay.Host Replay.Host.Arith
namespace ReplaySteel.Interpret
open W

variable {o n x y z : ℕ} {v : ℕ → ℕ}

private theorem pair_scope (hx : x < n) (hy : y < n) (hz : z < n) :
    (pair x y z n).inScope n = true := by
  simp [W.pair,unordered,exP,allP,conj,iffP,W.disj,mem,eqv,Sets.ex,Sets.orF,
    Sets.negF,Form.andF,Form.iffF,Form.inScope]; omega

private theorem app_scope (hx : x < n) (hy : y < n) (hz : z < n) :
    (app x y z n).inScope n = true := by
  simp (disch := omega) [app,exP,conj,mem,Sets.ex,Sets.negF,Form.andF,Form.inScope,pair_scope]
  omega

private theorem function_scope (hx : x < n) (ho : o < n) :
    (funTo x o o n).inScope n = true := by
  simp (disch := omega) [funTo,funOn,exP,allP,conj,imp,mem,eqv,Sets.ex,Sets.negF,
    Form.andF,Form.inScope,pair_scope,app_scope]; omega

private theorem succ_scope (hx : x < n) (hy : y < n) :
    (successor x y n).inScope n = true := by
  simp [successor,allP,iffP,W.disj,mem,eqv,Sets.orF,Sets.negF,Form.andF,Form.iffF,Form.inScope]
  omega

private theorem iter_scope {step : ℕ → ℕ → Pred}
    (ho : o < n) (hx : x < n) (hy : y < n) (hz : z < n)
    (h : ∀ m u v, n ≤ m → u < m → v < m → (step u v m).inScope m = true) :
    (iterateP o x y z step n).inScope n = true := by
  simp (disch := omega) [iterateP,steps,zero,exP,allP,conj,imp,neg,mem,Sets.ex,Sets.negF,
    Form.andF,Form.inScope,function_scope,app_scope,succ_scope,h]; omega

theorem sum_scope (ho : o < n) (hx : x < n) (hy : y < n) (hz : z < n) :
    (sumP o x y z n).inScope n = true :=
  iter_scope ho hx hy hz fun _ _ _ _ hu hv => succ_scope hu hv

theorem product_scope (ho : o < n) (hx : x < n) (hy : y < n) (hz : z < n) :
    (productP o x y z n).inScope n = true := by
  have e : (iterateP o n y z (fun u w => sumP o u x w) (n+1)).inScope (n+1) = true :=
    iter_scope (by omega) (by omega) (by omega) (by omega)
      fun _ _ _ _ hu hw => sum_scope (by omega) hu (by omega) hw
  simp [productP,exP,conj,zero,allP,neg,mem,Sets.ex,Sets.negF,Form.andF,Form.inScope,e]
  omega

private theorem two_scope {p q : ℕ → Pred} {r : ℕ → ℕ → Pred}
    (hp : (p n (n+2)).inScope (n+2) = true) (hq : (q (n+1) (n+2)).inScope (n+2) = true)
    (hr : (r n (n+1) (n+2)).inScope (n+2) = true) :
    (two p q r n).inScope n = true := by
  simp [two,exP,conj,Sets.ex,Sets.negF,Form.andF,Form.inScope,hp,hq,hr]

theorem value_scope (t : Tm Empty) (ho : o < n) (hz : z < n)
    (h : ∀ i, i < t.arity → v i < n) : (value o v t z n).inScope n = true := by
  induction t generalizing n z with
  | var i => simp [value,eqv,Form.inScope,hz,h i (Nat.lt_succ_self _)]
  | zero => simp [value,zero,allP,neg,mem,Sets.negF,Form.inScope]; omega
  | param e => exact e.elim
  | power | dec | key => rfl
  | next a ih =>
    have e := ih (Nat.lt_succ_of_lt ho) (Nat.lt_succ_self n)
      (fun i hi => Nat.lt_succ_of_lt (h i hi))
    simp (disch := omega) [value,exP,conj,Sets.ex,Sets.negF,Form.andF,Form.inScope,e,succ_scope]
  | add a b ih jh | mul a b ih jh =>
    simp only [Tm.arity] at h
    rw [value]
    apply two_scope
    · exact ih (by omega) (by omega) fun i hi => by have := h i (by omega); omega
    · exact jh (by omega) (by omega) fun i hi => by have := h i (by omega); omega
    simp (disch := omega) only [sum_scope,product_scope]

theorem formula_scope (p : Fm Empty) (ho : o < n)
    (h : ∀ i, i < p.arity → v i < n) : (formula o v p n).inScope n = true := by
  induction p generalizing n v with
  | bit | same => rfl
  | lt a b | eq a b =>
    simp only [Fm.arity] at h
    rw [formula]
    apply two_scope
    · exact value_scope _ (by omega) (by omega) fun i hi => by have := h i (by omega); omega
    · exact value_scope _ (by omega) (by omega) fun i hi => by have := h i (by omega); omega
    simp [mem,eqv,Form.inScope]
  | neg p ih => simp [formula,neg,Sets.negF,Form.inScope,ih ho h]
  | conj p q ih jh | imp p q ih jh =>
    simp only [Fm.arity] at h
    have a := ih (v := v) ho fun i hi => h i (by omega)
    have b := jh (v := v) ho fun i hi => h i (by omega)
    simp [formula,conj,imp,Form.andF,Form.inScope,a,b]
  | all p ih | ex p ih =>
    simp only [Fm.arity] at h
    have e := ih (v := push n v) (Nat.lt_succ_of_lt ho) (by
      intro i hi
      cases i with
      | zero => exact Nat.lt_succ_self _
      | succ i => exact Nat.lt_succ_of_lt (h i (by omega)))
    simp [formula,allP,exP,imp,conj,mem,Sets.ex,Sets.negF,Form.andF,Form.inScope,e]
    omega

theorem sentence_scope {p : Fm Empty} (hc : p.arity = 0) :
    (sentence p).inScope 0 = true := by
  have e := formula_scope p (v := id) (Nat.lt_succ_self 0) (by intro i hi; omega)
  have w : (omega 0 1).inScope 1 = true := by decide +kernel
  simp [sentence,exP,conj,Sets.ex,Sets.negF,Form.andF,Form.inScope,e,w]

theorem feedback_scope : feedback.inScope 0 = true := sentence_scope PA.feedback_closed.2

theorem feedback_closed (i : ℕ) : Fol.Fresh i feedback :=
  Form.fresh_of_inScope feedback_scope (Nat.zero_le _)

end ReplaySteel.Interpret
