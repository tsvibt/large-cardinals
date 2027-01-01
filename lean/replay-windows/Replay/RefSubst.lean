module
public import Replay.Bounded

@[expose] public section

/-! Simultaneous bounded substitutions. A finite substitution also
specifies the default value of every unused variable, namely zero. -/
set_option autoImplicit false
namespace Replay.Refutation
open Product.Family

def up : ArTerm → ArTerm
  | .var i => .var (i+1)
  | .zero => .zero
  | .succ t => .succ (up t)
  | .add t u => .add (up t) (up u)
  | .mul t u => .mul (up t) (up u)

def substTerm (ts : List ArTerm) : ArTerm → ArTerm
  | .var i => ts.getD i .zero
  | .zero => .zero
  | .succ t => .succ (substTerm ts t)
  | .add t u => .add (substTerm ts t) (substTerm ts u)
  | .mul t u => .mul (substTerm ts t) (substTerm ts u)

def put (ts : List ArTerm) : ArForm → ArForm
  | .eq t u => .eq (substTerm ts t) (substTerm ts u)
  | .le t u => .le (substTerm ts t) (substTerm ts u)
  | .neg p => .neg (put ts p)
  | .conj p q => .conj (put ts p) (put ts q)
  | .bex t p => .bex (substTerm ts t) (put (.var 0 :: ts.map up) p)

variable {X : Type} (o : Operations X) (vs : List X)

@[simp] theorem up_eval (t : ArTerm) (x : X) :
    (up t).eval o (x :: vs) = t.eval o vs := by
  induction t <;> simp_all [up,ArTerm.eval]

@[simp] theorem subst_eval (ts : List ArTerm) (t : ArTerm) :
    (substTerm ts t).eval o vs = t.eval o (ts.map (fun z => z.eval o vs)) := by
  induction t with
  | var i =>
    simp only [substTerm,ArTerm.eval,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases ts[i]? <;> rfl
  | zero => rfl
  | succ t ih => exact congrArg o.next ih
  | add t u ih jh => exact congrArg₂ o.plus ih jh
  | mul t u ih jh => exact congrArg₂ o.times ih jh

@[simp] theorem put_sat [LE X] (ts : List ArTerm) (p : ArForm) :
    (put ts p).sat o vs ↔ p.sat o (ts.map (fun t => t.eval o vs)) := by
  induction p generalizing vs ts with
  | eq t u | le t u => simp only [put,ArForm.sat,subst_eval]
  | neg p ih => exact not_congr (ih _ _)
  | conj p q ih jh => exact and_congr (ih _ _) (jh _ _)
  | bex t p ih =>
    simp only [put,ArForm.sat,subst_eval,ih,List.map_cons,List.map_map,
      Function.comp_def,up_eval,ArTerm.eval,List.getD_cons_zero]

end Replay.Refutation
