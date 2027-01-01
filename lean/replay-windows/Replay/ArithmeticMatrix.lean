module
public import Replay.Syntax
public import Replay.Bounded

@[expose] public section

/-! Compile bounded arithmetic with a finite list of substituted terms.
The list fixes exactly the visible variables. In particular all larger
indices denote zero, independently of the ambient valuation. -/
set_option autoImplicit false
namespace Replay.Host.Arith
open Product.Family
variable {P X : Type} [LinearOrder X] {R : Probe X}

def arTerm (ts : List (Tm P)) : ArTerm → Tm P
  | .var i => ts.getD i .zero
  | .zero => .zero
  | .succ t => .next (arTerm ts t)
  | .add s t => .add (arTerm ts s) (arTerm ts t)
  | .mul s t => .mul (arTerm ts s) (arTerm ts t)

/-- Under an existential binder, index zero names the witness.
Both the bound and the previous substitutions move up one level. -/
def arForm (ts : List (Tm P)) : ArForm → Fm P
  | .eq s t => .eq (arTerm ts s) (arTerm ts t)
  | .le s t => .neg (.lt (arTerm ts t) (arTerm ts s))
  | .neg φ => .neg (arForm ts φ)
  | .conj φ ψ => .conj (arForm ts φ) (arForm ts ψ)
  | .bex t φ => .ex (.conj (.neg (.lt (arTerm ts t).up (.var 0)))
      (arForm (.var 0 :: ts.map Tm.up) φ))

theorem eval_arTerm (B : Binary R) (c : P → X) (ρ : ℕ → X) (ts : List (Tm P)) (t : ArTerm) :
    Tm.eval B c ρ (arTerm ts t) = t.eval R.ops (ts.map (Tm.eval B c ρ)) := by
  induction t with
  | var i => exact (getD_map (Tm.eval B c ρ) ts i .zero).symm
  | zero => rfl
  | succ t ih => exact congrArg R.ops.next ih
  | add s t ih jh => exact congrArg₂ R.ops.plus ih jh
  | mul s t ih jh => exact congrArg₂ R.ops.times ih jh

theorem eval_arForm (B : Binary R) (c : P → X) (ρ : ℕ → X) (ts : List (Tm P)) (φ : ArForm) :
    Fm.eval B c ρ (arForm ts φ) ↔ φ.sat R.ops (ts.map (Tm.eval B c ρ)) := by
  induction φ generalizing ρ ts with
  | eq s t | le s t => simp only [arForm,Fm.eval,eval_arTerm,ArForm.sat,not_lt]
  | neg φ ih => exact not_congr (ih ρ ts)
  | conj φ ψ ih jh => exact and_congr (ih ρ ts) (jh ρ ts)
  | bex t φ ih =>
    simp only [arForm,Fm.eval,ArForm.sat,ih,Tm.eval_up,eval_arTerm,Tm.eval,
      List.map_cons,List.map_map,Function.comp_def,push,not_lt]

theorem eval_params (B : Binary R) (c : P → X) (ρ : ℕ → X) (ps : List P) (φ : ArForm) :
    Fm.eval B c ρ (arForm (ps.map Tm.param) φ) ↔ φ.sat R.ops (ps.map c) := by
  rw [eval_arForm,List.map_map]
  rfl

/-- The closed arithmetic sentence with matrix φ, witness at index zero
and input at index one. -/
def total (φ : ArForm) : Fm Empty := .all (.ex (arForm [.var 0,.var 1] φ))

theorem eval_total (B : Binary R) (ρ : ℕ → X) (φ : ArForm) :
    Fm.eval B Empty.elim ρ (total φ) ↔ ∀ a : X, ∃ b : X, φ.sat R.ops [b,a] := by
  simp only [total,Fm.eval,eval_arForm,List.map_cons,List.map_nil,Tm.eval]
  rfl

end Replay.Host.Arith
