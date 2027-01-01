module
public import Replay.GroundRules

@[expose] public section

/-! Interpreting the ground proof rules. The induction assumption is
restricted to formulas of the displayed arithmetic language. Naming
a failed step allows us to use just one propositional instance of the
step premise for each conclusion. -/
set_option autoImplicit false
namespace Replay.Host.Ground
open Arith

variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (a : X)

def valuation : Atom → Prop
  | .le x y => G.eval B a x ≤ G.eval B a y
  | .bit w i => R.digit (G.eval B a w) (G.eval B a i) = true
  | .sat p xs => Fm.eval B Empty.elim (env B a xs) p

theorem env_cons (x : G) (xs : List G) :
    env B a (x :: xs) = push (G.eval B a x) (env B a xs) := by
  funext i
  cases i <;> rfl

theorem eval_subst (xs : List G) (t : Tm Empty) :
    G.eval B a (subst xs t) = Tm.eval B Empty.elim (env B a xs) t := by
  induction t with
  | var i => simpa only [G.eval_zero,subst,Tm.eval,env] using (getD_map (G.eval B a) xs i .zero).symm
  | param p => exact p.elim
  | _ => simp_all [subst,Tm.eval]

theorem valuation_eqv (x y : G) :
    (eqv x y).eval (valuation B a) ↔ G.eval B a x = G.eval B a y :=
  le_antisymm_iff.symm

theorem valuation_readBit (b : Bool) (w i : G) :
    (readBit b w i).eval (valuation B a) ↔ R.digit (G.eval B a w) (G.eval B a i) = b := by
  cases b
  · exact iff_of_eq (Bool.not_eq_true _)
  · exact Iff.rfl

theorem valid_valuation
    (ind : ∀ (p : Fm Empty) (ρ : ℕ → X),
      Fm.eval B Empty.elim (push R.ops.base ρ) p →
      (∀ x, Fm.eval B Empty.elim (push x ρ) p →
        Fm.eval B Empty.elim (push (R.ops.next x) ρ) p) →
      ∀ x, Fm.eval B Empty.elim (push x ρ) p) :
    Valid (valuation B a) := by
  intro f rule
  cases rule with
  | refl x => exact le_rfl
  | trans x y z => exact fun h g => le_trans h g
  | total x y => exact le_of_not_ge
  | next x y | power x y =>
    simp only [PropForm.eval,valuation_eqv,G.eval_next,G.eval_power]
    exact congrArg _
  | add x y u v | mul x y u v | key x y u v | dec x y u v =>
    simp only [PropForm.eval,valuation_eqv,G.eval_add,G.eval_mul,G.eval_key,G.eval_dec]
    exact congrArg₂ _
  | digits x y u v =>
    simp only [PropForm.eval,valuation_eqv,bit,valuation]
    intro hx hy
    rw [hx,hy]
  | lt t u xs =>
    simp only [PropForm.eval,sat,le,valuation,Fm.eval,eval_subst,not_le]
  | eq t u xs =>
    simp only [PropForm.eval,sat,valuation_eqv,valuation,Fm.eval,eval_subst]
  | digit b t u xs =>
    simp only [PropForm.eval,sat,valuation_readBit,valuation,Fm.eval,eval_subst]
  | same t u i j xs =>
    simp only [PropForm.eval,sat,bit,valuation,Fm.eval,eval_subst]
    exact Bool.eq_iff_iff
  | neg | conj | imp => exact Iff.rfl
  | inst p xs t =>
    simp only [PropForm.eval,sat,valuation,env_cons,Fm.eval]
    exact fun h => h _
  | fail p xs =>
    simp only [PropForm.eval,sat,valuation,env_cons,Fm.eval]
    intro ht x
    exact of_not_not fun hn => fail_spec B a p xs ⟨x,hn⟩ ht
  | intro p xs t =>
    simp only [PropForm.eval,sat,valuation,env_cons,Fm.eval]
    exact fun h => ⟨_,h⟩
  | pick p xs =>
    simp only [PropForm.eval,sat,valuation,env_cons,Fm.eval]
    exact pick_spec B a p xs
  | induction p xs t =>
    simp only [PropForm.eval,sat,valuation,env_cons,G.eval_zero,G.eval_next]
    intro base step
    apply ind p (env B a xs) base
    intro x hx
    by_contra hn
    obtain ⟨yes,no⟩ := bad_spec B a p xs ⟨x,hx,hn⟩
    exact no (step yes)

end Replay.Host.Ground
