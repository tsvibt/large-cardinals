module
public import Replay.PAProject
public import Replay.PAArithmetic

@[expose] public section

/-! Soundness for the ordinary arithmetic rules, without countability.
All host operations outside PA may be arbitrary. Only the formulas in
induction instances need a purity check for this direction. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith Ground
variable {X : Type} [LinearOrder X]

def Derivable (p : Fm Empty) : Prop :=
  Pure p ∧ Proves (fun c => Rule c ∧ PureClause c) (sat (.imp axioms p) [])

namespace Raw
noncomputable section
variable (A : Probe X) (a : X → X → X)

def atHead (p : Fm Empty) (ys : List X) (x : X) :=
  Fm.raw A a (push x (fun i => ys.getD i A.ops.base)) p

def denote : G → X
  | .name _ | .zero => A.ops.base
  | .next x => A.ops.next (denote x)
  | .add x y => A.ops.plus (denote x) (denote y)
  | .mul x y => A.ops.times (denote x) (denote y)
  | .power x => A.exp (denote x)
  | .key x y => a (denote x) (denote y)
  | .dec x y => A.dec (denote x) (denote y)
  | .pick p xs => witness A.ops.base (atHead A a p (xs.map denote))
  | .fail p xs => witness A.ops.base (fun x => ¬ atHead A a p (xs.map denote) x)
  | .bad p xs => witness A.ops.base (fun x =>
    atHead A a p (xs.map denote) x ∧ ¬ atHead A a p (xs.map denote) (A.ops.next x))

def stack (xs : List G) (i : ℕ) := (xs.map (denote A a)).getD i A.ops.base

def truth : Ground.Atom → Prop
  | .le x y => denote A a x ≤ denote A a y
  | .bit w i => A.digit (denote A a w) (denote A a i) = true
  | .sat p xs => Fm.raw A a (stack A a xs) p

theorem stack_cons (x : G) (xs : List G) :
    stack A a (x :: xs) = push (denote A a x) (stack A a xs) := by
  funext i
  cases i <;> rfl

theorem term (xs : List G) (t : Tm Empty) :
    denote A a (Ground.subst xs t) = t.raw A a (stack A a xs) := by
  induction t with
  | var i =>
    simpa only [denote,Ground.subst,Tm.raw,stack] using (getD_map (denote A a) xs i .zero).symm
  | param p => exact p.elim
  | _ => simp_all only [Ground.subst,Tm.raw,denote]

theorem equiv (x y : G) :
    (eqv x y).eval (truth A a) ↔ denote A a x = denote A a y :=
  le_antisymm_iff.symm

theorem valid (ind : Scheme A a) :
    ∀ c, Rule c ∧ PureClause c → c.eval (truth A a) := by
  rintro c ⟨r,h⟩
  cases r with
  | refl => exact le_rfl
  | trans => exact fun h g => le_trans h g
  | total => exact le_of_not_ge
  | next =>
    simp only [PropForm.eval,equiv,denote]
    exact congrArg _
  | add | mul =>
    simp only [PropForm.eval,equiv,denote]
    exact congrArg₂ _
  | power | key | dec | digits | digit | same =>
    simp only [PureClause,PureAtom,PureG,Pure,eqv,Ground.le,bit,sat] at h
    grind only
  | lt => simp only [PropForm.eval,sat,Ground.le,truth,Fm.raw,term,not_le]
  | eq => simp only [PropForm.eval,sat,equiv,truth,Fm.raw,term]
  | neg | conj | imp => exact Iff.rfl
  | inst =>
    simp only [PropForm.eval,sat,truth,stack_cons,Fm.raw]
    exact fun h => h _
  | intro =>
    simp only [PropForm.eval,sat,truth,stack_cons,Fm.raw]
    exact fun h => ⟨_,h⟩
  | pick p xs =>
    simp only [PropForm.eval,sat,truth,stack_cons,Fm.raw,denote]
    exact fun hp => witness_spec A.ops.base (atHead A a p (xs.map (denote A a))) hp
  | fail p xs =>
    simp only [PropForm.eval,sat,truth,stack_cons,Fm.raw,denote]
    intro ht x
    exact of_not_not fun hn => witness_spec A.ops.base
      (fun y => ¬atHead A a p (xs.map (denote A a)) y) ⟨x,hn⟩ ht
  | induction p xs t =>
    simp only [PropForm.eval,sat,truth,stack_cons,denote]
    intro hz hs
    apply ind p h.1.1 (stack A a xs) hz
    intro x hx
    by_contra hn
    obtain ⟨yes,no⟩ := witness_spec A.ops.base
      (fun y => atHead A a p (xs.map (denote A a)) y ∧
        ¬atHead A a p (xs.map (denote A a)) (A.ops.next y)) ⟨x,hx,hn⟩
    exact no (hs yes)

end
end Raw

theorem pure_sound {p : Fm Empty}
    (hp : Proves (fun c => Rule c ∧ PureClause c) (sat (.imp axioms p) []))
    {A : Probe X} {a : X → X → X} (h : Basic A.ops) (ind : Scheme A a) :
    Fm.raw A a (fun _ => A.ops.base) p := by
  have e : Fm.raw A a (Raw.stack A a []) (.imp axioms p) :=
    hp.sound _ (Raw.valid A a ind)
  have hz : Raw.stack A a [] = fun _ => A.ops.base := by
    funext i
    simp [Raw.stack]
  rw [hz,Fm.raw,raw_axioms] at e
  exact e h

theorem Derivable.sound {p : Fm Empty} (hp : Derivable p)
    {A : Probe X} {a : X → X → X} (h : Basic A.ops) (ind : Scheme A a) :
    Fm.raw A a (fun _ => A.ops.base) p :=
  pure_sound hp.2 h ind

end Replay.Host.PA
