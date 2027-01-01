module
public import Replay.PACore
public import Replay.PASubst

@[expose] public section

/-! Ordinary first-order PA with order, the successor equations
and induction restricted to the original arithmetic vocabulary. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith Product.Family

variable {X : Type} [LinearOrder X]

def ops (X : Type) [CommSemiring X] : Operations X :=
  ⟨0,fun x => x+1,(· + ·),(· * ·)⟩

structure Basic (o : Operations X) : Prop where
  succ_ne_zero : ∀ x, o.next x ≠ o.base
  succ_inj : Function.Injective o.next
  pred : ∀ x, x ≠ o.base → ∃ y, o.next y = x
  add_zero : ∀ x, o.plus x o.base = x
  add_next : ∀ x y, o.plus x (o.next y) = o.next (o.plus x y)
  mul_zero : ∀ x, o.times x o.base = o.base
  mul_next : ∀ x y, o.times x (o.next y) = o.plus (o.times x y) x
  least : ∀ x, o.base ≤ x
  next_le : ∀ x y, o.next x ≤ y ↔ x < y

def Scheme (A : Probe X) (a : X → X → X) : Prop :=
  ∀ (p : Fm Empty), Pure p → ∀ (ρ : ℕ → X),
    Fm.raw A a (push A.ops.base ρ) p →
    (∀ x, Fm.raw A a (push x ρ) p → Fm.raw A a (push (A.ops.next x) ρ) p) →
    ∀ x, Fm.raw A a (push x ρ) p

def axioms : Fm Empty :=
  let x : Tm Empty := .var 0
  let y : Tm Empty := .var 1
  Axioms.conjoin [
    .all (.neg (.eq (.next x) .zero)),
    .all (.all (.imp (.eq (.next y) (.next x)) (.eq y x))),
    .all (.imp (.neg (.eq x .zero)) (.ex (.eq (.next x) y))),
    .all (.eq (.add x .zero) x),
    .all (.all (.eq (.add y (.next x)) (.next (.add y x)))),
    .all (.eq (.mul x .zero) .zero),
    .all (.all (.eq (.mul y (.next x)) (.add (.mul y x) y))),
    .all (Axioms.le .zero x),
    .all (.all (Axioms.both (Axioms.le (.next y) x) (.lt y x)))]

theorem pure_axioms : Pure axioms := by
  simp only [axioms,Axioms.conjoin,Axioms.le,Axioms.both,Pure,PureTm,and_self]

theorem raw_axioms (A : Probe X) (a : X → X → X) (ρ : ℕ → X) :
    Fm.raw A a ρ axioms ↔ Basic A.ops := by
  simp only [axioms,Axioms.conjoin,Axioms.le,Axioms.both,Fm.raw,Tm.raw,push,not_lt,eq_self,
    and_true,← iff_iff_implies_and_implies]
  constructor
  · rintro ⟨nz,inj,pred,az,an,mz,mn,least,ord⟩
    exact ⟨nz,fun {_ _} => inj _ _,pred,az,an,mz,mn,least,ord⟩
  · intro h
    exact ⟨h.succ_ne_zero,fun _ _ he => h.succ_inj he,h.pred,h.add_zero,h.add_next,
      h.mul_zero,h.mul_next,h.least,h.next_le⟩

end Replay.Host.PA
