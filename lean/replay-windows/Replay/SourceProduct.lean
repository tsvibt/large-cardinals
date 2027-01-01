module
public import Replay.HostLogic

@[expose] public section

/-! An ultraproduct of arbitrary two-sorted structures. Both sorts are
quotiented by agreement on a large set. Extensionality of the set sort
survives because a distinguishing number can be chosen coordinatewise. -/
set_option autoImplicit false
namespace Replay.Host.Source
open Filter Upper Product.Family
noncomputable section

variable {X Y Z : ℕ → Type}

def same (X : ℕ → Type) : Setoid (∀ i, X i) where
  r f g := ∀ᶠ i in U, f i = g i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,fun h => h.mono fun _ e => e.symm,
    fun h k => (h.and k).mono fun _ ⟨a,b⟩ => a.trans b⟩

def Space (X : ℕ → Type) := Quotient (same X)

def mk (x : ∀ i, X i) : Space X := Quotient.mk _ x
def rep (x : Space X) : ∀ i, X i := Quotient.out (s := same X) x

theorem mk_rep (x : Space X) : mk (rep x) = x := Quotient.out_eq (s := same X) x
theorem eq_iff (x y : ∀ i, X i) : mk x = mk y ↔ ∀ᶠ i in U, x i = y i :=
  ⟨Quotient.exact (s := same X),Quotient.sound (s := same X)⟩

theorem agrees_rep (x : ∀ i, X i) : ∀ᶠ i in U, rep (mk x) i = x i :=
  (eq_iff _ _).mp (mk_rep _)

instance [∀ i, LinearOrder (X i)] : LinearOrder (Space X) where
  le x y := ∀ᶠ i in U, rep x i ≤ rep y i
  lt x y := ∀ᶠ i in U, rep x i < rep y i
  le_refl _ := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ h g := (h.and g).mono fun _ ⟨ha,hb⟩ => le_trans ha hb
  le_antisymm x y h g := by
    have e := (eq_iff (rep x) (rep y)).mpr ((h.and g).mono fun _ ⟨a,b⟩ => le_antisymm a b)
    rwa [mk_rep,mk_rep] at e
  le_total x y := Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      exact ⟨h.mono fun _ hi => le_of_lt hi, Ultrafilter.eventually_not.mp
        (h.mono fun _ hi => not_le.mpr hi)⟩
    · rintro ⟨_,h⟩
      exact (Ultrafilter.eventually_not.mpr h).mono fun _ hi => not_le.mp hi
  toDecidableLE := Classical.decRel _

theorem lt_iff [∀ i, LinearOrder (X i)] (x y : ∀ i, X i) :
    mk x < mk y ↔ ∀ᶠ i in U, x i < y i := by
  change (∀ᶠ i in U, rep (mk x) i < rep (mk y) i) ↔ _
  exact eventually_congr (((agrees_rep x).and (agrees_rep y)).mono fun _ ⟨a,b⟩ => by rw [a,b])

def unary (f : ∀ i, X i → Y i) (x : Space X) : Space Y :=
  mk fun i => f i (rep x i)
def binary (f : ∀ i, X i → Y i → Z i) (x : Space X) (y : Space Y) : Space Z :=
  mk fun i => f i (rep x i) (rep y i)
def bit (f : ∀ i, X i → Y i → Bool) (x : Space X) (y : Space Y) : Bool :=
  bitLim fun i => f i (rep x i) (rep y i)

theorem unary_mk (f : ∀ i, X i → Y i) (x : ∀ i, X i) :
    unary f (mk x) = mk fun i => f i (x i) :=
  (eq_iff _ _).mpr ((agrees_rep x).mono fun i h => congrArg (f i) h)

theorem binary_mk (f : ∀ i, X i → Y i → Z i) (x : ∀ i, X i) (y : ∀ i, Y i) :
    binary f (mk x) (mk y) = mk fun i => f i (x i) (y i) :=
  (eq_iff _ _).mpr (((agrees_rep x).and (agrees_rep y)).mono
    fun i ⟨a,b⟩ => congrArg₂ (f i) a b)

theorem bit_mk (f : ∀ i, X i → Y i → Bool) (x : ∀ i, X i) (y : ∀ i, Y i) :
    bit f (mk x) (mk y) = true ↔ ∀ᶠ i in U, f i (x i) (y i) = true := by
  classical
  simp only [bit,bitLim,decide_eq_true_eq]
  exact eventually_congr (((agrees_rep x).and (agrees_rep y)).mono fun _ ⟨a,b⟩ => by rw [a,b])

structure Factor where
  N : Type
  S : Type
  ord : LinearOrder N
  M : @Model N S ord

attribute [local instance] Factor.ord

variable (F : ℕ → Factor)
abbrev Nums (F : ℕ → Factor) (i : ℕ) := (F i).N
abbrev Sets (F : ℕ → Factor) (i : ℕ) := (F i).S

def table := bit (X := Sets F) (Y := Nums F) fun i => (F i).M.mem

theorem table_injective : Function.Injective (table F) := by
  intro x y h
  have all (t : ∀ i, Nums F i) :
      ∀ᶠ i in U, (F i).M.mem (rep x i) (t i) = (F i).M.mem (rep y i) (t i) := by
    have align (w : Space (Sets F)) :
        ∀ᶠ i in U, (F i).M.mem (rep w i) (t i) = table F w (mk t) := by
      apply ((agrees_rep t).and (agrees (fun i => (F i).M.mem (rep w i) (rep (mk t) i)))).mono
      rintro i ⟨e,he⟩
      rw [← e]
      exact he
    exact ((align x).and (align y)).mono fun i ⟨a,b⟩ => a.trans ((congrFun h _).trans b.symm)
  have e := combine (X := Nums F) (fun i => (F i).M.ops.base)
    (P := fun i t => (F i).M.mem (rep x i) t = (F i).M.mem (rep y i) t) all
  have eq := (eq_iff (rep x) (rep y)).mpr (e.mono fun i he => (F i).M.ext (funext he))
  rwa [mk_rep,mk_rep] at eq

def product : Model (Space (Nums F)) (Space (Sets F)) where
  ops := {
    base := mk fun i => (F i).M.ops.base
    next := unary fun i => (F i).M.ops.next
    plus := binary fun i => (F i).M.ops.plus
    times := binary fun i => (F i).M.ops.times }
  exp := unary fun i => (F i).M.exp
  digit := bit fun i => (F i).M.digit
  empty := mk fun i => (F i).M.empty
  mem := table F
  ext := table_injective F

end
end Replay.Host.Source
