module
public import Replay.Limit

@[expose] public section

/-! Countable names for families of finite objects. These are used only
in the metatheory after choosing the finite winning instances. -/
set_option autoImplicit false
open Filter
namespace Replay.Product
open Upper

inductive Name where
  | app (op : ℕ) (args : List Name)

instance : Inhabited Name := ⟨.app 0 []⟩

mutual
  def code : Name → ℕ
    | .app j xs => Nat.pair j (codes xs)
  def codes : List Name → ℕ
    | [] => 0
    | x :: xs => Nat.pair (code x) (codes xs) + 1
end

mutual
  theorem inj (x y : Name) (h : code x = code y) : x = y := by
    cases x with
    | app i xs =>
      cases y with
      | app j ys =>
        obtain ⟨rfl,he⟩ := Nat.pair_eq_pair.mp h
        rw [injs xs ys he]
  theorem injs (xs ys : List Name) (h : codes xs = codes ys) : xs = ys := by
    cases xs with
    | nil => cases ys <;> simp_all [codes]
    | cons x xs =>
      cases ys with
      | nil => simp [codes] at h
      | cons y ys =>
        obtain ⟨hx,ht⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
        rw [inj x y hx,injs xs ys ht]
end

instance : Countable Name := Function.Injective.countable (f := code) (fun x y => inj x y)

noncomputable section
abbrev Sequence := ℕ → ℕ

/-- Only time names are quotiented here. The word and policy domains
remain sets of representatives, with extensional conclusions proved separately. -/
def same (num : Name → Sequence) : Setoid Name where
  r x y := ∀ᶠ i in U, num x i = num y i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ h => h.symm,
    fun h g => (h.and g).mono fun _ ⟨h,g⟩ => h.trans g⟩

def Time (num : Name → Sequence) := Quotient (same num)

variable {num : Name → Sequence}

def stamp (num : Name → Sequence) (x : Name) : Time num := Quotient.mk _ x
def rep (x : Time num) : Name := Quotient.out (s := same num) x
def coord (x : Time num) := num (rep x)

theorem stamp_rep (x : Time num) : stamp num (rep x) = x :=
  Quotient.out_eq (s := same num) x

theorem coord_stamp (num : Name → Sequence) (x : Name) :
    ∀ᶠ i in U, coord (stamp num x) i = num x i :=
  Quotient.exact (s := same num) (stamp_rep (stamp num x))

instance : LinearOrder (Time num) where
  le x y := ∀ᶠ i in U, coord x i ≤ coord y i
  lt x y := ∀ᶠ i in U, coord x i < coord y i
  le_refl _ := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ h g := (h.and g).mono fun _ ⟨ha,hb⟩ => Nat.le_trans ha hb
  le_antisymm x y h g := by
    have hx : stamp num (rep x) = stamp num (rep y) :=
      Quotient.sound (s := same num) ((h.and g).mono fun _ ⟨a,b⟩ => Nat.le_antisymm a b)
    rwa [stamp_rep,stamp_rep] at hx
  le_total x y := Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => Nat.le_total _ _)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      exact ⟨h.mono fun _ hi => Nat.le_of_lt hi, Ultrafilter.eventually_not.mp
        (h.mono fun _ hi => Nat.not_le.mpr hi)⟩
    · rintro ⟨_,h⟩
      exact (Ultrafilter.eventually_not.mpr h).mono fun _ hi => Nat.not_le.mp hi
  toDecidableLE := Classical.decRel _

instance : Countable (Time num) :=
  Function.Injective.countable (f := rep) fun x y h => by
    simpa only [stamp_rep] using congrArg (stamp num) h

theorem loc_le {x y : Time num} : x ≤ y ↔ ∀ᶠ i in U, coord x i ≤ coord y i := Iff.rfl
theorem loc_lt {x y : Time num} : x < y ↔ ∀ᶠ i in U, coord x i < coord y i := Iff.rfl

end
end Replay.Product
