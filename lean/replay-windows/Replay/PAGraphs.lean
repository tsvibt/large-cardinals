module
public import Replay.PAEliminate
public import Replay.PAArithmetic
public import Replay.PADigits

@[expose] public section

/-! Ordinary arithmetic definitions of prefix keys, digits and first
marks, parametrized by the formula defining powers of two. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith

namespace GraphDefs

/-- Put two specified free variables in the argument slots. -/
def atPair (p : Fm Empty) (x y : ℕ) : Fm Empty :=
  rename (push x (fun _ => y)) p

theorem pure_pair {p : Fm Empty} (hp : Pure p) (x y : ℕ) :
    Pure (atPair p x y) := hp.rename _

/-- The remainder is at index zero. -/
def residue (w m : Tm Empty) : Fm Empty :=
  .conj (.lt (.var 0) m) (.ex (.eq w.up (.add (.mul (.var 0) m.up) (.var 1))))

theorem pure_residue {w m : Tm Empty} (hw : PureTm w) (hm : PureTm m) :
    Pure (residue w m) := ⟨⟨trivial,hm⟩,hw.up,⟨trivial,hm.up⟩,trivial⟩

/-- Initially w, i and y occupy slots 0, 1 and 2. First insert the
power, then the remainder. The leading marker is the power itself. -/
def key (p : Fm Empty) : Fm Empty :=
  .ex (.conj (atPair p 2 0)
    (.ex (.conj (residue (.var 2) (.var 1)) (.eq (.var 4) (.add (.var 1) (.var 0))))))

theorem pure_key {p : Fm Empty} (hp : Pure p) : Pure (key p) :=
  ⟨pure_pair hp 2 0,pure_residue trivial trivial,trivial,trivial,trivial⟩

def bit (p : Fm Empty) : Fm Empty :=
  .ex (.conj (atPair p 2 0)
    (.ex (.conj (residue (.var 2) (.add (.var 1) (.var 1))) (Axioms.le (.var 1) (.var 0)))))

theorem pure_bit {p : Fm Empty} (hp : Pure p) : Pure (bit p) :=
  ⟨pure_pair hp 2 0,pure_residue trivial ⟨trivial,trivial⟩,trivial,trivial⟩

/-- If the word is silent up to t the output is zero. Otherwise the
output is a marked position at most t and all earlier positions are quiet. -/
def dec (p : Fm Empty) : Fm Empty :=
  let test := bit p
  let quiet := Fm.neg (atPair test 1 0)
  let silent := Fm.conj (.eq (.var 2) .zero) (.all (.imp (Axioms.le (.var 0) (.var 2)) quiet))
  let first := Fm.conj (Axioms.le (.var 2) (.var 1)) (.conj (atPair test 0 2)
    (.all (.imp (.lt (.var 0) (.var 3)) quiet)))
  .imp (.neg silent) first

theorem pure_dec {p : Fm Empty} (hp : Pure p) : Pure (dec p) := by
  have h := pure_bit hp
  exact ⟨⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩,pure_pair h 1 0⟩,
    ⟨trivial,trivial⟩,pure_pair h 0 2,⟨trivial,trivial⟩,pure_pair h 1 0⟩

end GraphDefs

def graphs (p : Fm Empty) (hp : Pure p) : Graphs where
  power := p
  key := GraphDefs.key p
  dec := GraphDefs.dec p
  bit := GraphDefs.bit p
  purePower := hp
  pureKey := GraphDefs.pure_key hp
  pureDec := GraphDefs.pure_dec hp
  pureBit := GraphDefs.pure_bit hp

variable {X : Type} [CommSemiring X] [LinearOrder X] [IsStrictOrderedRing X] [Discrete X]
  {A : Probe X} {a : X → X → X} (E : Powers X) (ind : Induction X)
  (ho : A.ops = ops X) {p : Fm Empty} (hp : Pure p)
  (he : ∀ ρ, Fm.raw A a ρ p ↔ E.exp (ρ 0) = ρ 1)

namespace GraphDefs

omit [CommSemiring X] [Discrete X] [IsStrictOrderedRing X] in
theorem raw_pair (ρ : ℕ → X) (x y : ℕ) :
    Fm.raw A a ρ (atPair p x y) ↔ Fm.raw A a (ρ ∘ push x (fun _ => y)) p :=
  raw_rename _ _ _ _ _

include ho in
omit [Discrete X] [IsStrictOrderedRing X] in
theorem raw_residue (ρ : ℕ → X) (w m : Tm Empty) :
    Fm.raw A a ρ (residue w m) ↔ Rem (Tm.raw A a ρ w) (Tm.raw A a ρ m) (ρ 0) := by
  simp only [residue,Fm.raw,Tm.raw,push,raw_up,ho,ops,Rem]

include ho he ind in
theorem raw_key (ρ : ℕ → X) :
    Fm.raw A a ρ (key p) ↔ (E.binary ind).key (ρ 0) (ρ 1) = ρ 2 := by
  simp only [key,Fm.raw,raw_pair,he,raw_residue ho,Tm.raw,push,Function.comp_apply,ho,ops,
    exists_eq_left',E.key_iff ind]

include ho he in
omit [Discrete X] [IsStrictOrderedRing X] in
theorem raw_bit (ρ : ℕ → X) :
    Fm.raw A a ρ (bit p) ↔ E.probe.digit (ρ 0) (ρ 1) = true := by
  simp only [bit,Axioms.le,Fm.raw,raw_pair,he,raw_residue ho,Tm.raw,push,
    Function.comp_apply,ho,ops,exists_eq_left',E.digit_iff,E.step,not_lt]

include ho he ind in
omit [IsStrictOrderedRing X] in
theorem raw_dec (ρ : ℕ → X) :
    Fm.raw A a ρ (dec p) ↔ E.probe.dec (ρ 0) (ρ 1) = ρ 2 := by
  simp only [dec,Axioms.le,Fm.raw,raw_pair,raw_bit E ho he,Tm.raw,push,
    Function.comp_apply,ho,ops,not_lt,E.dec_iff ind,Bool.eq_false_iff,Ne]
  exact or_iff_not_imp_left.symm

end GraphDefs

include ho he in
theorem graphs_correct : (graphs p hp).Interprets A a (E.binary ind) where
  same := ho
  power := he
  key := GraphDefs.raw_key E ind ho he
  dec := GraphDefs.raw_dec E ind ho he
  bit := GraphDefs.raw_bit E ho he

end Replay.Host.PA
