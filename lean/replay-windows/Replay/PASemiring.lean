module
public import Replay.PAArithmetic

@[expose] public section

/-! Derive the ordered semiring laws directly from the successor
equations and induction in the pure language of PA. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith

variable {X : Type} [LinearOrder X] {A : Probe X} {a : X → X → X}
  (h : Basic A.ops) (ind : Scheme A a)

namespace Algebra
local infixl:65 " ⊞ " => A.ops.plus
local infixl:70 " ⊠ " => A.ops.times
local notation "Z" => A.ops.base
local notation "S" => A.ops.next

include h ind

theorem zero_add (x : X) : Z ⊞ x = x := by
  have i := ind (.eq (.add .zero (.var 0)) (.var 0))
    (by simp [Pure,PureTm]) (fun _ => Z)
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (h.add_zero _) (fun y e => by rw [h.add_next,e]) x

theorem next_add (x y : X) : S x ⊞ y = S (x ⊞ y) := by
  have i := ind (.eq (.add (.next (.var 1)) (.var 0)) (.next (.add (.var 1) (.var 0))))
    (by simp [Pure,PureTm]) (fun _ => x)
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (by rw [h.add_zero,h.add_zero]) (fun z e => by rw [h.add_next,h.add_next,e]) y

theorem add_comm (x y : X) : x ⊞ y = y ⊞ x := by
  have i := ind (.eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)))
    (by simp [Pure,PureTm]) (fun _ => x)
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (by rw [h.add_zero,zero_add h ind])
    (fun z e => by rw [h.add_next,next_add h ind,e]) y

theorem add_assoc (x y z : X) : x ⊞ y ⊞ z = x ⊞ (y ⊞ z) := by
  have i := ind (.eq (.add (.add (.var 1) (.var 2)) (.var 0))
    (.add (.var 1) (.add (.var 2) (.var 0)))) (by simp [Pure,PureTm]) (push x (fun _ => y))
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (by rw [h.add_zero,h.add_zero])
    (fun t e => by rw [h.add_next,h.add_next,h.add_next,e]) z

theorem zero_mul (x : X) : Z ⊠ x = Z := by
  have i := ind (.eq (.mul .zero (.var 0)) .zero)
    (by simp [Pure,PureTm]) (fun _ => Z)
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (h.mul_zero _) (fun y e => by rw [h.mul_next,h.add_zero,e]) x

theorem next_mul (x y : X) : S x ⊠ y = x ⊠ y ⊞ y := by
  have i := ind (.eq (.mul (.next (.var 1)) (.var 0))
    (.add (.mul (.var 1) (.var 0)) (.var 0))) (by simp [Pure,PureTm]) (fun _ => x)
  simp only [Fm.raw,Tm.raw,push] at i
  refine i (by rw [h.mul_zero,h.mul_zero,h.add_zero]) ?_ y
  intro t e
  rw [h.mul_next,e,h.mul_next,h.add_next,h.add_next,add_assoc h ind,add_comm h ind t x,
    ← add_assoc h ind]

theorem mul_comm (x y : X) : x ⊠ y = y ⊠ x := by
  have i := ind (.eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)))
    (by simp [Pure,PureTm]) (fun _ => x)
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (by rw [h.mul_zero,zero_mul h ind])
    (fun z e => by rw [h.mul_next,next_mul h ind,e]) y

theorem mul_add (x y z : X) : x ⊠ (y ⊞ z) = x ⊠ y ⊞ x ⊠ z := by
  have i := ind (.eq (.mul (.var 1) (.add (.var 2) (.var 0)))
    (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))))
    (by simp [Pure,PureTm]) (push x (fun _ => y))
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (by rw [h.add_zero,h.mul_zero,h.add_zero])
    (fun t e => by rw [h.add_next,h.mul_next,e,h.mul_next,add_assoc h ind]) z

theorem mul_assoc (x y z : X) : x ⊠ y ⊠ z = x ⊠ (y ⊠ z) := by
  have i := ind (.eq (.mul (.mul (.var 1) (.var 2)) (.var 0))
    (.mul (.var 1) (.mul (.var 2) (.var 0)))) (by simp [Pure,PureTm]) (push x (fun _ => y))
  simp only [Fm.raw,Tm.raw,push] at i
  exact i (by rw [h.mul_zero,h.mul_zero,h.mul_zero])
    (fun t e => by rw [h.mul_next,h.mul_next,mul_add h ind,e]) z

@[instance_reducible] def comm (h : Basic A.ops) (ind : Scheme A a) : CommSemiring X where
  zero := Z
  one := S Z
  add := A.ops.plus
  mul := A.ops.times
  nsmul := @nsmulRec X ⟨Z⟩ ⟨A.ops.plus⟩
  zero_add := zero_add h ind
  add_zero := h.add_zero
  add_comm := add_comm h ind
  add_assoc := add_assoc h ind
  mul_zero := h.mul_zero
  zero_mul := zero_mul h ind
  mul_comm := mul_comm h ind
  mul_assoc := mul_assoc h ind
  one_mul x := by
    change S Z ⊠ x = x
    rw [next_mul h ind,zero_mul h ind,zero_add h ind]
  mul_one x := by
    change x ⊠ S Z = x
    rw [h.mul_next,h.mul_zero,zero_add h ind]
  left_distrib := mul_add h ind
  right_distrib x y z := by
    change (x ⊞ y) ⊠ z = x ⊠ z ⊞ y ⊠ z
    rw [mul_comm h ind _ z,mul_add h ind,mul_comm h ind z x,mul_comm h ind z y]

theorem add_lt {x y : X} (lt : x < y) (z : X) : x ⊞ z < y ⊞ z := by
  have i := ind (.lt (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0)))
    (by simp [Pure,PureTm]) (push x (fun _ => y))
  simp only [Fm.raw,Tm.raw,push] at i
  refine i (by rwa [h.add_zero,h.add_zero]) ?_ z
  intro t e
  rw [h.add_next,h.add_next]
  exact lt_of_le_of_lt ((h.next_le _ _).mpr e) ((h.next_le _ _).mp le_rfl)

theorem exists_add {x y : X} (le : x ≤ y) : ∃ z, y = x ⊞ z := by
  have i := ind (.imp (.neg (.lt (.var 0) (.var 1)))
    (.ex (.eq (.var 1) (.add (.var 2) (.var 0))))) (by simp [Pure,PureTm]) (fun _ => x)
  simp only [Fm.raw,Tm.raw,push,not_lt] at i
  refine i (fun hx => ⟨Z,by rw [h.add_zero]; exact le_antisymm (h.least _) hx⟩) ?_ y le
  intro u ih hu
  rcases hu.eq_or_lt with e|lt
  · exact ⟨Z,by rw [h.add_zero,e]⟩
  have he : x ≤ u := le_of_not_gt (fun gt => not_le_of_gt lt ((h.next_le _ _).mpr gt))
  obtain ⟨k,hk⟩ := ih he
  exact ⟨S k,by rw [h.add_next,hk]⟩

theorem mul_lt {x y z : X} (pos : Z < z) (lt : x < y) : z ⊠ x < z ⊠ y := by
  obtain ⟨u,rfl⟩ := exists_add h ind lt.le
  have ne : u ≠ Z := by
    intro e
    rw [e,h.add_zero] at lt
    exact lt_irrefl _ lt
  obtain ⟨w,rfl⟩ := h.pred _ ne
  rw [mul_add h ind,h.mul_next,add_comm h ind (z ⊠ x)]
  have inc : Z < z ⊠ w ⊞ z := by
    rw [add_comm h ind _ z]
    apply lt_of_le_of_lt (h.least (z ⊠ w))
    simpa only [zero_add h ind] using add_lt h ind pos (z ⊠ w)
  simpa only [zero_add h ind] using add_lt h ind inc (z ⊠ x)

end Algebra

theorem semiring (h : Basic A.ops) (ind : Scheme A a) :
    ∃ (_ : CommSemiring X), IsStrictOrderedRing X ∧ Discrete X ∧ A.ops = ops X := by
  let _ : CommSemiring X := Algebra.comm h ind
  have next (x : X) : A.ops.next x = x + 1 := by
    change _ = A.ops.plus x (A.ops.next A.ops.base)
    rw [h.add_next,h.add_zero]
  refine ⟨inferInstance,?_,?_,?_⟩
  · exact {
      add_le_add_left := fun x y e z => (show StrictMono (fun t : X => t + z)
        from fun _ _ hlt => Algebra.add_lt h ind hlt z).monotone e
      le_of_add_le_add_left := fun x y z e => le_of_not_gt fun hlt => not_lt_of_ge e
        (by rw [_root_.add_comm x y,_root_.add_comm x z]; exact Algebra.add_lt h ind hlt x)
      zero_le_one := h.least _
      exists_pair_ne := ⟨1,0,h.succ_ne_zero _⟩
      mul_lt_mul_of_pos_left := fun {_} hz {_ _} hlt => Algebra.mul_lt h ind hz hlt
      mul_lt_mul_of_pos_right := fun {z} hz {x y} hlt => by
        rw [_root_.mul_comm x z,_root_.mul_comm y z]
        exact Algebra.mul_lt h ind hz hlt }
  · exact {
      isBot_zero := fun x => h.least x
      exists_add_of_le := fun {_ _} e => Algebra.exists_add h ind e
      step := fun x y => by rw [← next,h.next_le] }
  · exact congrArg (fun f => Product.Family.Operations.mk A.ops.base f A.ops.plus A.ops.times)
      (funext next)

end Replay.Host.PA
