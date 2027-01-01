module
public import Replay.HostAxioms
public import Replay.Probe

@[expose] public section

/-! Restrict host arithmetic to an exponentially closed initial segment.
The set domain contains precisely traces of host numbers. The full power set
in the auxiliary ambient structure is used only to package arithmetic laws. -/
set_option autoImplicit false
namespace Replay.Host.Probe
open Product.Family
variable {X : Type} [LinearOrder X] (R : Probe X)

def ambient : Model X (X → Bool) where
  ops := R.ops
  exp := R.exp
  digit := R.digit
  empty := fun _ => false
  mem := id
  ext := Function.injective_id

structure Laws : Prop where
  basic : R.ambient.Basic
  mono : Monotone R.exp
  plusBound : ∀ x y, R.ops.plus x y ≤ R.exp (R.exp (max x y))
  timesBound : ∀ x y, R.ops.times x y ≤ R.exp (R.exp (max x y))

structure Cut (I : X → Prop) : Prop where
  laws : R.Laws
  zero : I R.ops.base
  down : ∀ x y, I x → y ≤ x → I y
  more : ∀ x, I x → ∃ y, I y ∧ x < y
  exp : ∀ x, I x → I (R.exp x)

abbrev Domain (I : X → Prop) : Type :=
  ↥(Set.range (fun w : X => fun t : Subtype I => R.digit w t.val))

def trace (I : X → Prop) (w : X) : R.Domain I :=
  ⟨fun t => R.digit w t.val,w,rfl⟩

namespace Cut
variable {R} {I : X → Prop} (C : R.Cut I)

include C in
theorem next_mem (x : Subtype I) : I (R.ops.next x.val) := by
  obtain ⟨y,hy,hxy⟩ := C.more _ x.property
  exact C.down _ _ hy ((C.laws.basic.next_le _ _).mpr hxy)

theorem max_mem (x y : Subtype I) : I (max x.val y.val) := by
  rcases max_choice x.val y.val with h|h
  · exact h.symm ▸ x.property
  · exact h.symm ▸ y.property

include C in
theorem plus_mem (x y : Subtype I) : I (R.ops.plus x.val y.val) :=
  C.down _ _ (C.exp _ (C.exp _ (max_mem x y))) (C.laws.plusBound _ _)

include C in
theorem times_mem (x y : Subtype I) : I (R.ops.times x.val y.val) :=
  C.down _ _ (C.exp _ (C.exp _ (max_mem x y))) (C.laws.timesBound _ _)

def model : Model (Subtype I) (R.Domain I) where
  ops := {
    base := ⟨_,C.zero⟩
    next := fun x => ⟨_,C.next_mem x⟩
    plus := fun x y => ⟨_,C.plus_mem x y⟩
    times := fun x y => ⟨_,C.times_mem x y⟩ }
  exp := fun x => ⟨_,C.exp _ x.property⟩
  digit := fun x y => R.digit x.val y.val
  empty := R.trace I R.ops.base
  mem := Subtype.val
  ext := Subtype.val_injective

theorem onto (_C : R.Cut I) : Function.Surjective (R.trace I) := by
  rintro ⟨_,w,rfl⟩
  exact ⟨w,rfl⟩

def inclusion : InitialMap C.model.ops R.ops where
  embed := Subtype.val
  inj := Subtype.val_injective
  order _ _ := Iff.rfl
  down y x h := ⟨⟨y,C.down _ _ x.property h⟩,rfl⟩
  base := rfl
  next _ := rfl
  plus _ _ := rfl
  times _ _ := rfl

/-- Each recursive equation descends by closure. To recover a predecessor,
use its order bound in the host before restricting it. -/
theorem basic : C.model.Basic := by
  have h := C.laws.basic
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx => h.succ_ne_zero x.val (congrArg Subtype.val hx)
  · exact fun _ _ he => Subtype.ext (h.succ_inj (congrArg Subtype.val he))
  · intro x hx
    obtain ⟨y,hy⟩ := h.pred x.val (fun e => hx (Subtype.ext e))
    have le : y ≤ x.val := ((h.next_le _ _).mp hy.le).le
    exact ⟨⟨y,C.down _ _ x.property le⟩,Subtype.ext hy⟩
  · exact fun x => Subtype.ext (h.add_zero x.val)
  · exact fun x y => Subtype.ext (h.add_next x.val y.val)
  · exact fun x => Subtype.ext (h.mul_zero x.val)
  · exact fun x y => Subtype.ext (h.mul_next x.val y.val)
  · exact fun x => h.least x.val
  · exact fun x y => h.next_le x.val y.val
  · exact Subtype.ext h.exp_zero
  · exact fun x => Subtype.ext (h.exp_next x.val)
  · exact fun x => h.parity x.val
  · exact fun x i => h.shift x.val i.val

end Cut
end Replay.Host.Probe

