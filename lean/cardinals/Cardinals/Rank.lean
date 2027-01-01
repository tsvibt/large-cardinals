module

public import Cardinals.Elementary
public import Mathlib.SetTheory.ZFC.VonNeumann

/-! The actual rank hierarchy. The language on a level only sees its own members. -/
@[expose] public section

open FFL FFL.FirstOrder ZFSet

namespace Cardinals

universe u

/-- A copy of V_θ with inherited membership. No theory is postulated on it. -/
def Level (θ : Ordinal.{u}) := {x : ZFSet.{u} // x ∈ V_ θ}

namespace Level
variable {θ κ : Ordinal.{u}}

instance : Membership (Level θ) (Level θ) := ⟨fun y x => x.val ∈ y.val⟩

theorem mem_def (x y : Level θ) : x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem ext {x y : Level θ} (h : x.val = y.val) : x = y := Subtype.ext h

noncomputable def ord (h : κ < θ) : Level θ :=
  ⟨κ.toZFSet, mem_vonNeumann.mpr (by simpa using h)⟩

theorem ord_mem {a b : Ordinal.{u}} (ha : a < θ) (hb : b < θ) :
    ord ha ∈ ord hb ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff

theorem ordinal (h : κ < θ) : SetTheory.IsOrdinal (ord h) := by
  apply SetTheory.isOrdinal_iff.mpr
  refine ⟨⟨fun _ hy _ hx => (ZFSet.isOrdinal_toZFSet κ).mem_trans hx hy⟩, ?_⟩
  intro x hx y hy
  exact ((ZFSet.isOrdinal_toZFSet κ).mem hx).mem_trichotomous ((ZFSet.isOrdinal_toZFSet κ).mem hy)
    |>.imp_right (Or.imp_left fun eq => ext eq)

variable (h : κ < θ)

noncomputable def point (i : Set.Iio κ) : Level θ := ord (i.property.trans h)

theorem point_mem (i : Set.Iio κ) : point h i ∈ ord h :=
  (ord_mem _ _).mpr i.property

theorem point_lt (i k : Set.Iio κ) : point h i ∈ point h k ↔ i < k := ord_mem _ _

theorem point_injective : Function.Injective (point h) := by
  intro i k he
  exact Subtype.ext (Ordinal.toZFSet_injective (congrArg (fun x : Level θ => x.val) he))

theorem cases_mem {x : Level θ} (hx : x ∈ ord h) : ∃ i : Set.Iio κ, x = point h i := by
  obtain ⟨i, hi, eq⟩ := Ordinal.mem_toZFSet_iff.mp (show x.val ∈ κ.toZFSet from hx)
  exact ⟨⟨i, hi⟩, ext eq.symm⟩

/-- Every external subset of the index order occurs at the level. -/
noncomputable def code (A : Set (Set.Iio κ)) : Level θ :=
  ⟨κ.toZFSet.sep (fun x => ∃ i ∈ A, x = (point h i).val),
   mem_vonNeumann_of_subset sep_subset (ord h).property⟩

theorem mem_code {x : Level θ} {A : Set (Set.Iio κ)} :
    x ∈ code h A ↔ ∃ i ∈ A, x = point h i := by
  rw [mem_def, code, mem_sep]
  constructor
  · rintro ⟨_, i, hi, he⟩
    exact ⟨i, hi, ext he⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨point_mem h i, i, hi, rfl⟩

@[simp] theorem point_code (i : Set.Iio κ) (A : Set (Set.Iio κ)) :
    point h i ∈ code h A ↔ i ∈ A := by
  simp [mem_code, (point_injective h).eq_iff]

end Level

/-- A rank self-embedding with a specified critical ordinal. The extra rank
permits coding families by sets of unordered pairs. Limit height suffices. -/
structure RankMap (κ θ : Ordinal.{u}) where
  room : Order.succ κ < θ
  j : Level θ → Level θ
  crit : Critical j (Level.ord ((Order.lt_succ κ).trans room))

end Cardinals
