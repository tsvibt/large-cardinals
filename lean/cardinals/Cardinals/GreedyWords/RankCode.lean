module

public import Cardinals.GreedyWords.RankAction
public import Mathlib.SetTheory.Cardinal.Regular

/-! Coding on limit levels. One mark can simultaneously name a lower
bound, recognize ordinals and store an arbitrary collection of list codes. -/

@[expose] public section

namespace Cardinals.GreedyWords.Rank
noncomputable section
open ZFSet Order Ordinal Set
universe u

def combine (B C : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | (∃ x ∈ B, z = pair ∅ x) ∨ (∃ x ∈ C, z = pair {∅} x)}

theorem tag_ne : (∅ : ZFSet.{u}) ≠ {∅} := by
  intro e
  have h : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet) := mem_singleton.mpr rfl
  rw [← e] at h
  exact ZFSet.notMem_empty _ h

theorem left (B C : Set ZFSet.{u}) (x : ZFSet.{u}) :
    pair ∅ x ∈ combine B C ↔ x ∈ B := by
  simp [combine, pair_inj, tag_ne]

theorem right (B C : Set ZFSet.{u}) (x : ZFSet.{u}) :
    pair {∅} x ∈ combine B C ↔ x ∈ C := by
  simp [combine, pair_inj, tag_ne.symm]

variable {A B C : Set ZFSet.{u}} {θ η : Ordinal.{u}} {j : Map A θ η}

def Reads (j : Map A θ η) (B : Set ZFSet.{u}) : Prop :=
  ∀ ⦃x y⦄, Acts j x y → (x ∈ B ↔ y ∈ B)

theorem Reads.split (ht : IsSuccLimit θ) (h : Reads j (combine B C)) :
    Reads j B ∧ Reads j C := by
  have e : Acts j ∅ ∅ := Acts.empty ht.pos
  constructor
  · intro x y a
    rw [← left B C, ← left B C y]
    exact h (Acts.ordered ht e a)
  · intro x y a
    rw [← right B C, ← right B C y]
    exact h (Acts.ordered ht (Acts.singleton ht e) a)

/-- q + ω leaves room for all finite nestings at once. -/
theorem room {κ : Cardinal.{u}} (hk : κ.IsInaccessible) {q : Ordinal.{u}}
    (hq : q < κ.ord) : ∃ θ < κ.ord, q < θ ∧ IsSuccLimit θ := by
  refine ⟨q + ω, ?_, lt_add_of_pos_right q omega0_pos, isSuccLimit_add _ isSuccLimit_omega0⟩
  rw [Cardinal.lt_ord, card_add, card_omega0]
  exact Cardinal.add_lt_of_lt hk.aleph0_lt.le (Cardinal.lt_ord.mp hq) hk.aleph0_lt

/-- Derive unboundedness by naming l. The witness p is chosen before θ.
Even though the expanded language has only one mark, all jumps read B. -/
theorem Extendibility.cofinal {κ : Cardinal.{u}} (h : Extendibility κ)
    (hk : κ.IsInaccessible) (B : Set ZFSet.{u}) {l : Ordinal.{u}} (hl : l < κ.ord) :
    ∃ p < κ.ord, l < p ∧
      ∀ θ < κ.ord, p < θ → IsSuccLimit θ →
        ∃ η < κ.ord, ∃ j : Map (combine {l.toZFSet} B) θ η,
          Reads j B ∧ (∀ x < p, Acts j x.toZFSet x.toZFSet) ∧
          ∃ y, Acts j p.toZFSet y ∧ θ.toZFSet ∈ y := by
  let M := combine {l.toZFSet} B
  obtain ⟨p,hp,all⟩ := h M
  refine ⟨p,hp,?_,?_⟩
  · obtain ⟨t,ht,gt,lim⟩ := room hk (max_lt hl hp)
    obtain ⟨lt,pt⟩ := max_lt_iff.mp gt
    obtain ⟨s,_,f,_,past⟩ := all t pt ht
    have mark : Reads f (combine {l.toZFSet} B) := fun _ _ a => a.mark
    have fix : (f (ord M lt)).val = l.toZFSet :=
      ((mark.split lim).1 (acts_ord f lt)).mp rfl
    by_contra! le
    rcases le.eq_or_lt with e | pl
    · subst p
      rw [fix] at past
      exact lt.not_gt (toZFSet_mem_toZFSet_iff.mp past)
    · have inc := ((acts_ord f pt).mem (acts_ord f lt)).mp (toZFSet_mem_toZFSet_iff.mpr pl)
      rw [fix] at inc
      have bad := (rank_lt_of_mem past).trans (rank_lt_of_mem inc)
      rw [rank_toZFSet, rank_toZFSet] at bad
      exact lt.not_gt bad
  · intro t ht pt lim
    obtain ⟨s,hs,f,fixed,past⟩ := all t pt ht
    have mark : Reads f (combine {l.toZFSet} B) := fun _ _ a => a.mark
    exact ⟨s,hs,f,(mark.split lim).2,fun x hx => ⟨ord M (hx.trans pt),rfl,fixed x hx⟩,
      _,acts_ord f pt,past⟩

variable {topOrd : Ordinal.{u}}

def code : List (Iio topOrd) → ZFSet.{u}
  | [] => ∅
  | x :: xs => pair x.val.toZFSet (code xs)

theorem pair_ne_empty (x y : ZFSet.{u}) : pair x y ≠ ∅ := by
  intro e
  have h : ({x} : ZFSet) ∈ pair x y := mem_pair.mpr (.inl rfl)
  rw [e] at h
  exact ZFSet.notMem_empty _ h

theorem code_injective : Function.Injective (code (topOrd := topOrd)) := by
  intro s t e
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons => exact (pair_ne_empty _ _ e.symm).elim
  | cons x xs ih =>
    cases t with
    | nil => exact (pair_ne_empty _ _ e).elim
    | cons y ys =>
      obtain ⟨a,b⟩ := pair_inj.mp e
      exact congrArg₂ List.cons (Subtype.ext (toZFSet_injective a)) (ih b)

/-- In particular the source code exists in V_θ. No length bound is needed. -/
theorem acts_code (ht : IsSuccLimit θ) (f : Iio topOrd → Iio topOrd) (s : List (Iio topOrd))
    (h : ∀ x ∈ s, Acts j x.val.toZFSet (f x).val.toZFSet) :
    Acts j (code s) (code (s.map f)) := by
  induction s with
  | nil => exact Acts.empty ht.pos
  | cons x xs ih =>
    exact Acts.ordered ht (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

def data (H : List (Iio topOrd) → Prop) : Set ZFSet.{u} :=
  {z | ∃ s, H s ∧ code s = z}

theorem read_code (H : List (Iio topOrd) → Prop) (s : List (Iio topOrd)) :
    code s ∈ data H ↔ H s :=
  ⟨fun ⟨_,h,e⟩ => code_injective e ▸ h, fun h => ⟨s,h,rfl⟩⟩

end
end Cardinals.GreedyWords.Rank
