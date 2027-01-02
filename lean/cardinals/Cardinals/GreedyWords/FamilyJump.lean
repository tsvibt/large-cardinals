module

public import Cardinals.GreedyWords.Families

/-! A moved index gives a jump past its proposed bad height. -/

@[expose] public section
namespace Cardinals.GreedyWords.Family
noncomputable section
open FirstOrder FirstOrder.Language ZFSet Ordinal Set Rank
universe u

variable {κ : Cardinal.{u}} {q : Index κ → Index κ} {D : Caps q} {A : Set ZFSet.{u}}
  {i j : Index κ}

theorem sat_iff {n : ℕ} {t : Ordinal.{u}} (φ : lang.Formula (Fin n)) (v : Fin n → Point A t) :
    sat A φ t (fun k => (v k).val) ↔ φ.Realize v := by
  refine ⟨?_,fun h => ⟨v,fun _ => rfl,h⟩⟩
  rintro ⟨w,hw,yes⟩
  exact (show w = v from funext fun k => Point.ext (hw k)) ▸ yes

namespace Action
variable (e : Action D A i j)

def move (x : Ordinal.{u}) := (e.J x.toZFSet).rank

theorem moves_ord {x} (hx : x < D.height i) : (e.move x).toZFSet = e.J x.toZFSet := by
  apply (e.preserves .ordinal ![x.toZFSet] (by simp [hx])).mp
  change x.toZFSet.rank.toZFSet = x.toZFSet
  rw [rank_toZFSet]

theorem target {x} (hx : x < D.height i) : e.move x < D.height j :=
  e.maps _ (by rwa [rank_toZFSet])

theorem lower {x y : ZFSet.{u}} (xy : x.rank < y.rank) (hy : y.rank < D.height i) :
    (e.J x).rank < (e.J y).rank := by
  apply (e.preserves .lower ![x,y] ?_).mp xy
  intro k
  refine Fin.cases (xy.trans hy) (fun k => ?_) k
  exact Fin.cases hy (fun z => Fin.elim0 z) k

theorem increasing {x y} (xy : x < y) (hy : y < D.height i) : e.move x < e.move y :=
  e.lower (by rwa [rank_toZFSet,rank_toZFSet]) (by rwa [rank_toZFSet])

/-- Restrict to the rank named by t. The evaluation predicates for all
formulas ensure full elementarity of this restriction. -/
def restrict {t} (ht : t < D.height i) : Map A t (e.move t) where
  toFun x := ⟨e.J x.val,e.lower (by rw [rank_toZFSet]; exact x.bound)
    (by rwa [rank_toZFSet])⟩
  map_formula' := by
    intro n φ v
    let u : Fin n → Point A (e.move t) := fun k => ⟨e.J (v k).val,
      e.lower (by rw [rank_toZFSet]; exact (v k).bound) (by rwa [rank_toZFSet])⟩
    let w : Fin (n+1) → ZFSet.{u} := Fin.cons t.toZFSet (fun k => (v k).val)
    have bound (k) : (w k).rank < D.height i := by
      refine Fin.cases ?_ (fun a => ?_) k
      · change t.toZFSet.rank < _
        rwa [rank_toZFSet]
      · simpa [w] using (v a).bound.trans ht
    have h := e.preserves (.truth φ) w bound
    change sat A φ t.toZFSet.rank (fun k => w k.succ) ↔
      sat A φ (e.move t) (fun k => e.J (w k.succ)) at h
    simp only [rank_toZFSet,w,Fin.cons_succ] at h
    exact (sat_iff φ u).symm.trans (h.symm.trans (sat_iff φ v))

theorem critical (up : ∀ a, a < q a) (ne : i ≠ j) :
    ∃ p : Index κ, p ≤ i ∧ p.val < e.move p.val ∧
      ∀ x < p.val, e.move x = x := by
  have hi : i.val < D.height i :=
    lt_trans (up i) ((D.above i).trans_le (D.le_height i))
  have label : e.move i.val = j.val := by
    apply (e.preserves .label ![i.val.toZFSet] (by simp [hi])).mp
    exact rank_toZFSet _
  let S := {x : Ordinal.{u} | e.move x ≠ x}
  obtain ⟨x,hx,least⟩ := wellFounded_lt.has_min S
    ⟨i.val,fun eq => ne (Subtype.ext (eq.symm.trans label))⟩
  have xi : x ≤ i.val := le_of_not_gt (least i.val fun eq =>
    ne (Subtype.ext (eq.symm.trans label)))
  have fix (a) (ha : a < x) : e.move a = a := by
    by_contra hn
    exact least a hn ha
  refine ⟨⟨x,xi.trans_lt i.property⟩,xi,?_,fix⟩
  change x < e.move x
  rcases lt_trichotomy x (e.move x) with h|h|h
  · exact h
  · exact (hx h.symm).elim
  · exact ((fix _ h).not_lt (e.increasing h (xi.trans_lt hi))).elim

theorem jump (hk : κ.IsInaccessible) (up : ∀ a, a < q a) {p : Index κ}
    (pi : p ≤ i) (moved : p.val < e.move p.val) : (q p).val < e.move p.val := by
  have room := (D.mono pi).trans (D.le_height i)
  have small : p.val < D.cap p := lt_trans (up p) (D.above p)
  have hp := small.trans_le room
  by_contra! short
  let b : Index κ := ⟨e.move p.val,(e.target hp).trans (D.height_lt hk j)⟩
  have eq := D.same p b moved.le short
  have inside (x : Iio (D.cap p)) : e.move x.val < D.cap p := by
    have hx := x.property.trans_le room
    have bound (k : Fin 2) : (![p.val.toZFSet,x.val.toZFSet] k).rank < D.height i := by
      refine Fin.cases (by simpa using hp) (fun z => ?_) k
      exact Fin.cases (by simpa using hx) (fun a => Fin.elim0 a) z
    have h : inCap D b.val (e.move x.val) := by
      apply (e.preserves .inside _ bound).mp
      exact ⟨p,rank_toZFSet _,by change x.val.toZFSet.rank < _; rw [rank_toZFSet]; exact x.property⟩
    obtain ⟨a,ha,lt⟩ := h
    have ab : a = b := Subtype.ext ha.symm
    rwa [ab,eq] at lt
  let f : Iio (D.cap p) → Iio (D.cap p) := fun x => ⟨_,inside x⟩
  have mono : StrictMono f := fun _ y xy => e.increasing xy (y.property.trans_le room)
  have comm (n) (x : Iio (D.cap p)) : f (D.ops (D.cap p) n x) = D.ops (D.cap p) n (f x) := by
    let y := D.ops (D.cap p) n x
    have bound (k : Fin 3) :
        (![p.val.toZFSet,x.val.toZFSet,y.val.toZFSet] k).rank < D.height i := by
      refine Fin.cases (by simpa using hp) (fun z => ?_) k
      refine Fin.cases (by simpa using x.property.trans_le room) (fun a => ?_) z
      exact Fin.cases (by simpa using y.property.trans_le room) (fun a => Fin.elim0 a) a
    have h : graph D n b.val (e.move x.val) (e.move y.val) := by
      apply (e.preserves (.graph n) _ bound).mp
      change graph D n p.val.toZFSet.rank x.val.toZFSet.rank y.val.toZFSet.rank
      simp only [rank_toZFSet]
      exact ⟨p,rfl,x.property,rfl⟩
    obtain ⟨a,ha,op⟩ := h
    have ab : a = b := Subtype.ext ha.symm
    rw [ab,eq] at op
    exact Subtype.ext op.choose_spec.symm
  exact moved.ne (congrArg Subtype.val (D.rigid p f mono comm ⟨p.val,small⟩)).symm

end Action
end
end Cardinals.GreedyWords.Family
