module

public import Cardinals.Triples.BoundedApplication

/-!
# The order on selected numerical names

Quotient the declared names by supported equality on numerical
trials. Strict comparison needs only a decision for < in each
direction. The existence of a declaration and the absence of a
last declaration in this order suffice for zero and successor.
Use bounded searches with the upper bound chosen before the trial.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection
open scoped FFL.FirstOrder.Bounding

namespace Bounded

/-- The token choice gives support to one side of the decision. -/
theorem Decision.supports_or {Q : Requests M} {T : Trials M} {u pos : M} {p : M → Prop}
    (d : Decision Q T u pos p) (hs : T.Open u) :
    (Q.plan T).Supports u p ∨ (Q.plan T).Supports u (fun w => ¬ p w) := by
  rcases d.cases_of_open hs with hn | hp
  · obtain ⟨h,l,read⟩ := d.decode
    refine .inr ⟨insert d.neg (Q.need ⟪0,d.neg⟫),?_,h,l,?_⟩
    · intro x hx
      rcases mem_bitInsert_iff.mp hx with rfl | hx
      · exact hn
      exact d.ready x hx
    intro w room fit
    obtain ⟨no,old⟩ := T.fits_insert.mp fit
    exact (read w room old).2.mp no
  exact .inl ((d.iff_support hs).mp hp)

namespace Store.Backend

variable {n u : M} {a : Backend n} {Q : Requests M}

/-- Only strict ascent is required, with no prescribed gap. -/
structure Order (a : Backend n) (Q : Requests M) (u : M) : Prop where
  opened : a.trials.Open u
  start : ∃ i, a.bot Q u i
  above : ∀ i, a.bot Q u i → ∃ j, a.bot Q u j ∧
    ((program a.tags Q).plan a.trials).Supports u (fun w => value w i < value w j)
  compare : ∀ i j, a.bot Q u i → a.bot Q u j →
    ((program a.tags Q).plan a.trials).Supports u (fun w => value w i < value w j) ∨
    ((program a.tags Q).plan a.trials).Supports u (fun w => ¬ value w i < value w j)

namespace Order
variable (o : a.Order Q u) {i j k : M}

local notation "sched" => Requests.plan (program a.tags Q) a.trials
local notation "decl" => a.bot Q u

include o in
private theorem search (hi : decl i) {b : M} (hb : decl b) (R : M → M → Prop)
    (φ : ArithmeticSemisentence 2) (hφ : ℬ[<, ℒₒᵣ].Closure φ)
    (spec : ∀ x y : M, (M ⊧/![x,y] φ) ↔ R x y)
    (ex : (sched).Supports u (fun w => ∃ x < value w b, R x (value w i))) :
    ∃ k, decl k ∧ (sched).Supports u (fun w => R (value w k) (value w i)) := by
  obtain ⟨k,hk,sel⟩ := a.select Q o.opened true ⌜φ⌝ b ![i] hb (fun j => by
    obtain rfl := Subsingleton.elim j (0 : Fin 1)
    exact hi)
  refine ⟨k,hk,(sel.and ex).imp fun w h => ?_⟩
  have e : value w ∘ ![i] = ![value w i] := by
    funext j
    obtain rfl := Subsingleton.elim j (0 : Fin 1)
    rfl
  have test (x : M) : hit true ⌜φ⌝ (matrixToVec (value w ∘ ![i])) x ↔ R x (value w i) := by
    rw [e, hit_iff (n := 1) true hφ]
    exact spec _ _
  obtain ⟨x,hx,g⟩ := h.2
  exact (test _).mp (h.1.2 ⟨x,hx,(test _).mpr g⟩).2

include o in
theorem has_zero : ∃ i, decl i ∧ (sched).ReadsAs u value 0 i := by
  obtain ⟨i,hi⟩ := o.start
  obtain ⟨j,hj,lt⟩ := o.above i hi
  exact o.search hi hj (fun x _ => x = 0) “x y. x = 0” (.rel _ _) (by simp)
    (lt.imp fun _ h => ⟨0,zero_le.trans_lt h,rfl⟩)

include o in
theorem has_suc (hi : decl i) :
    ∃ k, decl k ∧ (sched).Supports u (fun w => value w k = value w i + 1) := by
  obtain ⟨j,hj,lt⟩ := o.above i hi
  obtain ⟨k,hk,gt⟩ := o.above j hj
  exact o.search hi hk (fun x y => x = y + 1) “x y. x = y + 1” (.rel _ _) (by simp)
    ((lt.and gt).imp fun _ h => ⟨_,(lt_iff_succ_le.mp h.1).trans_lt h.2,rfl⟩)

include o in
theorem has_pred (hi : decl i) (pos : (sched).Supports u (fun w => 0 < value w i)) :
    ∃ k, decl k ∧ (sched).Supports u (fun w => value w i = value w k + 1) := by
  refine o.search hi hi (fun x y => y = x + 1) “x y. y = x + 1” (.rel _ _) (by simp)
    (pos.imp fun w h => ?_)
  obtain ⟨k,hk⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp h)
  have e : value w i = k+1 := by simpa [add_comm] using hk
  exact ⟨k,by rw [e]; exact lt_add_one _,e⟩

def equiv (_o : a.Order Q u) : Setoid {i // decl i} where
  r i j := (sched).Supports u (fun w => value w i.val = value w j.val)
  iseqv := by
    constructor
    · exact fun _ => ⟨∅,by simp,0,0,fun _ _ _ => rfl⟩
    · exact fun h => h.imp fun _ e => e.symm
    exact fun h g => (h.and g).imp fun _ e => e.1.trans e.2

def Num := Quotient o.equiv

def num (i : M) (hi : decl i) : o.Num := Quotient.mk o.equiv ⟨i,hi⟩

theorem rep (x : o.Num) : ∃ i, ∃ hi : decl i, o.num i hi = x := by
  obtain ⟨⟨i,hi⟩,e⟩ := Quotient.exists_rep (s := o.equiv) x
  exact ⟨i,hi,e⟩

theorem num_eq (hi : decl i) (hj : decl j) :
    o.num i hi = o.num j hj ↔ (sched).Supports u (fun w => value w i = value w j) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem transport_lt {i' j' : M}
    (e : (sched).Supports u (fun w => value w i = value w i'))
    (f : (sched).Supports u (fun w => value w j = value w j'))
    (lt : (sched).Supports u (fun w => value w i < value w j)) :
    (sched).Supports u (fun w => value w i' < value w j') :=
  ((e.and f).and lt).imp fun _ h => by rw [← h.1.1,← h.1.2]; exact h.2

instance : LT o.Num where
  lt := Quotient.lift₂ (s₁ := o.equiv) (s₂ := o.equiv)
    (fun i j => (sched).Supports u (fun w => value w i.val < value w j.val)) fun _ _ _ _ e f =>
      propext ⟨transport_lt e f, transport_lt (o.equiv.iseqv.symm e) (o.equiv.iseqv.symm f)⟩

theorem num_lt (hi : decl i) (hj : decl j) :
    o.num i hi < o.num j hj ↔ (sched).Supports u (fun w => value w i < value w j) := Iff.rfl

theorem tri (x y : o.Num) : x < y ∨ x = y ∨ y < x := by
  obtain ⟨i,hi,rfl⟩ := o.rep x
  obtain ⟨j,hj,rfl⟩ := o.rep y
  rcases o.compare i j hi hj with h | h
  · exact .inl ((o.num_lt hi hj).mpr h)
  rcases o.compare j i hj hi with g | g
  · exact .inr (.inr ((o.num_lt hj hi).mpr g))
  exact .inr (.inl ((o.num_eq hi hj).mpr ((h.and g).imp fun _ e =>
    le_antisymm (le_of_not_gt e.2) (le_of_not_gt e.1))))

theorem irrefl (x : o.Num) : ¬x < x := by
  obtain ⟨i,hi,rfl⟩ := o.rep x
  intro lt
  obtain ⟨_,h⟩ := ((o.num_lt hi hi).mp lt).realize o.opened
  exact _root_.lt_irrefl _ h

theorem trans {x y z : o.Num} (l : x < y) (r : y < z) : x < z := by
  obtain ⟨i,hi,rfl⟩ := o.rep x
  obtain ⟨j,hj,rfl⟩ := o.rep y
  obtain ⟨k,hk,rfl⟩ := o.rep z
  exact (o.num_lt hi hk).mpr ((((o.num_lt hi hj).mp l).and
    ((o.num_lt hj hk).mp r)).imp fun _ e => e.1.trans e.2)

instance : Zero o.Num := ⟨o.num _ o.has_zero.choose_spec.1⟩

theorem num_zero (hi : decl i) : o.num i hi = 0 ↔ (sched).ReadsAs u value 0 i := by
  let j := o.has_zero.choose
  have zero : (sched).Supports u (fun w => value w j = 0) := o.has_zero.choose_spec.2
  rw [show (0 : o.Num) = o.num j o.has_zero.choose_spec.1 from rfl, o.num_eq]
  constructor
  · exact fun h => (Plan.Supports.and h zero).imp fun _ e => e.1.trans e.2
  exact fun h => (Plan.Supports.and h zero).imp fun _ e => e.1.trans e.2.symm

theorem lt_zero (x : o.Num) : ¬x < 0 := by
  obtain ⟨i,hi,rfl⟩ := o.rep x
  obtain ⟨j,hj,eq⟩ := o.rep 0
  intro h
  rw [← eq] at h
  obtain ⟨_,lt,e⟩ := (((o.num_lt hi hj).mp h).and ((o.num_zero hj).mp eq)).realize o.opened
  exact (not_lt_of_ge zero_le) (e ▸ lt)

theorem next (x : o.Num) :
    ∃ y : o.Num, ∀ i j (hi : decl i) (hj : decl j), o.num i hi = x → o.num j hj = y →
      (sched).Supports u (fun w => value w j = value w i + 1) := by
  obtain ⟨k,hk,rfl⟩ := o.rep x
  obtain ⟨l,hl,step⟩ := o.has_suc hk
  refine ⟨o.num l hl,fun i j hi hj ei ej => ?_⟩
  exact ((((o.num_eq hi hk).mp ei).and ((o.num_eq hj hl).mp ej)).and step).imp
    fun _ h => by rw [h.1.1,h.1.2,h.2]

def suc (x : o.Num) : o.Num := (o.next x).choose

theorem num_suc (hi : decl i) (hj : decl j) :
    o.num j hj = o.suc (o.num i hi) ↔ (sched).Supports u (fun w => value w j = value w i + 1) := by
  constructor
  · exact (o.next _).choose_spec i j hi hj rfl
  intro h
  obtain ⟨k,hk,eq⟩ := o.rep (o.suc (o.num i hi))
  have step := (o.next _).choose_spec i k hi hk rfl eq
  exact ((o.num_eq hj hk).mpr ((h.and step).imp fun _ e => e.1.trans e.2.symm)).trans eq

theorem lt_suc (x y : o.Num) : x < o.suc y ↔ x = y ∨ x < y := by
  obtain ⟨i,hi,rfl⟩ := o.rep x
  obtain ⟨j,hj,rfl⟩ := o.rep y
  obtain ⟨k,hk,eq⟩ := o.rep (o.suc (o.num j hj))
  have step := (o.num_suc hj hk).mp eq
  rw [← eq,o.num_lt,o.num_eq,o.num_lt]
  constructor
  · intro h
    have le : (sched).Supports u (fun w => value w i ≤ value w j) :=
      (h.and step).imp fun _ e => lt_succ_iff_le.mp (e.2 ▸ e.1)
    rcases o.compare i j hi hj with lt | no
    · exact .inr lt
    exact .inl ((le.and no).imp fun _ e => le_antisymm e.1 (le_of_not_gt e.2))
  rintro (h | h)
  · exact (h.and step).imp fun _ e => by rw [e.1,e.2]; exact lt_add_one _
  exact (h.and step).imp fun _ e => by rw [e.2]; exact lt_succ_iff_le.mpr e.1.le

theorem zero_or_suc (x : o.Num) : x = 0 ∨ ∃ y, x = o.suc y := by
  rcases o.tri x 0 with lt | eq | gt
  · exact (o.lt_zero x lt).elim
  · exact .inl eq
  obtain ⟨i,hi,rfl⟩ := o.rep x
  obtain ⟨j,hj,zero⟩ := o.rep 0
  rw [← zero] at gt
  have pos : (sched).Supports u (fun w => 0 < value w i) :=
    (Plan.Supports.and ((o.num_zero hj).mp zero) ((o.num_lt hj hi).mp gt)).imp fun _ e => e.1 ▸ e.2
  obtain ⟨k,hk,eq⟩ := o.has_pred hi pos
  exact .inr ⟨_,(o.num_suc hk hi).mpr eq⟩

/-- Any successor satisfying the row law is the one obtained by
bounded searches on declared names. -/
theorem suc_eq {X C : Type*} {D : LabelData X C o.Num} (L : D.Cells) : L.suc = o.suc := by
  funext x
  rcases o.tri (L.suc x) (o.suc x) with lt | eq | gt
  · exact (o.irrefl _ ((L.lt_suc _ _).mpr ((o.lt_suc _ _).mp lt))).elim
  · exact eq
  exact (o.irrefl _ ((o.lt_suc _ _).mpr ((L.lt_suc _ _).mp gt))).elim

/-- Build zero and the next-label map on the label quotient. A
declared numerical name needs a representative. No prescribed
representatives for zero or any successor are needed. -/
def cells {X C : Type*} (D : LabelData X C o.Num)
    (below : C → C → Prop) (upper : ∀ i j, ∃ c, below i c ∧ below j c)
    (tr : ∀ {i j k}, below i j → below j k → below i k)
    (pos : ∀ c, below D.bottom c ↔ c ≠ D.bottom) (least : ∀ c, ¬below c D.bottom)
    (low : ∀ r u v, D.qR r u v → below (D.qcell v) (D.qcell r))
    (unique : ∀ x y, D.cell x = D.bottom → D.cell y = D.bottom →
      D.number x = D.number y → D.Interchange x y)
    (cover : ∀ i (hi : decl i), ∃ x, D.qnumber x = some (o.num i hi)) : D.Cells := by
  have all (m : o.Num) : ∃ x, D.qnumber x = some m := by
    obtain ⟨i,hi,rfl⟩ := o.rep m
    exact cover i hi
  refine ⟨below,upper,tr,pos,least,low,(all 0).choose,(all 0).choose_spec,unique,
    o.suc,o.lt_zero,o.lt_suc,
    (fun x => (all (o.suc ((D.qnumber x).getD 0))).choose),?_⟩
  intro x i eq
  rw [eq]
  exact (all _).choose_spec

/-- Identify numerical observations on a presentation of bottom
labels. This supplies all the label tests of BoundedLabels from
the naming map, without assuming any comparison of arithmetic. -/
def numbers {X C : Type*} {D : LabelData X C o.Num} {L : D.Cells}
    {U : Names M} {R : M → M → M → Prop} (p : L.rows.Naming U R)
    (names : p.bot = decl)
    (lab : ∀ i (hi : decl i), D.qnumber (p.label i) = some (o.num i hi)) :
    p.Numbers sched u where
  tri := o.tri
  nameDef := names.symm ▸ a.bot_def Q u
  value := value
  valueDef := value_def
  origin := by
    intro i hi eq
    rw [names] at hi
    apply (o.num_zero hi).mp
    exact Option.some.inj ((lab i hi).symm.trans (eq.symm ▸ L.origin))
  next := by
    intro i j hi hj eq
    rw [names] at hi hj
    apply (o.num_suc hi hj).mp
    apply Option.some.inj
    rw [← lab j hj,eq,L.step _ _ (lab i hi),o.suc_eq L]
  same := by
    intro i j hi hj eq
    rw [names] at hi hj
    apply (o.num_eq hi hj).mp
    apply Option.some.inj
    rw [← lab i hi,← lab j hj,eq]
  lt := by
    intro i j hi hj x y hx hy lt
    rw [names] at hi hj
    apply (o.num_lt hi hj).mp
    rw [Option.some.inj ((lab i hi).symm.trans hx),
        Option.some.inj ((lab j hj).symm.trans hy)]
    exact lt

end Order
end Store.Backend
end Bounded
end Cardinals.Triples.Selection
end
