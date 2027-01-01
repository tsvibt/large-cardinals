module

public import Cardinals.Triples.RowBottom
public import Cardinals.Triples.SelectionRecords

/-!
# Reading rows off the selected ternary relation

The row of a positive label y reads the pairs (zero,x) in its record.
At the bottom the row of a number consists of smaller numbers.
The numerical sort is independent of the ambient PA domain.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Selection

variable {X C : Type*}

namespace LabelData
variable {N : Type*} [Zero N] [LT N] {D : LabelData X C N}

omit [Zero N] [LT N] in
theorem bottom_iff (D : LabelData X C N) (x : D.Label) :
    D.qcell x = D.bottom ↔ ∃ i, D.qnumber x = some i := by
  obtain ⟨x,rfl⟩ := D.surj x
  constructor
  · exact fun h => ⟨_,D.qnumber_bottom h⟩
  rintro ⟨i,h⟩
  by_contra hn
  rw [D.qnumber_other hn] at h
  contradiction

/-- No identification of either the label sort or the bottom with
the ambient natural numbers is assumed. -/
structure Cells (D : LabelData X C N) where
  below : C → C → Prop
  upper : ∀ i j, ∃ c, below i c ∧ below j c
  trans : ∀ {i j k}, below i j → below j k → below i k
  positive : ∀ c, below D.bottom c ↔ c ≠ D.bottom
  least : ∀ c, ¬below c D.bottom
  low : ∀ r u v, D.qR r u v → below (D.qcell v) (D.qcell r)
  zero : D.Label
  origin : D.qnumber zero = some 0
  unique : ∀ x y : X, D.cell x = D.bottom → D.cell y = D.bottom →
    D.number x = D.number y → D.Interchange x y
  suc : N → N
  lt_zero : ∀ i : N, ¬i < 0
  lt_suc : ∀ i j, i < suc j ↔ i = j ∨ i < j
  next : D.Label → D.Label
  step : ∀ x i, D.qnumber x = some i → D.qnumber (next x) = some (suc i)

namespace Cells
variable (L : D.Cells) {x y r : D.Label} {c : C}

theorem zero_cell : D.qcell L.zero = D.bottom := (D.bottom_iff _).mpr ⟨_,L.origin⟩

include L in
theorem same_number {i : N} (hx : D.qnumber x = some i) (hy : D.qnumber y = some i) :
    x = y := by
  obtain ⟨u,rfl⟩ := D.surj x
  obtain ⟨v,rfl⟩ := D.surj y
  have hu : D.cell u = D.bottom := (D.bottom_iff _).mpr ⟨_,hx⟩
  have hv : D.cell v = D.bottom := (D.bottom_iff _).mpr ⟨_,hy⟩
  rw [D.qnumber_bottom hu] at hx
  rw [D.qnumber_bottom hv] at hy
  exact (D.bottom_eq L.unique hu hv).mpr (Option.some.inj (hx.trans hy.symm))

def edge (x y : D.Label) := D.qR y L.zero x ∨
  ∃ i j, D.qnumber x = some i ∧ D.qnumber y = some j ∧ i < j

theorem at_bottom {i : N} (hy : D.qnumber y = some i) :
    L.edge x y ↔ ∃ j, D.qnumber x = some j ∧ j < i := by
  constructor
  · rintro (g | ⟨j,k,hx,hk,t⟩)
    · have lo := L.low _ _ _ g
      rw [(D.bottom_iff _).mpr ⟨_,hy⟩] at lo
      exact (L.least _ lo).elim
    obtain rfl := Option.some.inj (hk.symm.trans hy)
    exact ⟨j,hx,t⟩
  exact fun ⟨j,hx,t⟩ => .inr ⟨j,i,hx,hy,t⟩

theorem at_positive (hy : D.qcell y ≠ D.bottom) :
    L.edge x y ↔ D.qR y L.zero x := by
  refine ⟨?_,Or.inl⟩
  rintro (g | ⟨_,j,_,p,_⟩)
  · exact g
  exact (hy ((D.bottom_iff _).mpr ⟨j,p⟩)).elim

theorem empty (x : D.Label) : ¬L.edge x L.zero := by
  rw [L.at_bottom L.origin]
  exact fun ⟨_,_,p⟩ => L.lt_zero _ p

theorem successor (hx : D.qcell x = D.bottom) (y : D.Label) :
    L.edge y (L.next x) ↔ y = x ∨ L.edge y x := by
  obtain ⟨i,hi⟩ := (D.bottom_iff _).mp hx
  rw [L.at_bottom (L.step x _ hi),L.at_bottom hi]
  constructor
  · rintro ⟨j,hj,p⟩
    rcases (L.lt_suc j i).mp p with rfl | p
    · exact .inl (L.same_number hj hi)
    exact .inr ⟨j,hj,p⟩
  rintro (rfl | ⟨j,hj,p⟩)
  · exact ⟨_,hi,(L.lt_suc _ _).mpr (.inl rfl)⟩
  exact ⟨_,hj,(L.lt_suc _ _).mpr (.inr p)⟩

def rows : Rows D.Label C where
  cell := D.qcell
  below := L.below
  upper := L.upper
  E := L.edge
  G := D.qR
  down := by
    rintro u v c (g | ⟨i,j,p,q,_⟩) hv
    · exact L.trans (L.low _ _ _ g) hv
    rw [(D.bottom_iff _).mpr ⟨_,p⟩,← (D.bottom_iff _).mpr ⟨_,q⟩]
    exact hv

/-- Only induction along readings of a single positive record. -/
def Induction : Prop :=
  ∀ r, D.qcell r ≠ D.bottom → D.qR r L.zero L.zero →
    (∀ x, D.qcell x = D.bottom → D.qR r L.zero x → D.qR r L.zero (L.next x)) →
    ∀ x, D.qcell x = D.bottom → D.qR r L.zero x

def bottom (ind : L.Induction) : L.rows.Bottom where
  index := D.bottom
  zero := L.zero
  next := L.next
  origin := L.zero_cell
  empty := L.empty
  closed := by
    intro x hx
    obtain ⟨i,t⟩ := (D.bottom_iff _).mp hx
    exact (D.bottom_iff _).mpr ⟨_,L.step x _ t⟩
  successor := fun _ => L.successor
  induction := by
    intro r l e step x hx
    have pos := (L.positive _).mp l
    exact (L.at_positive pos).mpr (ind r pos ((L.at_positive pos).mp e)
      (fun v hv t => (L.at_positive pos).mp (step v hv ((L.at_positive pos).mpr t))) x hx)

theorem row {P : D.Label → Prop}
    (record : c ≠ D.bottom → D.QRecords L.below c (fun _ z => P z)) : L.rows.Row c P := by
  by_cases h : c = D.bottom
  · subst c
    refine ⟨L.zero,L.zero_cell,fun z => iff_of_false (L.empty z) ?_⟩
    exact fun e => L.least _ e.1
  obtain ⟨t,ht,spec⟩ := record h
  refine ⟨t,ht,fun z => ?_⟩
  change L.edge z t ↔ L.below (D.qcell z) c ∧ P z
  rw [L.at_positive (ht.symm ▸ h : D.qcell t ≠ D.bottom),spec,L.zero_cell,and_iff_right
    ((L.positive c).mpr h)]

theorem graph {P : D.Label → D.Label → Prop}
    (record : c ≠ D.bottom → D.QRecords L.below c P) : L.rows.Graph c P := by
  by_cases h : c = D.bottom
  · subst c
    refine ⟨L.zero,L.zero_cell,fun u v => iff_of_false ?_ (fun e => L.least _ e.1)⟩
    intro g
    have low := L.low _ _ _ g
    rw [L.zero_cell] at low
    exact L.least _ low
  exact record h

theorem codes
    (unary : ∀ {P}, L.rows.Unary P → ∀ c, c ≠ D.bottom → D.QRecords L.below c (fun _ z => P z))
    (binary : ∀ {P}, L.rows.Binary P → ∀ c, c ≠ D.bottom → D.QRecords L.below c P) :
    L.rows.Codes :=
  ⟨fun t c => L.row (unary t c),fun t c => L.graph (binary t c)⟩

end Cells
end LabelData
end Cardinals.Triples.Selection
end
