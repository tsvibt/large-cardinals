module

public import Cardinals.Triples.RiseLabels

/-!
# Arithmetic names for internally well-founded labels

The serial-row test quantifies over qualified codes, so it also
detects rows with externally nonstandard witnesses. Pull back along
the quotient map before restricting the domain to well-founded names.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise.Raw
open Language Classical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M} {I : Type*}
    (d : Raw a Q I) (o : a.backend.Order (a.requests (input a Q)) ∅)
    {x y z : M}

def edge (z x y : M) :=
  d.rel y z x ∨ bottom a Q x ∧ bottom a Q y ∧
    (requests a Q).chosen a.backend.trials ∅ (a.ltToken (π₂ x) (π₂ y))

theorem edge_def (z : M) : ℒₒᵣ-relation (d.edge z) := by
  have := d.rel_def
  have := bottom_def a Q
  have := a.ltToken_def
  have := ((requests a Q).plan a.backend.trials).selected_def ∅
  unfold edge Requests.chosen
  definability

theorem qnum_iff (hx : d.qual x) (i : o.Num) :
    (d.data o).qnumber (d.label o x) = some i ↔
    ∃ b : bottom a Q x, o.num (π₂ x) b.2 = i := by
  constructor
  · intro e
    have low := ((d.data o).bottom_iff _).mpr ⟨_,e⟩
    rw [d.label_mk o hx] at low
    have b := (d.numbers _).mp ⟨hx,low⟩
    exact ⟨b,Option.some.inj ((d.number o b).symm.trans e)⟩
  rintro ⟨b,rfl⟩
  exact d.number o b

theorem edge_iff (hz : d.qual z) (zero : d.label o z = (d.cells o).zero)
    (hx : d.qual x) (hy : d.qual y) :
    d.edge z x y ↔ (d.cells o).rows.E (d.label o x) (d.label o y) := by
  have er : d.rel y z x ↔ (d.data o).qR (d.label o y) (d.cells o).zero (d.label o x) := by
    rw [← zero,d.label_mk o hx,d.label_mk o hy,d.label_mk o hz]
    exact Iff.rfl
  apply or_congr er
  constructor
  · rintro ⟨bx,by',lt⟩
    exact ⟨_,_,d.number o bx,d.number o by',(o.num_lt bx.2 by'.2).mpr
      (((a.lt (input a Q) ∅ bx.2 by'.2).iff_support o.opened).mp lt)⟩
  rintro ⟨i,j,hi,hj,lt⟩
  obtain ⟨bx,rfl⟩ := (d.qnum_iff o hx i).mp hi
  obtain ⟨by',rfl⟩ := (d.qnum_iff o hy j).mp hj
  exact ⟨bx,by',((a.lt (input a Q) ∅ bx.2 by'.2).iff_support o.opened).mpr
    ((o.num_lt bx.2 by'.2).mp lt)⟩

def serial (z r : M) :=
  ∀ x, d.qual x → d.edge z x r → ∃ y, d.qual y ∧ d.edge z y r ∧ d.edge z y x

theorem serial_def (z : M) : ℒₒᵣ-predicate (d.serial z) := by
  have := d.qualDef
  have := d.edge_def z
  unfold serial
  definability

theorem serial_iff (hz : d.qual z) (zero : d.label o z = (d.cells o).zero) {r : M}
    (hr : d.qual r) : d.serial z r ↔ (d.cells o).rows.Serial (d.label o r) := by
  constructor
  · intro f u he
    obtain ⟨x,hx,rfl⟩ := d.cover o u
    obtain ⟨y,hy,yr,yx⟩ := f x hx ((d.edge_iff o hz zero hx hr).mpr he)
    exact ⟨_,(d.edge_iff o hz zero hy hr).mp yr,(d.edge_iff o hz zero hy hx).mp yx⟩
  intro f x hx he
  obtain ⟨v,vr,vx⟩ := f _ ((d.edge_iff o hz zero hx hr).mp he)
  obtain ⟨y,hy,rfl⟩ := d.cover o v
  exact ⟨y,hy,(d.edge_iff o hz zero hy hr).mpr vr,(d.edge_iff o hz zero hy hx).mpr vx⟩

def domain (x : M) := d.qual x ∧ (d.cells o).rows.WF (d.label o x)

theorem domain_def : ℒₒᵣ-predicate (d.domain o) := by
  obtain ⟨z,hz,zero⟩ := d.cover o (d.cells o).zero
  have := d.qualDef
  have := d.edge_def z
  have := d.serial_def z
  have p : ℒₒᵣ-predicate[M] (fun x => d.qual x ∧
      ∀ r, d.qual r → d.edge z x r → ¬d.serial z r) := by definability
  apply p.of_iff
  intro v
  constructor
  · rintro ⟨hx,wf⟩
    exact ⟨hx,fun r hr e bad => wf _ ((d.edge_iff o hz zero hx hr).mp e)
      ((d.serial_iff o hz zero hr).mp bad)⟩
  rintro ⟨hx,f⟩
  refine ⟨hx,fun u e bad => ?_⟩
  obtain ⟨r,hr,rfl⟩ := d.cover o u
  exact f r hr ((d.edge_iff o hz zero hx hr).mpr e) ((d.serial_iff o hz zero hr).mpr bad)

def names : Names M where
  name := d.domain o
  defined := d.domain_def o
  base := (d.cover o (d.cells o).zero).choose
  named := by
    obtain ⟨hq,e⟩ := (d.cover o (d.cells o).zero).choose_spec
    refine ⟨hq,?_⟩
    rw [e]
    exact Rows.wf_of_members (fun x h => ((d.cells o).empty x h).elim)

def atomic (r x y : M) :=
  if r = 0 then (d.cells o).rows.Same (d.label o x) (d.label o y)
  else (d.cells o).rows.Has (d.label o x) (d.label o y)

def naming : (d.cells o).rows.Naming (d.names o) (d.atomic o) where
  label := d.label o
  valid _ hx := hx.2
  cover z hz := by
    obtain ⟨x,hx,rfl⟩ := d.cover o z
    exact ⟨x,⟨hx,hz⟩,rfl⟩
  equal _ _ := by simp only [atomic,ite_true]
  member _ _ := by simp [atomic]

theorem identifies (k : RowChecks (d.cells o) (requests a Q) a.backend.trials ∅) :
    Identifies o (d.naming o) where
  names := by
    funext x
    apply propext
    change (d.domain o x ∧ (d.data o).qcell (d.label o x) = d.first) ↔ _
    constructor
    · rintro ⟨⟨hq,_⟩,hc⟩
      rw [d.label_mk o hq] at hc
      exact (d.numbers x).mp ⟨hq,hc⟩
    intro b
    obtain ⟨hq,hc⟩ := (d.numbers _).mpr b
    have eq : (d.data o).qcell (d.label o x) = d.first := by rw [d.label_mk o hq]; exact hc
    exact ⟨⟨hq,(k.bottom o.opened).wf (k.codes o.opened) eq⟩,eq⟩
  label := by
    intro i hi
    have e := d.number o ((bottom_code a Q i).mpr hi)
    simp only [pi₂_pair] at e
    exact e

end Cardinals.Triples.Selection.Bounded.Store.Rise.Raw
end
