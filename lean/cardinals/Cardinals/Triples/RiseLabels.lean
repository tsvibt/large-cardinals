module

public import Cardinals.Triples.RiseNames

/-!
# Constructing the label quotient from a raw ternary test

Numerical arguments of the test are trial values. Other arguments
are codes for positive labels. Support defines the ternary reading
on qualified codes. Equal numbers are interchangeable in all three
positions by intersection of supports.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Language Classical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M} {I : Type*}

def arg (w x : M) := if π₁ x = 0 then ⟪0,eval w x⟫ else ⟪1,x⟫

theorem arg_def : ℒₒᵣ-function₂[M] arg := by
  have := eval_def (M := M)
  have d : ℒₒᵣ-relation₃[M] (fun t w x =>
      (π₁ x = 0 → t = ⟪0,eval w x⟫) ∧ (π₁ x ≠ 0 → t = ⟪1,x⟫)) := by definability
  apply d.of_iff
  intro v
  change v 0 = arg (v 1) (v 2) ↔ _
  by_cases h : π₁ (v 2) = 0 <;> simp [arg,h]

/-- A trial test on values and positive codes. No quotient,
well-foundedness or set-theoretic predicates are required here. -/
structure Raw (a : Numeric.Extension n) (Q : Requests M) (I : Type*) where
  qual : M → Prop
  qualDef : ℒₒᵣ-predicate qual
  first : I
  cell : M → I
  below : I → I → Prop
  upper : ∀ i j, ∃ c, below i c ∧ below j c
  trans : ∀ {i j k}, below i j → below j k → below i k
  positive : ∀ c, below first c ↔ c ≠ first
  least : ∀ c, ¬below c first
  numbers : ∀ x, qual x ∧ cell x = first ↔ bottom a Q x
  tag : ∀ x, qual x → π₁ x = 0 → cell x = first
  test : M → M → M → M → Prop
  defined : ℒₒᵣ-relation₄ test
  low : ∀ x y z, qual x → qual y → qual z →
    ((requests a Q).plan a.backend.trials).Supports ∅
      (fun w => test w (arg w x) (arg w y) (arg w z)) → below (cell z) (cell x)

namespace Raw
variable (d : Raw a Q I) (o : a.backend.Order (a.requests (input a Q)) ∅)

def rel (x y z : M) := ((requests a Q).plan a.backend.trials).Supports ∅ (fun w => d.test w (arg w x) (arg w y) (arg w z))

theorem rel_def : ℒₒᵣ-relation₃ d.rel := by
  have := arg_def (M := M)
  have := d.defined
  let R := fun p w : M =>
    d.test w (arg w (π₁ p)) (arg w (π₁ (π₂ p))) (arg w (π₂ (π₂ p)))
  have dr : ℒₒᵣ-relation R := by unfold R; definability
  have dp := ((requests a Q).plan a.backend.trials).supports_def ∅ dr
  have f : ℒₒᵣ-relation₃[M] (fun x y z => ((requests a Q).plan a.backend.trials).Supports ∅ (R ⟪x,y,z⟫)) := by
    apply DefinablePred.comp (P := fun p => ((requests a Q).plan a.backend.trials).Supports ∅ (R p))
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  simp only [R,pi₁_pair,pi₂_pair] at f
  exact f

def data : LabelData {x // d.qual x} I o.Num where
  bottom := d.first
  cell x := d.cell x
  number x := if h : d.cell x = d.first then
    o.num (π₂ x.val) ((d.numbers _).mp ⟨x.property,h⟩).2 else 0
  R x y z := d.rel x y z

theorem num {x : M} (hx : bottom a Q x) :
    (d.data o).number ⟨x,((d.numbers x).mpr hx).1⟩ = o.num (π₂ x) hx.2 := by
  simp only [data,dite_eq_left ((d.numbers x).mpr hx).2]

private theorem sub {x y : M} (eq : ((requests a Q).plan a.backend.trials).Supports ∅ (fun w => arg w x = arg w y))
    (f : M → M → Prop) :
    ((requests a Q).plan a.backend.trials).Supports ∅ (fun w => f w (arg w x)) ↔ ((requests a Q).plan a.backend.trials).Supports ∅ (fun w => f w (arg w y)) :=
  ⟨fun u => (eq.and u).imp fun _ e => e.1 ▸ e.2,
    fun u => (eq.and u).imp fun _ e => e.1.symm ▸ e.2⟩

theorem unique (x y : {x // d.qual x}) (hx : d.cell x = d.first) (hy : d.cell y = d.first)
    (eq : (d.data o).number x = (d.data o).number y) : (d.data o).Interchange x y := by
  have bx := (d.numbers _).mp ⟨x.property,hx⟩
  have by' := (d.numbers _).mp ⟨y.property,hy⟩
  have e := (o.num_eq bx.2 by'.2).mp (((d.num o bx).symm.trans eq).trans (d.num o by'))
  have same : ((requests a Q).plan a.backend.trials).Supports ∅ (fun w => arg w x.val = arg w y.val) :=
    e.imp fun w he => by simp only [arg,bx.1,by'.1,ite_true,eval,he]
  intro u v
  exact ⟨sub same (fun w z => d.test w z (arg w u) (arg w v)),
    sub same (fun w z => d.test w (arg w u) z (arg w v)),
    sub same (fun w z => d.test w (arg w u) (arg w v) z)⟩

def cells : (d.data o).Cells := by
  refine o.cells (d.data o) d.below d.upper d.trans d.positive d.least ?_ (d.unique o) ?_
  · intro r u v
    obtain ⟨x,rfl⟩ := (d.data o).surj r
    obtain ⟨y,rfl⟩ := (d.data o).surj u
    obtain ⟨z,rfl⟩ := (d.data o).surj v
    exact d.low _ _ _ x.property y.property z.property
  intro i hi
  have b := (bottom_code a Q i).mpr hi
  obtain ⟨hq,hc⟩ := (d.numbers _).mpr b
  refine ⟨(d.data o).mk ⟨_,hq⟩,((d.data o).qnumber_bottom (x := ⟨_,hq⟩) hc).trans ?_⟩
  rw [d.num o b]
  simp only [pi₂_pair]

def label (x : M) := if h : d.qual x then (d.data o).mk ⟨x,h⟩ else (d.cells o).zero

theorem label_mk {x : M} (h : d.qual x) : d.label o x = (d.data o).mk ⟨x,h⟩ := dite_eq_left h

theorem cover (z : (d.data o).Label) : ∃ x, d.qual x ∧ d.label o x = z := by
  obtain ⟨x,rfl⟩ := (d.data o).surj z
  exact ⟨x,x.property,d.label_mk o x.property⟩

theorem number {x : M} (b : bottom a Q x) :
    (d.data o).qnumber (d.label o x) = some (o.num (π₂ x) b.2) := by
  obtain ⟨hq,hc⟩ := (d.numbers _).mpr b
  rw [d.label_mk o hq,(d.data o).qnumber_bottom (x := ⟨_,hq⟩) hc,d.num o b]

end Raw
end Cardinals.Triples.Selection.Bounded.Store.Rise
end
