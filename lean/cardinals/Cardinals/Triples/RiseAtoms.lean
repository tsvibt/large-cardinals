module

public import Cardinals.Triples.RiseDomain

/-!
# Pulling equality and membership back to arithmetic

Bisimulations and the witnesses to membership are label codes.
All quantifiers in the two fixed atomic tests can therefore be
pulled back to the source model, even at nonstandard parameters.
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

private def fixCode (z x : M) := if d.qual x then x else z

private theorem fixDef (z : M) : ℒₒᵣ-function₁ (d.fixCode z) := by
  have := d.qualDef
  have f : ℒₒᵣ-relation (fun y x => (d.qual x → y = x) ∧ (¬d.qual x → y = z)) := by
    definability
  apply f.of_iff
  intro v
  change v 0 = d.fixCode z (v 1) ↔ _
  by_cases h : d.qual (v 1) <;> simp [fixCode,h]

private theorem fixSpec {z : M} (hz : d.qual z) (e : d.label o z = (d.cells o).zero) (x : M) :
    d.qual (d.fixCode z x) ∧ d.label o (d.fixCode z x) = d.label o x := by
  by_cases h : d.qual x
  · simp [fixCode,h]
  simp only [fixCode,ite_eq_right h,hz,true_and,e]
  simp [label,h]

def E (x y : M) := (d.cells o).rows.E (d.label o x) (d.label o y)
def G (x y z : M) := (d.cells o).rows.G (d.label o x) (d.label o y) (d.label o z)

theorem E_def : ℒₒᵣ-relation (d.E o) := by
  obtain ⟨z,hz,e⟩ := d.cover o (d.cells o).zero
  have := d.fixDef z
  have := d.edge_def z
  have p : ℒₒᵣ-relation (fun x y => d.edge z (d.fixCode z x) (d.fixCode z y)) := by definability
  apply p.of_iff
  intro v
  obtain ⟨hx,ex⟩ := d.fixSpec o hz e (v 0)
  obtain ⟨hy,ey⟩ := d.fixSpec o hz e (v 1)
  exact (ex ▸ ey ▸ (d.edge_iff o hz e hx hy).symm :
    (d.cells o).rows.E (d.label o (v 0)) (d.label o (v 1)) ↔ _)

theorem G_def : ℒₒᵣ-relation₃ (d.G o) := by
  obtain ⟨z,hz,e⟩ := d.cover o (d.cells o).zero
  have := d.fixDef z
  have := d.rel_def
  have p : ℒₒᵣ-relation₃ (fun x y u =>
      d.rel (d.fixCode z x) (d.fixCode z y) (d.fixCode z u)) := by definability
  apply p.of_iff
  intro v
  obtain ⟨hx,ex⟩ := d.fixSpec o hz e (v 0)
  obtain ⟨hy,ey⟩ := d.fixSpec o hz e (v 1)
  obtain ⟨hu,eu⟩ := d.fixSpec o hz e (v 2)
  change d.G o (v 0) (v 1) (v 2) ↔ _
  unfold G
  rw [← ex,← ey,← eu,d.label_mk o hx,d.label_mk o hy,d.label_mk o hu]
  exact Iff.rfl

private theorem every (f : (d.data o).Label → Prop) :
    (∀ x, f x) ↔ ∀ i, f (d.label o i) := by
  refine ⟨fun h i => h _,fun h x => ?_⟩
  obtain ⟨i,_,rfl⟩ := d.cover o x
  exact h i

private theorem someCode (f : (d.data o).Label → Prop) :
    (∃ x, f x) ↔ ∃ i, f (d.label o i) := by
  refine ⟨?_,fun ⟨i,h⟩ => ⟨_,h⟩⟩
  rintro ⟨x,h⟩
  obtain ⟨i,_,rfl⟩ := d.cover o x
  exact ⟨i,h⟩

def matching (r x y : M) :=
  (d.cells o).rows.Match ((d.cells o).rows.G (d.label o r)) (d.label o x) (d.label o y)

theorem matching_def : ℒₒᵣ-relation₃ (d.matching o) := by
  have := d.E_def o
  have := d.G_def o
  have p : ℒₒᵣ-relation₃ (fun r x y =>
    (∀ u, d.E o u x → ∃ v, d.E o v y ∧ d.G o r u v) ∧
    (∀ v, d.E o v y → ∃ u, d.E o u x ∧ d.G o r u v)) := by definability
  apply p.of_iff
  intro v
  change d.matching o (v 0) (v 1) (v 2) ↔ _
  simp only [matching,Rows.Match,d.every o,d.someCode o,E,G]

def bisim (r : M) := (d.cells o).rows.Bisim (d.label o r)

theorem bisim_def : ℒₒᵣ-predicate (d.bisim o) := by
  have := d.G_def o
  have := d.matching_def o
  have p : ℒₒᵣ-predicate (fun r => ∀ x y, d.G o r x y → d.matching o r x y) := by definability
  apply p.of_iff
  intro r
  simp only [bisim,Rows.Bisim,d.every o,G,matching]

def same (x y : M) := (d.cells o).rows.Same (d.label o x) (d.label o y)

theorem same_def : ℒₒᵣ-relation (d.same o) := by
  have := d.G_def o
  have := d.bisim_def o
  have p : ℒₒᵣ-relation (fun x y => ∃ r, d.G o r x y ∧ d.bisim o r) := by definability
  apply p.of_iff
  intro v
  change d.same o (v 0) (v 1) ↔ _
  simp only [same,Rows.Same,d.someCode o,G,bisim]

def has (x y : M) := (d.cells o).rows.Has (d.label o x) (d.label o y)

theorem has_def : ℒₒᵣ-relation (d.has o) := by
  have := d.E_def o
  have := d.same_def o
  have p : ℒₒᵣ-relation (fun x y => ∃ z, d.E o z y ∧ d.same o x z) := by definability
  apply p.of_iff
  intro v
  change d.has o (v 0) (v 1) ↔ _
  simp only [has,Rows.Has,d.someCode o,E,same]

theorem atomic_def : ℒₒᵣ-relation₃ (d.atomic o) := by
  have := d.same_def o
  have := d.has_def o
  have p : ℒₒᵣ-relation₃[M] (fun r x y =>
    (r = 0 → d.same o x y) ∧ (r ≠ 0 → d.has o x y)) := by definability
  apply p.of_iff
  intro v
  change d.atomic o (v 0) (v 1) (v 2) ↔ _
  by_cases h : v 0 = 0 <;> simp [atomic,same,has,h]

end Cardinals.Triples.Selection.Bounded.Store.Rise.Raw
end
