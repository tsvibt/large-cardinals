module

public import Mathlib.Data.Set.Finite.Lattice

/-! Finite generation, U1 of the upper audit. The ambient labels may be
infinite. There is no requirement that the operation be associative,
distributive, or even right absorbing at the designated element. -/
@[expose] public section
namespace Cardinals.Triples

universe u v

variable {α : Type u} {β : Type v}

/-- The values of finite terms with a constant and generators in `S`. -/
inductive Generated (e : α) (op : α → α → α) (S : Set α) : α → Prop
  | unit : Generated e op S e
  | gen {x : α} : x ∈ S → Generated e op S x
  | mul {x y : α} : Generated e op S x → Generated e op S y → Generated e op S (op x y)

def FiniteGeneration (e : α) (op : α → α → α) : Prop :=
  ∀ S : Set α, S.Finite → Set.Finite {x | Generated e op S x}

namespace Generated

variable {e : α} {op : α → α → α} {S : Set α} {x y z : α}

/-- Project the *whole* generated algebra to the smaller width. -/
theorem project {f : α → β} {u : β} {act : β → β → β}
    (hf : f e = u) (hm : ∀ a b, f (op a b) = act (f a) (f b)) (h : Generated e op S x) :
    Generated u act (f '' S) (f x) := by
  induction h with
  | unit => rw [hf]; exact .unit
  | gen hx => exact .gen (Set.mem_image_of_mem f hx)
  | mul _ _ ih jh => rw [hm]; exact .mul ih jh

/-- A path ending at any descendant, with no steps out of the identity. -/
inductive Path (e : α) (op : α → α → α) (S : Set α) : α → α → Prop
  | here {x : α} : Path e op S x x
  | next {x y b : α} : x ≠ e → Generated e op S b →
      Path e op S (op x b) y → Path e op S x y

theorem Path.extend (p : Path e op S x y) (hy : y ≠ e) (hz : Generated e op S z) :
    Path e op S x (op y z) := by
  induction p with
  | here => exact .next hy hz .here
  | next h b _ ih => exact .next h b (ih hy)

/-- If the left factor is the identity, use the right subterm's path. -/
theorem reached (unit_left : ∀ y, op e y = y) (h : Generated e op S x) :
    ∃ a ∈ insert e S, Path e op S a x := by
  induction h with
  | unit => exact ⟨e, Set.mem_insert _ _, .here⟩
  | gen hx => exact ⟨_, Set.mem_insert_of_mem _ hx, .here⟩
  | @mul x y _ hy ih jh =>
    by_cases hx : x = e
    · rw [hx, unit_left]
      exact jh
    obtain ⟨a, ha, p⟩ := ih
    exact ⟨a, ha, p.extend hx hy⟩

/-- A well-founded, finitely branching path tree has finite range. -/
theorem finite_paths {R : α → α → Prop} (wf : WellFounded R)
    (descend : ∀ a, a ≠ e → ∀ b, R (op a b) a)
    (branch : ∀ a, a ≠ e → (op a '' {b | Generated e op S b}).Finite)
    (a : α) : Set.Finite {x | Path e op S a x} := by
  induction a using wf.induction with
  | h a ih =>
    by_cases ha : a = e
    · apply (Set.finite_singleton a).subset
      intro x hx
      cases hx with
      | here => exact rfl
      | next h _ _ => exact (h ha).elim
    have hs := (branch a ha).biUnion (t := fun c => {x | Path e op S c x}) (by
      rintro _ ⟨b, _, rfl⟩
      exact ih _ (descend a ha b))
    apply (hs.insert a).subset
    intro x hx
    cases hx with
    | here => exact Set.mem_insert _ _
    | @next _ _ b _ hb p =>
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨_, ⟨b, hb, rfl⟩, p⟩)

theorem finite_of_finite_rows {R : α → α → Prop} (unit_left : ∀ y, op e y = y)
    (wf : WellFounded R) (descend : ∀ a, a ≠ e → ∀ b, R (op a b) a)
    (hs : S.Finite)
    (branch : ∀ a, a ≠ e → (op a '' {b | Generated e op S b}).Finite) :
    Set.Finite {x | Generated e op S x} := by
  apply ((hs.insert e).biUnion (t := fun a => {x | Path e op S a x})
    (fun a _ => finite_paths wf descend branch a)).subset
  intro x hx
  obtain ⟨a, ha, p⟩ := reached unit_left hx
  exact Set.mem_iUnion₂.mpr ⟨a, ha, p⟩

end Generated

/-- Each proper row factors through some strictly smaller width. The
projection is a homomorphism. The response map need not be one. -/
structure FilterFamily (ι : Type v) (A : ι → Type u) where
  before : ι → ι → Prop
  wf_width : WellFounded before
  e : (i : ι) → A i
  op : (i : ι) → A i → A i → A i
  unit_left : ∀ i y, op i (e i) y = y
  child : (i : ι) → A i → A i → Prop
  wf_child : ∀ i, WellFounded (child i)
  descend : ∀ i x, x ≠ e i → ∀ y, child i (op i x y) x
  factor : ∀ i x, x ≠ e i → ∃ j, before j i ∧ ∃ (project : A i → A j) (reply : A j → A i),
    project (e i) = e j ∧
    (∀ a b, project (op i a b) = op j (project a) (project b)) ∧
    (∀ b, op i x b = reply (project b))

/-- Induct on width first, then on the original well-founded trees.
In particular the proof of finite branching never uses finiteness of
the algebra at the current width. -/
theorem FilterFamily.finiteGeneration {ι : Type v} {A : ι → Type u}
    (F : FilterFamily ι A) (i : ι) : FiniteGeneration (F.e i) (F.op i) := by
  induction i using F.wf_width.induction with
  | h i ih =>
    intro S hs
    apply Generated.finite_of_finite_rows (F.unit_left i) (F.wf_child i) (F.descend i) hs
    intro x hx
    obtain ⟨j, hj, π, L, he, hm, hL⟩ := F.factor i x hx
    have proj := ih j hj _ (hs.image π)
    apply (proj.image L).subset
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨π y, Generated.project he hm hy, (hL y).symm⟩

end Cardinals.Triples
