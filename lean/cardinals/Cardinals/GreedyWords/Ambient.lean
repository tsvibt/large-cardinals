module

public import Cardinals.GreedyWords.Table

/-! List increasing maps of closed prefixes, then admit only copying rows.
Only strict predecessors of a row name enter its admission test. -/

@[expose] public section

namespace Cardinals.GreedyWords
noncomputable section
open Classical
variable {α : Type*} [LinearOrder α]

def Increasing (q : α) (f : α → α) : Prop :=
  ∀ x y, x < y → y ≤ q → f x < f y

def Copies (T : Table α) (q : α) (f : α → α) : Prop :=
  ∀ x ≤ q, ∀ y ≤ q, ∀ z ≤ q, T x y = some z ↔ T (f x) (f y) = some (f z)

def Rich (T : Table α) : Prop :=
  ∀ q f, Increasing q f → Copies T q f → ∃ a, ∀ x ≤ q, T a x = some (f x)

/-- An enumeration (repetitions allowed) and boundedness of images of
proper closed prefixes. These are purely size/order hypotheses. -/
structure Room (α : Type*) [LinearOrder α] where
  height : α → α
  entry : α → α → α
  lists : ∀ q f, Increasing q f → ∃ i, height i = q ∧ ∀ x ≤ q, entry i x = f x
  bounded : ∀ i (g : α → α), ∃ a, ∀ j ≤ i, g j < a

variable [WellFoundedLT α]

namespace Room
variable (r : Room α)

def name : α → α :=
  wellFounded_lt.fix (C := fun _ : α => α) fun i prev =>
    (r.bounded i (fun j => if e : j < i then prev j e
      else max (r.height i) (r.entry i (r.height i)))).choose

theorem spec (i : α) :
    ∀ j ≤ i, (if j < i then r.name j else max (r.height i) (r.entry i (r.height i))) <
      r.name i := by
  intro j hj
  conv => rhs; unfold name; rw [WellFounded.fix_eq]
  exact (r.bounded i (fun j => if j < i then r.name j
      else max (r.height i) (r.entry i (r.height i)))).choose_spec j hj

theorem strict : StrictMono r.name := by
  intro j i ji
  simpa [ji] using r.spec i j ji.le

def proposal : Table α := fun a x =>
  if e : ∃ i, r.name i = a then
    if Increasing (r.height e.choose) (r.entry e.choose) ∧ x ≤ r.height e.choose
    then some (r.entry e.choose x) else none
  else none

theorem at_name (i x : α) : r.proposal (r.name i) x =
    if Increasing (r.height i) (r.entry i) ∧ x ≤ r.height i then some (r.entry i x)
    else none := by
  have e : ∃ j, r.name j = r.name i := ⟨i, rfl⟩
  rw [proposal, dite_eq_left e, r.strict.injective e.choose_spec]

theorem source {a x u : α} (e : r.proposal a x = some u) :
    ∃ i, r.name i = a ∧ Increasing (r.height i) (r.entry i) ∧ x ≤ r.height i ∧
      r.entry i x = u := by
  unfold proposal at e
  split at e
  · rename_i p
    split at e
    · rename_i h
      exact ⟨_, p.choose_spec, h.1, h.2, Option.some.inj e⟩
    · contradiction
  · contradiction

theorem below {a x u : α} (e : r.proposal a x = some u) : x < a ∧ u < a := by
  obtain ⟨i, rfl, inc, hx, rfl⟩ := r.source e
  have lt : max (r.height i) (r.entry i (r.height i)) < r.name i := by
    simpa using r.spec i i le_rfl
  refine ⟨hx.trans_lt (lt_of_le_of_lt (le_max_left _ _) lt), ?_⟩
  have last := lt_of_le_of_lt (le_max_right _ _) lt
  rcases hx.eq_or_lt with h | h
  · rwa [h]
  · exact (inc _ _ h le_rfl).trans last

def accepts (a : α) (T : Table α) : Prop :=
  ∀ x y z u v w, r.proposal a x = some u → r.proposal a y = some v →
    r.proposal a z = some w → (T x y = some z ↔ T u v = some w)

def table : Table α :=
  wellFounded_lt.fix (C := fun _ : α => α → Option α) fun a prev =>
    if r.accepts a (fun x => if e : x < a then prev x e else fun _ => none)
    then r.proposal a else fun _ => none

theorem permanent (a : α) :
    r.table a = if r.accepts a r.table then r.proposal a else fun _ => none := by
  let prior : Table α := fun x => if x < a then r.table x else fun _ => none
  have same : r.accepts a prior ↔ r.accepts a r.table := by
    constructor <;> intro h x y z u v w e f g
    · simpa [prior, (r.below e).1, (r.below e).2] using h x y z u v w e f g
    · simp only [prior, (r.below e).1, (r.below e).2, ite_true]
      exact h x y z u v w e f g
  rw [← same]
  conv => lhs; unfold table; rw [WellFounded.fix_eq]
  rfl

theorem admitted {a x u : α} (e : r.table a x = some u) :
    r.accepts a r.table ∧ r.proposal a x = some u := by
  rw [r.permanent] at e
  split at e
  · exact ⟨by assumption, e⟩
  · contradiction

theorem laws : Laws r.table where
  below e := r.below (r.admitted e).2
  inc e f l := by
    obtain ⟨i, rfl, inc, _, rfl⟩ := r.source (r.admitted e).2
    obtain ⟨j, eq, _, hy, rfl⟩ := r.source (r.admitted f).2
    obtain rfl := r.strict.injective eq
    exact inc _ _ l hy
  copy e f g := (r.admitted e).1 _ _ _ _ _ _ (r.admitted e).2 (r.admitted f).2 (r.admitted g).2

theorem rich : Rich r.table := by
  intro q f inc copy
  obtain ⟨i, rfl, same⟩ := r.lists q f inc
  have rise : Increasing (r.height i) (r.entry i) := by
    intro x y xy hy
    rw [same x (xy.le.trans hy), same y hy]
    exact inc x y xy hy
  have graph (x u : α) : r.proposal (r.name i) x = some u ↔ x ≤ r.height i ∧ f x = u := by
    rw [r.at_name]
    by_cases h : x ≤ r.height i <;> simp [rise, h, same]
  have yes : r.accepts (r.name i) r.table := by
    intro x y z u v w e g h
    obtain ⟨hx, rfl⟩ := (graph _ _).mp e
    obtain ⟨hy, rfl⟩ := (graph _ _).mp g
    obtain ⟨hz, rfl⟩ := (graph _ _).mp h
    exact copy x hx y hy z hz
  refine ⟨r.name i, fun x hx => ?_⟩
  rw [r.permanent, ite_eq_left yes]
  exact (graph _ _).mpr ⟨hx, rfl⟩

end Room
end
end Cardinals.GreedyWords
