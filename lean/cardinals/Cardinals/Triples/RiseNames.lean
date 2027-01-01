module

public import Cardinals.Triples.RiseRealization

/-!
# Disjoint names for numbers and positive labels

The numerical array may use *every* slot. In the set language we name
slot i by the code ⟪0,i⟫. In particular ⟪1,j⟫ is always available for a
different sort of name. The search program and the selected history
do not change when the syntax uses these codes.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Language FFL.FirstOrder.Arithmetic.Bootstrapping
open Reflection SetTheory Cardinals.Omega
open scoped FFL.FirstOrder.Bounding Cardinals.Triples.Internal

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    (a : Numeric.Extension n) (Q : Requests M)

def bottom (i : M) := π₁ i = 0 ∧ named a Q ∅ (π₂ i)
def eval (w i : M) := value w (π₂ i)

theorem bottom_def : ℒₒᵣ-predicate (bottom a Q) := by
  have := a.backend.bot_def (a.requests (input a Q)) ∅
  apply Definable.and
  · definability
  apply DefinablePred.comp (P := named a Q ∅)
  infer_instance

theorem eval_def : ℒₒᵣ-function₂[M] eval := by
  have := value_def (M := M)
  apply DefinableFunction₂.comp (F := value)
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  infer_instance

@[simp] theorem bottom_code (i : M) : bottom a Q ⟪0,i⟫ ↔ named a Q ∅ i := by
  simp [bottom]

@[simp] theorem positive_code (i : M) : ¬bottom a Q ⟪1,i⟫ := by
  simp [bottom]

def search {m : ℕ} (pos : Bool) (c b : M) (ρ : Fin m → M)
    (hb : bottom a Q b) (hp : ∀ j, bottom a Q (ρ j)) :
    Request (requests a Q) a.backend.trials ∅ (bottom a Q) eval pos c b ρ := by
  let ticket := a.backend.request (a.requests (input a Q)) ∅ pos c (π₂ b) (pi₂ ∘ ρ)
    hb.2 (fun j => (hp j).2)
  refine ⟨ticket.key,ticket.ready,ticket.write,?_⟩
  intro z hz
  obtain ⟨i,ok,h,l,read⟩ := ticket.read z hz
  refine ⟨⟪0,i⟫,fun kept => (bottom_code a Q _).mpr (ok kept),h,l,?_⟩
  intro w room need package
  simp only [eval,pi₂_pair]
  exact read w room need package

def graphToken (mul : Bool) (i j k : M) :=
  (a.tests (input a Q) ∅ mul).token (π₂ i) (π₂ j) (π₂ k)

variable {a Q} {o : a.backend.Order (a.requests (input a Q)) ∅}
    {X I : Type*} {D : LabelData X I o.Num} {L : D.Cells}
    {U : Names M} {R : M → M → M → Prop} {p : L.rows.Naming U R}

/-- The two facts about the interpretation of tagged names needed below. -/
structure Identifies (o : a.backend.Order (a.requests (input a Q)) ∅)
    {X I : Type*} {D : LabelData X I o.Num} {L : D.Cells}
    (p : L.rows.Naming U R) : Prop where
  names : p.bot = bottom a Q
  label : ∀ i (hi : named a Q ∅ i), D.qnumber (p.label ⟪0,i⟫) = some (o.num i hi)

namespace Identifies
variable (r : Identifies o p)

include r in
theorem raw (i : M) (hi : p.bot i) : bottom a Q i := r.names ▸ hi

include r in
theorem number (i : M) (hi : p.bot i) :
    D.qnumber (p.label i) = some (o.num (π₂ i) (r.raw i hi).2) := by
  have e := r.label _ (r.raw i hi).2
  have eq : ⟪0,π₂ i⟫ = i := by rw [← (r.raw i hi).1,pair_unpair]
  rw [eq] at e
  exact e

def numbers (r : Identifies o p) :
    p.Numbers ((requests a Q).plan a.backend.trials) ∅ where
  tri := o.tri
  nameDef := r.names.symm ▸ bottom_def a Q
  value := eval
  valueDef := eval_def
  origin := by
    intro i hi eq
    apply (o.num_zero (r.raw i hi).2).mp
    exact Option.some.inj ((r.number i hi).symm.trans (eq.symm ▸ L.origin))
  next := by
    intro i j hi hj eq
    apply (o.num_suc (r.raw i hi).2 (r.raw j hj).2).mp
    apply Option.some.inj
    rw [← r.number j hj,eq,L.step _ _ (r.number i hi),o.suc_eq L]
  same := by
    intro i j hi hj eq
    apply (o.num_eq (r.raw i hi).2 (r.raw j hj).2).mp
    apply Option.some.inj
    rw [← r.number i hi,← r.number j hj,eq]
  lt := by
    intro i j hi hj x y hx hy lt
    apply (o.num_lt (r.raw i hi).2 (r.raw j hj).2).mp
    rw [Option.some.inj ((r.number i hi).symm.trans hx),
        Option.some.inj ((r.number j hj).symm.trans hy)]
    exact lt

variable (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]

theorem searches {k : ℕ} (φ : ArithmeticSemisentence k) :
    (r.numbers.tests ind h).Searches φ := by
  intro m sign body _ b ρ hb hp
  rw [show (r.numbers.tests ind h).bot = bottom a Q from r.names]
  exact ⟨search a Q sign ⌜body⌝ b ρ (r.raw b hb) (fun j => r.raw _ (hp j))⟩

end Identifies
end Cardinals.Triples.Selection.Bounded.Store.Rise
end
