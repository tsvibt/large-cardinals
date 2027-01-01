module

public import Cardinals.Triples.PhysicalOrder
public import Cardinals.Triples.RiseAtoms

/-!
# Raw labels on the selected cells

A positive label ⟪1,j,i⟫ consists of a cell slot j and a separate row
index i. The qualification and the actual reading still have to be
implemented. This construction supplies the order, numerical names
and both lower-argument guards for any such arithmetic implementation.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Language Classical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M}

def slot (x : M) := π₁ (π₂ x)

/-- Arguments of the reading are already tagged by Rise.arg. -/
def lower (w u r : M) := π₁ u = 0 ∨ below w (saved w (slot (π₂ u))) (saved w (slot (π₂ r)))

theorem lower_def : ℒₒᵣ-relation₃[M] lower := by
  have := below_def (M := M)
  have := saved_def (M := M)
  unfold lower slot
  apply Definable.or
  · definability
  apply DefinableRel₃.comp (P := below)
  · infer_instance
  all_goals apply DefinableFunction₂.comp (F := saved) <;> definability

structure Reading (M : Type*) [ORingStructure M] where
  accept : M → Prop
  acceptDef : ℒₒᵣ-predicate accept
  read : M → M → M → M → Prop
  readDef : ℒₒᵣ-relation₄ read

namespace Reading

variable (r : Reading M) (d : Slots a Q)

def qual (x : M) := Rise.bottom a Q x ∨ π₁ x = 1 ∧ d.named (slot x) ∧ r.accept x

theorem qual_def : ℒₒᵣ-predicate (r.qual d) := by
  have := Rise.bottom_def a Q
  have := d.defined
  have := r.acceptDef
  unfold qual slot
  definability

def cell (d : Slots a Q) (x : M) : d.Index :=
  if h : π₁ x = 1 ∧ d.named (slot x) then some ⟨slot x,h.2⟩ else none

theorem numbers (x : M) : r.qual d x ∧ cell d x = none ↔ Rise.bottom a Q x := by
  constructor
  · rintro ⟨b | ⟨tag,name,_⟩,c⟩
    · exact b
    simp [cell,tag,name] at c
  intro b
  exact ⟨.inl b,by simp [cell,b.1]⟩

def test (w x y z : M) :=
  π₁ x = 1 ∧ lower w y x ∧ lower w z x ∧ r.read w x y z

theorem test_def : ℒₒᵣ-relation₄ r.test := by
  have := lower_def (M := M)
  have := r.readDef
  unfold test
  definability

theorem low {x u : M} (hx : r.qual d x) (hu : r.qual d u)
    (p : ((Rise.requests a Q).plan a.backend.trials).Supports ∅
      (fun w => π₁ (Rise.arg w x) = 1 ∧ lower w (Rise.arg w u) (Rise.arg w x)))
    (hs : a.backend.trials.Open ∅) : d.lt (cell d u) (cell d x) := by
  rcases hx with b | ⟨tag,name,_⟩
  · obtain ⟨w,first,_⟩ := p.realize hs
    simp [Rise.arg,b.1] at first
  unfold cell
  rw [dite_eq_left (show π₁ x = 1 ∧ d.named (slot x) from ⟨tag,name⟩)]
  rcases hu with b | ⟨t,m,_⟩
  · rw [dite_eq_right (by simp [b.1])]
    trivial
  rw [dite_eq_left ⟨t,m⟩]
  apply p.imp
  intro w ok
  simpa [lower,Rise.arg,tag,t] using ok.2

def raw (hs : a.backend.trials.Open ∅) : Rise.Raw a Q d.Index where
  qual := r.qual d
  qualDef := r.qual_def d
  first := none
  cell := cell d
  below := d.lt
  upper := d.upper
  trans := d.trans
  positive := d.positive
  least := d.least
  numbers := r.numbers d
  tag _ _ h := by simp [cell,h]
  test := r.test
  defined := r.test_def
  low _ _ _ hx _ hz p := r.low d hx hz (p.imp (fun _ h => ⟨h.1,h.2.2.1⟩)) hs

theorem left_low (hs : a.backend.trials.Open ∅) {x y z : M}
    (hx : r.qual d x) (hy : r.qual d y) (p : (r.raw d hs).rel x y z) :
    d.lt (cell d y) (cell d x) :=
  r.low d hx hy (p.imp fun _ h => ⟨h.1,h.2.1⟩) hs

end Reading
end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end
