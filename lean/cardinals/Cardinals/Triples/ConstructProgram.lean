module

public import Cardinals.Triples.CatalogueTransfer
public import Cardinals.Triples.CatalogueClosure
public import Cardinals.Triples.ConstructOps

/-! A finite list of absolute operations, with instructions for ordinals,
prefix ranges and prefix graphs. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open OrdinalRun Catalogue

set_option maxHeartbeats 3400000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A finite tag dispatches to an operation. After the list is exhausted
the instruction returns the entire history, as an ordered graph. -/
def dispatch : List Operation → Program
  | [] => “g b c d x. x = g”
  | op :: rest => “g b c d x.
      (!isEmpty d ∧ ∃ u v, !value.dfn u g b ∧ !value.dfn v g c ∧ !(op.form) u v x) ∨
      (¬!isEmpty d ∧ ∃ t, !sUnion.dfn t d ∧ !(dispatch rest) g b c t x)”

def program (ops : List Operation) : Program :=
  “g b c d x. (!isEmpty d ∧ x = b) ∨
    (¬!isEmpty d ∧ ∃ t, !sUnion.dfn t d ∧
      ((!isEmpty t ∧ !range.dfn x g) ∨
       (¬!isEmpty t ∧ ∃ u, !sUnion.dfn u t ∧ !(dispatch ops) g b c u x)))”

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem dispatch_nil (g b c d x : V) :
    (V ⊧/![g,b,c,d,x] (dispatch [])) ↔ x = g := by simp [dispatch]

theorem dispatch_cons (op : Operation) (ops : List Operation) (g b c d x : V) :
    (V ⊧/![g,b,c,d,x] (dispatch (op :: ops))) ↔
      (d = ∅ ∧ V ⊧/![g ‘ b,g ‘ c,x] op.form) ∨
      (d ≠ ∅ ∧ V ⊧/![g,b,c,⋃ˢ d,x] (dispatch ops)) := by
  simp [dispatch]

theorem program_iff (ops : List Operation) (g b c d x : V) :
    (V ⊧/![g,b,c,d,x] (program ops)) ↔
      (d = ∅ ∧ x = b) ∨ (d ≠ ∅ ∧
        ((⋃ˢ d = ∅ ∧ x = range g) ∨
         (⋃ˢ d ≠ ∅ ∧ V ⊧/![g,b,c,⋃ˢ (⋃ˢ d),x] (dispatch ops)))) := by
  simp [program]

theorem dispatch_total (ops : List Operation) (g b c d : V) :
    ∃! x, V ⊧/![g,b,c,d,x] (dispatch ops) := by
  induction ops generalizing d with
  | nil => simp [dispatch_nil]
  | cons op ops ih =>
    by_cases h : d = ∅
    · simpa [dispatch_cons,h] using op.total (g ‘ b) (g ‘ c)
    simpa [dispatch_cons,h] using ih (⋃ˢ d)

theorem deterministic (ops : List Operation) : Deterministic V (program ops) := by
  intro g _ b _ c _ d _
  by_cases h : d = ∅
  · simp [program_iff,h]
  by_cases k : ⋃ˢ d = ∅
  · simp [program_iff,h,k]
  simpa [program_iff,h,k] using dispatch_total ops g b c (⋃ˢ (⋃ˢ d))

variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

theorem dispatch_move (ops : List Operation) (g b c d x : W)
    (h : W ⊧/![g,b,c,d,x] (dispatch ops)) :
    Q ⊧/![i g,i b,i c,i d,i x] (dispatch ops) := by
  induction ops generalizing d with
  | nil => rw [dispatch_nil] at h ⊢; exact congrArg i h
  | cons op ops ih =>
    rw [dispatch_cons] at h ⊢
    rw [← p.empty_eq,p.injective.eq_iff,← p.value_eq,← p.value_eq,← map_union p]
    rcases h with ⟨e,h⟩ | ⟨e,h⟩
    · exact .inl ⟨e,op.move p _ _ _ h⟩
    exact .inr ⟨fun t => e (p.injective t),ih _ h⟩

theorem preserved (ops : List Operation) : Preserved i (program ops) := by
  intro g _ b _ c _ d _ x h
  rw [program_iff] at h ⊢
  simp only [← p.empty_eq,← map_union p,← p.range_eq,ne_eq,p.injective.eq_iff]
  exact h.imp id (And.imp_right (Or.imp_right (And.imp_right (dispatch_move p ops _ _ _ _ _))))

end Cardinals.Triples.Construct
end
