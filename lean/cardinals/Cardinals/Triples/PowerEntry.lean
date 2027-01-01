module

public import Cardinals.Triples.PowerInstall
public import Cardinals.Triples.NamedRecord

/-!
# Preserve a record between a lower argument and a fixed collector
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable {A : Trial V} {F₀ F₁ : Page V} {R : V → V → Prop} {ar : ℒₒᵣ-relation R}
    {C : Condition V m s} {args : Args V s n} {g : Word A}
def under (w u v : V) := ¬leq w (boundary v) (π₁ u)

/-- u and v supply the levels for the new boundary and top. -/
structure Gap (A : Trial V) (T l r : V) : Prop where
  room : ∃ u v, usable A T u ∧ usable A T v ∧ ¬leq A.w (π₁ u) (base A.w) ∧
    ¬leq A.w (π₁ v) (base A.w) ∧ under A.w l u ∧ under A.w u v ∧ under A.w v r

structure Between (A : Trial V) (D m c : V) (args : Args V s n) (x y : V) (F₀ : Page V) : Prop where
  formula : formulaOf F₀.codes m = c
  depth : depthOf F₀.codes m = n
  params : args.uses D F₀.names (tupleOf F₀.entries m)
  out : labelOf F₀.entries m = zget F₀.names s
  valid : usable A F₀.col (labelOf F₀.entries m)
  names : Names A s F₀.col F₀.names
  low : under A.w (zget F₀.names x) (labelOf F₀.entries m)
  high : under A.w (labelOf F₀.entries m) (zget F₀.names y)

theorem Between.carry (ent : Between A D m c args x y F₀) (hx : x < s) (hy : y < s)
    (go : Shift A D (m+1) (s+1) F₀ F₁ g) : Between A D m c args x y F₁ := by
  have old := go.restrict (lt_add_one m).le (lt_add_one s).le
  have codes := go.codes m (lt_add_one m)
  obtain ⟨q,a⟩ := go.ledger m (lt_add_one m)
  rw [ent.depth] at q
  constructor
  · unfold formulaOf
    rw [codes]
    exact ent.formula
  · unfold depthOf
    rw [codes]
    exact ent.depth
  · rw [q]
    exact Args.send ent.params old.names
  · rw [a,go.names s (lt_add_one s),ent.out]
  · rw [a]
    exact go.move.label ent.valid
  · intro i hi
    rw [old.names i hi]
    exact go.move.label (ent.names i hi)
  · rw [a,old.names x hx]
    exact go.move.lower ent.valid (ent.names x hx) ent.low
  rw [a,old.names y hy]
  exact go.move.lower (ent.names y hy) ent.valid ent.high

def inside (C : Condition V m s) (c : V) (args : Args V s n) (hx : x < s) (hy : y < s) :
    Condition V (m+1) (s+1) :=
  (C.more (lt_add_one m).le (lt_add_one s).le).both
    ⟨fun A D _ F₀ => Between A D m c args x y F₀,fun go ent => ent.carry hx hy go⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
