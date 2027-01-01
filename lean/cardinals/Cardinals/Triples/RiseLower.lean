module

public import Cardinals.Triples.RiseNames
public import Cardinals.Triples.UnaryTokens

/-!
# Numerical obligations in the reflection argument

Use the selected numerical order for the bottom of the label system.
Once its labels are identified, only two unary filters are needed for
readback. They refer to the compiler tokens, with no assumption about
the arithmetic computed in the interpreted model.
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
    {a : Numeric.Extension n} {Q : Requests M}
    {B : Compiler ℒₛₑₜ (requests a Q) a.backend.trials ∅}
    {hs : a.backend.trials.Open ∅} {d : M}
    {o : a.backend.Order (a.requests (input a Q)) ∅}
    {X I : Type*} {D : LabelData X I o.Num} {L : D.Cells}
    {U : Names M} {R : M → M → M → Prop} {p : L.rows.Naming U R}

/-- These are name identifications and recording requests only. -/
structure Filters (o : a.backend.Order (a.requests (input a Q)) ∅)
    {X I : Type*} {D : LabelData X I o.Num} {L : D.Cells}
    (p : L.rows.Naming U R) (B : Compiler ℒₛₑₜ (requests a Q) a.backend.trials ∅) : Prop
    extends Identifies o p where
  add : FilterRequest p B ⌜plusSpec.resultDef⌝ (graphToken a Q false)
  mul : FilterRequest p B ⌜timesSpec.resultDef⌝ (graphToken a Q true)

namespace Filters
variable (r : Filters o p B) (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World]

section
variable [h.World↓[ℒₛₑₜ] ⊧* 𝗭]

def tests (r : Filters o p B) (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭] :=
  r.numbers.tests ind h

def graph (mul : Bool) :
    GraphTests (requests a Q) a.backend.trials ∅ (r.tests ind h).bot (r.tests ind h).value
      (if mul then (· * ·) else (· + ·)) where
  token := graphToken a Q mul
  decide i j k hi hj hk :=
    (a.tests (input a Q) ∅ mul).decide _ _ _
      (r.raw i hi).2 (r.raw j hj).2 (r.raw k hk).2

theorem arithmetic (read : U.Reads (B.logic hs) R) : (r.tests ind h).Arithmetic :=
  filter_arithmetic hs read rfl (r.numbers.ordered ind h)
    (r.graph ind h false) (r.graph ind h true) r.add r.mul

include r ind in
theorem downward (read : U.Reads (B.logic hs) R) (φ : Reflection.Predicate) (i : M) :
    Holds φ ((p.presents h).image read i) → Holds φ i :=
  (r.arithmetic ind h read).downward hs read (r.searches ind h _) i

end

/-- The original block interface still takes a ZFC model. Numerical
readback above needs only Zermelo set theory. -/
def trials [h.World↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] (read : U.Reads (B.logic hs) R)
    (block : BlockStart B hs d (p.presents h) read) :
    TrialChecks B hs d (p.presents h) read where
  toBlockStart := block
  tests := r.tests ind h
  matrix := (r.arithmetic ind h read).checks
    (Names.Presents.BottomTests.Searches.prepare
      (r.searches ind h _) hs)

end Filters
end Cardinals.Triples.Selection.Bounded.Store.Rise
end
