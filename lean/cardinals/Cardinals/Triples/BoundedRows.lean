module

public import Cardinals.Triples.BoundedLabels

/-!
# From graph and witness requests to comparison on rows

Addition and multiplication each need a family of records on
ordered pairs. No records of the verification matrix or of its
quantified subformulas are used.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

variable {X C N : Type*} [Zero N] [LT N] {D : LabelData X C N}
    {L : D.Cells} {Q : Requests M} {T : Trials M} {u : M}
    {U : Names M} {R : M → M → M → Prop} {p : L.rows.Naming U R}

open Cardinals.Omega
open scoped Cardinals.Triples.Internal
namespace Bounded
variable {h : L.rows.Codes} [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : U.Presents R h.World} {d : s.BottomTests (Q.plan T) u}

structure GraphRequest (h : L.rows.Codes) [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : U.Presents R h.World} (d : s.BottomTests (Q.plan T) u) (op : M → M → M) where
  tests : GraphTests Q T u d.bot d.value op
  request : ∀ j, d.bot j → ∀ b (hb : L.rows.WF b), h.obj b hb = SetTheory.prod ω ω →
    ∀ c, L.rows.Low c b → c ≠ D.bottom →
      Q.Provides T u L c (fun _ z => pairFilter h d tests j b z)

theorem GraphRequest.record {op : M → M → M} (g : GraphRequest (L := L) h d op)
    (hs : T.Open u) (o : d.Ordered) : d.Recorded op := by
  apply recorded hs o g.tests
  intro j hj b hb eq c l
  exact L.row fun hc => (g.request j hj b hb eq c l hc).record hs

/-- These checks concern selected labels, individual numerical tokens
and two graph filters. The bound and parameter names supplied to
a search may be chosen after the graph filters have been recorded. -/
structure RowArithmetic (h : L.rows.Codes) [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    (ind : L.Induction) (p : L.rows.Naming U R) (Q : Requests M) (T : Trials M) (u : M) where
  numbers : p.Numbers (Q.plan T) u
  add : GraphRequest (L := L) h (numbers.tests ind h) (· + ·)
  mul : GraphRequest (L := L) h (numbers.tests ind h) (· * ·)
  search : (numbers.tests ind h).Searches (Verification.matrix syntaxTests.partialTrue).val

namespace RowArithmetic
variable {ind : L.Induction} (z : RowArithmetic h ind p Q T u)

theorem arithmetic (hs : T.Open u) : (z.numbers.tests ind h).Arithmetic :=
  let o := z.numbers.ordered ind h
  o.arithmetic (z.add.record hs o) (z.mul.record hs o)

theorem matrix (hs : T.Open u) : (z.numbers.tests ind h).Checks syntaxTests.partialTrue :=
  (z.arithmetic hs).checks (Names.Presents.BottomTests.Searches.prepare z.search hs)

include z in
theorem readback (hs : T.Open u) {A : Logic ℒₛₑₜ M} (a : U.Reads A R)
    (n : M) (hit : ∃ y, Witness ((p.presents h).image a n) y) : Holds syntaxTests.partialTrue n :=
  (z.numbers.tests ind h).readback a hs (z.matrix hs) n hit

end RowArithmetic
end Bounded

end Cardinals.Triples.Selection
end
