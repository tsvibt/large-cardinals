> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/POWER.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# An arithmetic presentation of basic set theory from F

The main theorem is [Profile.arithmetic_bst_in_model](Cardinals/Triples/PowerSeparation.lean).
It belongs to the namespace
`Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw`.
The hypothesis on the arithmetic structure V is exactly PA plus the original F.

## Statement and scope

For every internal N and s, the theorem gives one arithmetic predicate P on V,
a definable domain of canonical names in V and a definable binary membership
relation on those names. Arithmetic definitions may use parameters. There is a
bijection from this domain to a quotient satisfying the Foundation library's
**BasicSetTheory** (BST), preserving and reflecting membership. This includes
logical equality, Empty Set, Extensionality, Pairing, Union, Power Set,
Infinity and Foundation.

The same P supplies compositional satisfaction with a budget M at least N + 1,
and [uniform separation](CLAUSES.md) through N on raw names. Tag 1 gives the
raw membership relation E. For the BST conclusion, tag 0 tests numerical
successor, with the successor in the first position. The numeral addresses
through s receive their expected atomic readings. N and s can be nonstandard.

The quotient also satisfies separation for any predicate Q whose pullback to
well-founded names is given by an internal raw unary formula of code at most N
with a coded parameter array. See `TranslatedSeparation`. There is a hypothesis
identifying Q with that reading on **all** well-founded representatives. The
[Separation proof](SEPARATION.md) now supplies a uniform translation and proves
representative invariance for all required internal matrices.

This is a semantic theorem about every arithmetic model of PA + F. The quotient
is well-founded in the sense of the interpreted Foundation axiom. No external
well-foundedness of its membership relation is asserted. BST omits the
Separation and Replacement schemes. The theorem does not yet prove the
arithmetic reflection sentence for Z, ZF or a large-cardinal theory.

## One bound for every subset

[power_in_model](Cardinals/Triples/PowerLower.lean) works for any supplied
arithmetic relation R. For each x there is a row y satisfying both conditions.

* Every z in y has all its literal members in x.
* If every literal member of t belongs to x, some z in y has exactly the
  same literal members as t.

The choice of y precedes t. The same y works for every code and parameter
array in the separation budget, by `PowerFragment.uniform`. The stronger
`power_with_history` also preserves a prescribed legal initial record history.

Here is how the order of choices is obtained.

1. [SavedPast](Cardinals/Triples/SavedPast.lean) replaces alignment with two
   requirements used in saving a record. Its face starts at or below the
   parameter origin and has the required position at the current column.
   Alignment implies these conditions. [PowerFace](Cardinals/Triples/PowerFace.lean)
   reuses an earlier face, and [PowerExtend](Cardinals/Triples/PowerExtend.lean)
   inserts a record between specified old names without changing old signs.
2. Fix x. [PowerTower](Cardinals/Triples/PowerTower.lean) installs three truth
   records. The last is a collector y. The other two leave room for a later
   record above x and below y. Complete the signed decisions for this tower.
3. Given any t in that completion, lock the signs on a stage containing x, y
   and t. Insert the conjunction of membership in x with membership in t.
   The record uses t even if t was named much later than y. Descent puts
   every member of x in reading range. [PowerCopies](Cardinals/Triples/PowerCopies.lean)
   proves that the record has exactly the intersection's members and lies in y.
4. [PowerInner](Cardinals/Triples/PowerInner.lean) transfers the existential
   assertion about a copy back to the tower completion, using the old signs.
   Now every t works for that same y. [PowerOuter](Cardinals/Triples/PowerOuter.lean)
   transfers the entire assertion that such a y exists back to the original
   structure. [PowerRows](Cardinals/Triples/PowerRows.lean) uses separation
   to discard any extraneous rows.

## Bisimulation using only unary rows

[PowerBasis](Cardinals/Triples/PowerBasis.lean) lists the seven separation tests
used here. [PowerSyntax](Cardinals/Triples/PowerSyntax.lean) and
[PowerSyntaxBind](Cardinals/Triples/PowerSyntaxBind.lean) give one code and
one sufficient budget for each fixed formula before any parameters are chosen.

Inside a transitive row b, let x and y agree on r when for every t in r,
x belongs to t iff y belongs to t. Call r stable on b when any two points in b
agreeing on r have their members matched in both directions by agreement on r.
Write x ~ y if some b containing x and y has such a stable family r on which
they agree. The definition uses ordinary quantification over names.

The key lemma is [World.coinduct](Cardinals/Triples/PowerCoinduction.lean).
Suppose H matches members in both directions along each of its pairs. Choose a
transitive b containing the pair of interest. Separate from the power row of b
the H-invariant subrows, meaning those which never split an H-pair in b.
Call this family r. Then H-pairs in b agree on r. To see that r is stable,
fix i and consider the test

    D(i) = {u in b | some member of u agrees with i on r}.

D(i) is invariant. Matching along H carries a witnessing member to a member
with the same profile, since b is transitive. Hence a copy of D(i) lies in r.
If i belongs to x, then x passes this test. Any y agreeing with x passes it
as well, giving the required match in y. Reversing x and y gives the other
direction. This proof uses no binary relation codes or ordered pairs.

[PowerEquivalence](Cardinals/Triples/PowerEquivalence.lean) applies this lemma
to equality of literal rows, composition of ~ with itself, and the relation
of having members matched by ~. This proves equivalence and extensionality.
Membership on representatives means equivalence to a literal member.
[PowerFoundation](Cardinals/Triples/PowerFoundation.lean) calls a point good
when every row containing it has a minimal member. Goodness is inherited
by members and preserved by ~. For Foundation, restrict the class of points
equivalent to a member of x to a transitive region containing x and take
a minimal point there.

[PowerSets](Cardinals/Triples/PowerSets.lean) pulls a subset y of x back to
the literal members of x equivalent to some member of y. This pullback is
equivalent to y, and the power row supplies a copy. All members of the power
row are good whenever x is good. [PowerQuotient](Cardinals/Triples/PowerQuotient.lean)
descends the results to actual equality in the quotient of good names.

## Infinity and arithmetic presentation

[PowerNumber](Cardinals/Triples/PowerNumber.lean) proves that advancing a single
edge makes the successor of a present number available. The proof uses equality
of the two heights in certified trials. [PowerSerial](Cardinals/Triples/PowerSerial.lean)
carries the locks along this edge. A usable successor conflicts with the negative
sign of the existential, so the selected structure has a successor name.

A numerical name x is one with some y satisfying the arithmetic atom A(y,x).
Zero is numerical and any such y is also numerical. On a common realization
the members of y are precisely the lower numbers. [PowerOrdinal](Cardinals/Triples/PowerOrdinal.lean)
shows that x belongs to y, every member of x belongs to y, and every remaining
member of y has exactly the literal members of x.

A saved existential record contains precisely the numerical names. Take its
good part. It contains zero and is closed under successor because goodness
passes to members and is preserved by equality of literal rows. This gives
[Infinity](Cardinals/Triples/PowerInfinity.lean) without first needing induction
for all numerical names. [bst_in_model](Cardinals/Triples/PowerBST.lean) combines
the construction with the earlier budget bounds. [PowerArithmetic](Cardinals/Triples/PowerArithmetic.lean)
uses arithmetic least witnesses to present the quotient on canonical names.

## From BST to Z

[Separation and consistency](SEPARATION.md) supplies the internal translation,
bounded truth, and proof soundness for Z. It proves the consistency lower bound
in PA. Arithmetic readback remains open. The inductive row above may contain
extra elements. Its construction does not identify it with the least inductive
set. For ZF, the collection argument also remains open.

## Verification

Use the pinned project setup from [README](README.md#run-it). Run
`bash check.sh` and then `bash check-power.sh --replay`. The focused check
covers the new modules and the three changed saved-record modules. Both
audits allow only `propext`, `Classical.choice` and `Quot.sound`.
