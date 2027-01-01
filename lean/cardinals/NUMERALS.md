> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/NUMERALS.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: none. Not peer reviewed.

# From Full-Domain Triples to arithmetic in the quotient

This part of the proof starts with [Separation for Z](SEPARATION.md),
embeds the source arithmetic as an initial segment of the interpreted
arithmetic and reduces reflection to representing sections of **one fixed
ternary numerical test**. [The construction of the sections](Z-REFLECTION.md)
now completes the PA proof of F → R(Z).

The two main entry points are [failure](Cardinals/Triples/NumEscape.lean)
and [lower_of_sections](Cardinals/Triples/NumCriterion.lean). Both are in
`Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom`.
The statement of F and the proof and reflection predicates are unchanged.

## What the construction already gives

Let M be a model of PA + F. Fix a bound D on the proof code, a bound k
on standard axioms and an initial reserve s for numerical addresses.

1. [bst_wired](Cardinals/Triples/WireBST.lean) retains the common
   realizations of the same selection used for the basic set axioms.
   [The reversed successor test](Cardinals/Triples/NumCases.lean) supplies
   a predecessor whenever a numerical name has a member. The well-founded
   numerical names form a row. A [minimal counterexample](Cardinals/Triples/NumInduction.lean)
   gives induction when the counterexamples have a row. This proves
   [leastness](Cardinals/Triples/NumLeast.lean) and [equality with ω](Cardinals/Triples/NumOmega.lean).
2. [arithmetic_sound](Cardinals/Triples/NumModel.lean) validates all internal
   Z proofs through D on this same quotient. For k above all standard
   numerals, it also gives all standard Z axioms. [Unbounded.complete](Cardinals/Triples/NumUnbounded.lean)
   shows that these source models suffice for PA provability. Its compactness
   argument adapts Foundation's arithmetic nonstandard model construction.
3. The [internal numeral code](Cardinals/Triples/NumDenotes.lean) denotes the
   intended value for every n ≤ s, including nonstandard n. The [fixed
   application lemma](Cardinals/Triples/NumApplication.lean) turns the actual
   proof conclusion into truth of the fixed formula at that value.
4. Write Q for the quotient's ω. Iterating the [selected successor](Cardinals/Triples/NumIterate.lean)
   inside M gives a map j from all of M to Q. On any sufficiently wide
   [common sample](Cardinals/Triples/NumValues.lean), the names of j(i)
   through any prescribed bound have exactly the values i. Comparing on
   one sample shows [initiality](Cardinals/Triples/NumInitial.lean). The
   standard formula graphs and PA induction give [addition and multiplication](Cardinals/Triples/NumOperations.lean).
   The resulting [embedding](Cardinals/Triples/NumEmbedding.lean) extends
   the literal interpretation on the reserve.
5. By [bounded satisfaction absoluteness](Cardinals/Triples/NumAbsolute.lean),
   M satisfies the partial truth predicate at n iff there is a witness in Q
   at j(n) bounded by some j(b). The matrix code is bounded by the sentence
   code. The witness is the one part that could lie outside the image.

## What failure would require

Suppose PA does not prove F → R(Z). The [failure theorem](Cardinals/Triples/NumEscape.lean)
then supplies one source M, one sentence code n, one internal Z proof and
one nonstandard lower bound k. M regards the sentence as false. For **every**
reserve s ≥ n there is an interpretation of Z with a witness y above j(m)
for every m in M. The interpretation, y and its name i can vary with s.

For fixed s one name i works for all m. Given m there is a width r such
that at every width u ≥ r, every height demand and every length demand,
samples exist and every such sample reads i as a value greater than m.
This was a necessary condition for failure. The proof below and the
[new construction](Z-REFLECTION.md) now rule out the hypothesis that PA
fails to prove the implication.

## A sufficient condition using one test

Compare [supply_base](Cardinals/Triples/NumLower.lean) and
[SectionSupply](Cardinals/Triples/NumCriterion.lean). For each requested
lower bound on the reserve and formula budget, the former already gives a
quotient of the required kind and a proper filter L of pages whose widths
eventually exceed each prescribed bound. For each x in Q choose a numerical
name. Write p_G(x) for its reading on page G. [Projection](Cardinals/Triples/NumProjection.lean)
proves eventual agreement for different names of the same x, order,
successor and each j(m). Eventuality always refers to the same filter.

The additional clause is [Sections](Cardinals/Triples/NumProbe.lean). For each
y in Q, some binary relation R_y definable with parameters in the quotient
must satisfy, for all u and v in Q,

    R_y(u,v)  ↔  for L-eventually every G, query(p_G(y), p_G(u), p_G(v)).

Only one choice of quotient and filter for each requested bound is needed.
The section condition involves the following [fixed arithmetic test](Cardinals/Triples/WireQuery.lean) in M.

| Inputs | Condition for query(y,u,v) |
| --- | --- |
| u = 0 | No i < v passes the signed bounded test packed in y |
| 0 < u ≤ v | v = u + y |
| v < u | u = v·y + v + 1 |

In the first row, y codes the pair of a sign tag and a pair of a formula
code and parameter vector. Zero asks for a satisfying instance. A nonzero
tag asks for a counterexample. The test uses Foundation's actual pairing,
vector encoding and bounded satisfaction relation. Lean proves that the
test is arithmetically definable.

**Why sections suffice.** First use the section for y at (x+1, x+y+1).
The order comparison selects the middle branch and successor commutes with
projection. Separation gives the set of x where addition agrees. Induction
in Q proves agreement everywhere. Now use (x·y+x+1, x). The last branch
tests multiplication using the addition agreement just proved. [NumDecode](Cardinals/Triples/NumDecode.lean)
checks this order of dependencies. The test never needs a trial value for
an input pair before the operations have been justified.

The operations then preserve [pairing and vectors](Cardinals/Triples/NumVector.lean)
on common pages. The zero branch gives a set of bounds b for which eventually
there is no successful search below p_G(b). If Q has no witness below a
given bound, [induction up to that bound](Cardinals/Triples/NumSearch.lean)
shows that the bound belongs to this set. The successor step checks just
one more candidate. If Q has a witness, its own name works. [Syntax induction](Cardinals/Triples/NumTransfer.lean)
gives eventual agreement for the bounded matrix. A single page now
[returns a source witness](Cardinals/Triples/NumReadback.lean) even if its
quotient witness exceeds the entire image. This uses only finite intersections
in L. The filter need not be an ultrafilter.

**How the condition is met.** The [binary atom](Cardinals/Triples/WireCode.lean)
records successor in one direction and pair codes and query answers in the
other. [One common relation](Cardinals/Triples/WireRelation.lean) represents
this atom. [The section construction](Cardinals/Triples/WireSection.lean)
works for all parameters with the original filter. [WireLower.lean](Cardinals/Triples/WireLower.lean)
applies the criterion to finish the proof.

## Related work and scope

The search found substantial overlap in the methods. It did not establish
priority for the F implication.

- [Van Name](https://arxiv.org/pdf/1812.02761), section 2 and Problem 10.2,
  develops critical points of generalized Laver tables and proposes a
  calibration of hugeness.
- [The earlier Zermelo formalization](https://github.com/hzyhhzy/laver-table-results/tree/1b316bdb78084d207b8644cc2f6c3eb7457d8862/zermelo)
  already constructs an internally well-founded quotient, handles Separation
  and identifies its natural numbers. Its application concerns failure of
  classical period unboundedness in a model of Z with true arithmetic Π₁ sentences.
- [Hu](https://hexagonmath.org/pdf/2612.03816v1), Theorem A and sections 5,
  8 and 9, and the [Lean development](https://github.com/Rogerhu12/laver-reflection)
  connect classical period unboundedness to reflection. The common trial
  method, induction on numerical names and arithmetic transfer have clear
  precedents there. See also [the earlier adaptation notes](CUT-TRUTH.md).

Hu uses one row shifting an arbitrarily long chain. In [F](TRIPLES.md#the-finite-question),
reflexivity gives L_x³(x) = e for every original row. Different triples may
use different rows. This rules out using the same long orbit directly.
It leaves open indirect reductions and equivalent formulations in the literature.

## Reproduce

Use the [pinned setup](README.md#run-it) in the Lean project directory.

```bash
bash check.sh
bash check-numerals.sh --replay
bash check-wire.sh --replay
```

[NumAudit.lean](NumAudit.lean) checks the transitive axiom dependencies.
The numerals replay covers PowerBST and the 32 numerical modules.
The wire replay covers the 32 numerical modules together with 19 modules
for the common relation and the proof of reflection.
