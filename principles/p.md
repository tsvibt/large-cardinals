# P: Bare Triples

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry P and the write-ups under `results/huge/overlapping-triples/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen. The sources also call P "overlapping triples" or "the triple principle".

In short: P asks for finite multiplication tables in which arbitrarily many marked levels can be visited three at a time. It was proposed as a principle for huge cardinals. A later note then gave an elementary construction, so P is no longer a candidate for large cardinal strength. It remains useful as a comparison for [F](f.md).

## Finite statement

Quoted from [the first note on P](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md#1-the-question-on-its-own):

> Take a finite multiplication table with an element $e$ such that
>
> $$
> e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
> $$
>
> Say $x\le y$ if $x*(x*(x*y))=e$. Require this comparison to be a total preorder. Tie elements into levels.
>
> **Can we mark arbitrarily many levels below the level of $e$ so that every three marked levels in increasing order are occupied by**
>
> $$
> x,\quad x*x,\quad x*(x*x)
> $$
>
> **for some $x$?** Different triples may use different $x$.
>
> Reflexivity already gives $x*(x*(x*x))=e$. Every trajectory shown ends at the very next step, even when the number of marked levels is enormous. This is a $\Pi^0_2$ statement. For each $k$, exhibit one finite table and $k$ marks, with all the tests above decidable by finite loops.

**Example from the same source.** Take the classical Laver table of size 32 with the residue 0 as e, and delete row and column 1. Mark levels 0, 1, 2, 4, where the level of a label is the exponent of 2 dividing it. Rows 9, 13, 3 and 2 witness the four triples.

## Definitions

- A **row** of a table is the function L_x(y) = x∗y. **Left distributive** means x∗(y∗z) = (x∗y)∗(x∗z), so each row respects the multiplication.
- A **total preorder** is a ranking that allows ties. Its **levels** are the classes of tied elements. The level of e is the top, written ∞. Each row acts on levels.
- **Π⁰₂** is the form "for every number there is a number passing a mechanical test".
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- An **elementary embedding** j preserves the truth of every first-order formula. Its **critical point** κ is the first ordinal it moves. Write κ₁ = j(κ) and κ₂ = j(j(κ)).
- κ is [**huge**](../definitions/huge.md) if it is the critical point of some j from the universe V into a transitive class M that contains every κ₁-long sequence of its elements. It is [**2-huge**](../definitions/n-huge.md) if this holds with κ₂ in place of κ₁, and [**almost huge**](../definitions/almost-huge.md) or [**almost 2-huge**](../definitions/almost-2-huge.md) if it holds only for all lengths strictly below κ₁ or κ₂. See [Karagila, Large cardinals, §7](https://karagila.org/files/LC-2025.pdf#page=44).
- A function is **primitive recursive** if it can be computed with loops whose lengths are fixed before they start.

## Equivalent description

It is enough to ask for triples of **consecutive** marks. Two overlapping triples p → q → r and q → r → s supply the other two triples on those four marks, and induction gives the rest. See [the precise statement, §1](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md#1-the-precise-statement). It is a step of the construction below and has the same status.

## Origin

Kind of origin: **a large cardinal.** P was extracted from a huge embedding j. Its critical point κ moves to λ = j(κ) and then to j(λ). Applying one embedding to another gives a left-distributive operation. P keeps only the levels visited. See [why one huge cardinal is a natural source, §2](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md#2-why-one-huge-cardinal-is-a-natural-source).

## Status and bounds

| bound | kind | status | source |
|---|---|---|---|
| ZFC + one huge cardinal proves P | paper proof | draft, replaced by the next row | [first note, §2](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md#2-why-one-huge-cardinal-is-a-natural-source) |
| P holds, by finite induction with a primitive recursive construction. | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming the parts it uses of four earlier notes, which are drafts: [summary of two reports](../reviews/2026-12-31-claude-p-elementary-construction-summary.md) | [the construction](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md), [endpoints](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/endpoints.md), [lift](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/lift.md) |
| The proof can be carried out in primitive recursive arithmetic, in particular in PA. | outline of a formalization | draft | [the construction, §6](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md#6-strength-and-bounds-on-the-computation) |
| Exact smallest number w(k) of levels below the top for k marks: w(2) = 2 and w(k+1) = 1 + 2^(w(k)−1). The values start 2, 3, 5, 17, 65537. | paper proof | checked by a second reader (Claude, claude-opus-5-6), with the same assumption: [same summary](../reviews/2026-12-31-claude-p-elementary-construction-summary.md) | [the construction, §4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md#4-why-this-width-is-minimal) |
| Large cardinal lower bound | none | none claimed by any source | [lower-bound notes](../results/huge/overlapping-triples/2026-12-26-huge-lower/README.md) |
| Lean | none | none | |

As a consequence, if PA is consistent then P does not imply Con(PA) over PA (draft, same §6). Nothing follows about F or the Laver period principle.

## Variants

- [F](f.md) adds a condition on every level of the interval. It was made because P is too easy.
- [Q](q.md) asks for four marks in a row.
- C and G lie between Q and P. See [four ways to strengthen the triple principle](../results/f/full-domain-triples/drafts/huge-P-variants.md).
- The version that keeps only the motions of levels, without a multiplication, has an [elementary solution](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/digits.md) at the exact smallest widths (draft).

## Known problems, refutations, retractions

- **P is not evidence for huge cardinals.** The elementary construction, if right, removes the need for them.
- **Refuted:** a comparison of chain lengths proposed in [one lower-bound note](../results/huge/overlapping-triples/2026-12-26-huge-lower-5/README.md). It does not hold in every table of P. The counterexamples are in [a later note](../results/huge/overlapping-triples/2026-12-26-huge-elementary-6/README.md). They are checked by a second reader (Claude, claude-opus-5-6), assuming the parts used of three earlier notes, which are drafts: [summary of two reports](../reviews/2026-12-31-claude-p-chain-comparisons-refuted-summary.md). The growth theorem that assumes the comparison is conditional and stays draft.
- **Refuted:** the revised squared-logarithm bound of [the next lower-bound note, §4](../results/huge/overlapping-triples/2026-12-26-huge-lower-6/overlap.md). It does not hold in every table of P. The counterexample has [six marks](../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/README.md) and the fewest levels possible. It is checked by a second reader, in the same reports and with the same assumption. The growth theorem that assumes this bound is conditional and stays draft.
- One lower-bound note left open whether w(k) outgrows every primitive recursive function. The formula for w(k) above answers this in the negative, if that argument is right. This last remark is made by the writer of this page; the older note does not record it.
