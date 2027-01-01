# CS: Common-Source Copies

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry CS and the notes `common-source.md`, `source-exact.md`, `source-cover.md` and `Weaker-bounds.md` under `results/supercompact/exact-and-cover/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 2 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: one block of n points must be copied onto every n-element subset of a block of 2n points. A middle part of that second block must then be copied onward. Each copy preserves the scores of words.

## Finite statement

Quoted from [every subset is a copy](../results/supercompact/exact-and-cover/common-source.md#finite-statement):

> Use the letters, words, coordinate closure and least-nomination score of *Return maps*, §1. There is no regularity rule. For completeness the common scoring operation is as follows.
>
> * Points form a finite chain starting at 0. At height $p$ there is the plain letter $p$ and there may be map letters, each carrying a strictly increasing partial self-map of $[0,p]$ satisfying $m(i)\le i$. Labels can repeat a graph.
> * Use a family $D$ of words of length $r$, closed under taking any $r$ letters of a word with repetitions, in any order, and replacing map letters by their plain heights. Word height is maximum letter height.
> * In order of increasing word height, score $u$ by the least first-letter height of $v_1$ among lists of $t$ lower words $v_1,\ldots,v_t\in D$ passing a given test. Default to the word height. The test sees the map flags in all these words including $u$, the order with ties of all their letter heights and the $t$ earlier scores, and the order of these points together with all results of applying any displayed map once to any such point. Undefined is flagged separately.
>
> For two equicardinal point sets $A<B$, a **copy** of $A$ onto $B$ is a strictly increasing map $j$ on points through $b=\max A$, sending $A$ onto $B$ and fixing all points below $a=\min A$. It extends injectively to the letters through $b$, preserving kinds, sending heights $p$ to $j(p)$, and satisfying
> $$
> (jm)(jp)=j(m(p)),\qquad s(ju)=j(s(u)).
> $$
> Require the first equality on the whole old prefix including agreement on undefinedness, and the second on all words in $D$ through height $b$ with $ju\in D$ understood. Include a return letter at each $q\in B$ carrying $R$ restricted through $q$. In the exact version $R=j^{-1}$. In the cover version $R$ is a strictly increasing partial map on $[0,\max B]$, defined on $\operatorname{ran}j$, with values below $j(a)$ and $R(z)\le z$, fixing everything below $a$.
>
> For every $r,t,n\ge1$ and test, ask for such a finite board and point sets
> $$
> C<H=\{h_1<\cdots<h_{2n}\}<Q,\qquad |C|=|Q|=n.
> $$
> Require copies
> $$
> C\longrightarrow U\quad(U\in[H]^n),\qquad
> \{h_n,\ldots,h_{2n-1}\}\longrightarrow Q.
> $$
> Include all words on the displayed points and all the specified return letters. Each copy may be chosen separately.

The "Return maps, §1" named in the quotation is [this section](../results/supercompact/exact-and-cover/Return-maps.md#1-the-finite-question).

## Definitions

- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **Con(T)** is the arithmetic sentence saying that the theory T proves no contradiction.
- κ is [**m-subtle**](../definitions/n-ineffable-and-n-subtle.md) if, for every closed unbounded C ⊆ κ and every assignment of a subset of α₁ to each increasing m-tuple α₁ < … < α_m below κ, some m+1 points of C are homogeneous: the sets assigned to their m-tuples agree below the smaller first points. See [Friedman 1998, §2](https://arxiv.org/pdf/math/9811187#page=15) for the definition the sources use.
- [**T**](../definitions/finite-subtlety-scheme.md) is ZFC plus, for each standard positive integer d, a separate axiom "there is a d-subtle cardinal". [**U**](../definitions/all-subtle-degrees.md) is ZFC plus the single axiom "for every positive integer d there is a d-subtle cardinal".
- A cardinal κ is [**measurable**](../definitions/measurable.md) if it is uncountable and carries a nonprincipal κ-complete ultrafilter: a two-valued notion of "large subset of κ" in which fewer than κ large sets always have a large intersection.
- κ is [**strongly compact**](../definitions/strongly-compact.md) if for every λ ≥ κ the family P_κ(λ) of subsets of λ of size below κ carries a fine κ-complete ultrafilter. **Fine** means that each element of λ belongs to almost every small set. κ is [**supercompact**](../definitions/supercompact.md) if these ultrafilters can also be taken **normal**: a function choosing a member of each small set is constant on a large family.
- An inaccessible cardinal Λ has the [**regressive ω-Erdős property**](../definitions/omega-erdos.md) if the following holds for every closed unbounded D ⊆ Λ. Suppose each nonempty finite subset of D gets an ordinal below its first point as its color. Then some increasing infinite sequence in D has colors that depend only on the size of the subset. This is the form used in [the Cover proof](../results/supercompact/exact-and-cover/source-cover.md).

## Equivalent description

None in the sources. A shorter relative that bounds the values of the scores is described in [Bounds](../results/program/quantifier-tradeoffs/Bounds.md#a-shorter-relative-of-common-source-copies). The source claims no way back from it.

## Origin

Kind of origin: **a variant of an earlier principle.** CS changes the original return-map form of [Exact and Cover](ec.md). That form has a separate rule saying that scores on the marks are regular. CS drops the rule and derives regularity from the many copies. The copies are modelled on elementary embeddings with critical point at the first source point.

## Status and bounds

The rows apply to both the exact and the cover version.

| bound | kind | status | source |
|---|---|---|---|
| An inaccessible cardinal with the regressive ω-Erdős property suffices | paper proof | checked by a second reader (Claude, claude-opus-5-6): [summary of two reports](../reviews/2026-12-31-claude-cs-erdos-upper-summary.md) | [exact version](../results/supercompact/exact-and-cover/source-exact.md), [cover version](../results/supercompact/exact-and-cover/source-cover.md) |
| One measurable cardinal suffices. It is strictly stronger in consistency strength than the hypothesis above. | paper proof | checked by a second reader (Claude, claude-opus-5-6), as in the first row. "Strictly" assumes that ZFC with a measurable cardinal is consistent. | [cover version](../results/supercompact/exact-and-cover/source-cover.md) |
| A normal measure concentrating on highly supercompact cardinals suffices | paper proof | draft, replaced by the first row | [first upper bound](../results/supercompact/exact-and-cover/common-source.md#paper-upper-bound) |
| Each version implies the matching original return-map principle, over PA | paper proof | checked by a second reader (Claude, claude-opus-5-6), as in the first row | [reduction](../results/supercompact/exact-and-cover/common-source.md#reduction-over-pa) |
| Each version implies Con(T), over ZFC | paper proof, through the row above | draft. It imports a published proof by Friedman. | [Strength, §6](../results/supercompact/exact-and-cover/Strength.md#6-consequences-and-logical-accounting) |
| Lean | none | none | |

## Variants

- [EC: Rank Exact and Cover](ec.md). EC and CS each imply the original return-map principles over PA. Whether those principles imply EC is open ([research checkpoint](../results/supercompact/exact-and-cover/README.md#what-the-proofs-claim)). The sources claim no implication between EC and CS in either direction.
- The exact version implies the cover version, by definition.
- An [alternative proof by reflection](../results/supercompact/exact-and-cover/source-reflection.md) explains why the older method with true rank embeddings costs more.

## Known problems, refutations, retractions

- **CS does not reach measurable cardinals.** Assuming consistency, neither version implies the consistency of ZFC with a measurable cardinal, over ZFC ([weaker bounds, §4](../results/supercompact/exact-and-cover/Weaker-bounds.md)).
- **The lower bound does not use the return maps.** The note says that the common-source part alone already gives it.
- **The sources differ by date.** The note of 29 December says that its upper proof uses more than one supercompact cardinal, and asks whether one is enough. The notes of 30 December answer this with the much weaker hypothesis in the first row.
- No retraction was found.

## Corrections by the second reader

- Variants: the page named the wrong open question. The open question in the sources is whether the original return-map principles lead back to EC, not whether EC leads back to CS.
- Known problems: the note of 29 December says that its proof uses more than one supercompact cardinal. It does not say that more than one is needed.
