# XM: Crossed Matchings

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry XM and the notes `crossed-matchings.md` and `Strength.md` under `results/supercompact/exact-and-cover/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: a finite board of words is scored in two passes. Then the board is copied, and the copying map itself joins the board as one more competitor in the scoring. The old scores must still come out right.

## Finite statement

Quoted from [crossed matchings](../results/supercompact/exact-and-cover/crossed-matchings.md#the-finite-questions):

> Given positive integers $k,r,t$ and two finite tests, build the following board. A word has $r$ letters from a finite chain $X$, and height $h(u)=\max u$. A family of words is closed if it contains every word made by reselecting the coordinates of any one member, allowing repetitions. Use a closed family $D$. A matching is a strictly increasing partial map $m:X\rightharpoonup X$. Supply a finite list including the empty matching. Each entry has its own closed family $E_m\supseteq D$. Repeated maps with different families are permitted.
>
> Both scores below use the same rule. For a word $u$, try all ordered lists $v_1,\ldots,v_t$ of words of strictly smaller height in the relevant family. A successful list nominates the first letter of $v_1$. Take the least nomination, defaulting to $h(u)$. The tests are arbitrary Boolean combinations of order comparisons on displayed letters and graph incidences $m(p)=q$ on displayed letters. An undefined value makes that incidence false.
>
> 1. For each $m$ compute $f_m$ on $E_m$. The first test sees $u$, the $v_i$, and $f_m(v_i)$.
> 2. Compute $g$ on $D$. For each list also try every $m$ with $\operatorname{dom}m\subseteq\{p:p<u_1\}$, where $u_1$ is the first letter of $u$. The second test sees $u$, the $v_i$, $g(v_i)$, $f_m(u)$ and $f_m(v_i)$.
>
> Choose $2k+1$ marks $H\subseteq X$ with middle mark $a$. Require $H^r\subseteq D$. For each weak order type of words in $H^r$, either all scores $g(u)$ are at least $\min u$, or all are the same and strictly below $\min u$ for each such word.
>
> Now take a finite chain $Y$ containing $X$ as a suborder and a strictly increasing $x:X\to Y$ fixing everything below $a$, with $x(a)>\max X$. Form a new board on $Y$ with outer family $xD$, using coordinatewise images. Copy each matching by taking exactly the pairs $(x(p),x(q))$ for $(p,q)\in m$, with family $xE_m$. Add **one** extra matching $y$ with a closed family containing
> $$
> (\operatorname{fld}D\cup x[\operatorname{fld}D])^r,
> $$
> where the field is the set of letters appearing in the words. Recompute with the original tests. Require
> $$
>              g'(xu)=x(g(u))\quad (u\in D).
> $$
>
> * **Cover** requires $a\in\operatorname{dom}y\subseteq\{z:z<x(a)\}$, $y$ fixes the members of $X$ below $a$, and $x[X]\subseteq\operatorname{ran}y$.
> * **Exact** requires $y=x$ with domain exactly $X$.
>
> Each assertion quantifies over all inputs. Checking a witness is primitive recursive. Exact implies Cover over PA. Neither question asks for an ambient structure or the solution of a theory. Mixed words matter. On $xD$ alone the graph of $x$ looks like a copied partial identity below $a$. The extra matching is instead scored on words combining both alphabets, where the missing edges and the new ones can affect which lists win.

The source works out [a small example](../results/supercompact/exact-and-cover/crossed-matchings.md#the-finite-questions) with one mark on each side of the middle.

## Definitions

- A **chain** is a finite ordered set. A **partial map** may be undefined at some points. dom and ran are its sets of inputs and outputs.
- The **weak order type** of a word records which of its letters are equal and which are smaller.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **Con(T)** is the arithmetic sentence saying that the theory T proves no contradiction.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it.
- κ is [**m-subtle**](../definitions/n-ineffable-and-n-subtle.md) if, for every closed unbounded C ⊆ κ and every assignment of a subset of α₁ to each increasing m-tuple α₁ < … < α_m below κ, some m+1 points of C are homogeneous: the sets assigned to their m-tuples agree below the smaller first points. See [Friedman 1998, §2](https://arxiv.org/pdf/math/9811187#page=15) for the definition the sources use.
- [**T**](../definitions/finite-subtlety-scheme.md) is ZFC plus, for each standard positive integer d, a separate axiom "there is a d-subtle cardinal". [**U**](../definitions/all-subtle-degrees.md) is ZFC plus the single axiom "for every positive integer d there is a d-subtle cardinal".
- A cardinal κ is [**measurable**](../definitions/measurable.md) if it is uncountable and carries a nonprincipal κ-complete ultrafilter: a two-valued notion of "large subset of κ" in which fewer than κ large sets always have a large intersection.
- κ is [**strongly compact**](../definitions/strongly-compact.md) if for every λ ≥ κ the family P_κ(λ) of subsets of λ of size below κ carries a fine κ-complete ultrafilter. **Fine** means that each element of λ belongs to almost every small set. κ is [**supercompact**](../definitions/supercompact.md) if these ultrafilters can also be taken **normal**: a function choosing a member of each small set is constant on a large family.
- κ is [**m-ineffable**](../definitions/n-ineffable-and-n-subtle.md) if, in the definition of m-subtle, a homogeneous set can be found that meets every closed unbounded subset of κ.

## Equivalent description

None in the sources.

## Origin

Kind of origin: **large cardinals, and a variant in the same family as [Exact and Cover](ec.md).** The note was written to find finite forms of strong compactness (Cover) and supercompactness (Exact). In both, the embedding that copies the board should itself be visible on the copied board. The scoring rule is taken from Friedman's [finite functions](https://arxiv.org/pdf/math/9811187).

## Status and bounds

The rows apply to both Cover and Exact.

| bound | kind | status | source |
|---|---|---|---|
| For 2k+1 marks, one (2k+1)-ineffable cardinal suffices | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming published theorems of Baumgartner and of Erdős and Rado: [summary of two reports](../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md) | [Strength, §7](../results/supercompact/exact-and-cover/Strength.md#crossed-matchings) |
| U proves both principles, and R(T) suffices | paper proof | draft. The atlas states this. The section cited above gives the first row and does not spell out the step to R(T). | [atlas data](../site/data/catalog.js) |
| The step to R(T), written out: R(T) implies both principles over PA, by one ZFC proof from a (2k+2)-subtle cardinal with all sizes as variables. So U proves both. | paper proof | checked by a second reader, assuming one published theorem of Baumgartner (three reports, all by Claude, claude-opus-5-6, the same model as the writer; the third one read the repaired text: [summary](../reviews/missing-ranks-and-xm/summary.md)) | [Missing ranks and matchings, part B](../results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md) |
| One measurable cardinal suffices | paper proof | draft, replaced by the first row | [weaker upper bound](../results/supercompact/exact-and-cover/crossed-matchings.md#decisive-weaker-upper-bound-for-the-version-above) |
| Local forms of strong compactness (Cover) and supercompactness (Exact) suffice | paper proof | draft, replaced by the rows above | [upper bounds](../results/supercompact/exact-and-cover/crossed-matchings.md#upper-bounds) |
| Both principles imply Con(T), over ZFC | paper proof | draft. It imports a published proof by Friedman. | [lower bound](../results/supercompact/exact-and-cover/crossed-matchings.md#controls-and-lower-bound) |
| Exact implies Cover over PA. The converse is open. | paper proof | draft | [the finite questions](../results/supercompact/exact-and-cover/crossed-matchings.md#the-finite-questions) |
| Lean | none | none | |

## Variants

- [EC: Rank Exact and Cover](ec.md), the main family.
- **Graph tests alone.** If the second pass cannot see the scores of the first, one measurable cardinal suffices by a simpler argument.
- **Only the last mark moves.** With no marks above the middle, one normal measure suffices. Both controls are in [the same note](../results/supercompact/exact-and-cover/crossed-matchings.md#controls-and-lower-bound).

## Known problems, refutations, retractions

- **The aim failed.** The source says that the two large cardinal proofs give no adequate evidence of the intended strength, because a measurable cardinal already suffices.
- **The lower bound ignores the copying rule.** Whether copying adds any strength is open.
- Within the source note, the first section on upper bounds is out of date. Its last section replaces it.
- No retraction was found. Priority is open.
