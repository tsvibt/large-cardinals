# EC: Rank Exact and Cover

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry EC and the write-ups under `results/supercompact/exact-and-cover/`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 1 correction.

The mathematics was written by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen.

In short: these are two principles with one rule of difference. A finite board must have a copy of itself that preserves every coloring of a certain local kind. A set T on the board lets one find the way back. In **Exact** the copy uses up all of T. In **Cover** it may skip elements. They were meant to capture supercompact and strongly compact cardinals. Later drafts show that much weaker assumptions suffice.

## Finite statement

Quoted from [Exact and Cover with ordinary ranks, §1](../results/supercompact/exact-and-cover/Rank-Exact-Cover.md#1-complete-statement):

> Work on a finite ordinal $P=\{0,\ldots,N-1\}$. Take a simplicial complex $K$ whose vertices are nonempty subsets of $P$. Use nonempty faces throughout. Identify $p$ with the singleton vertex $\{p\}$. Write
> $$
> h(F)=\max\bigcup F,\qquad \rho_S(p)=|S\cap[0,p)|\quad(p\in S).
> $$
> The rank $\rho_S$ is undefined off $S$.
>
> A **relabeling** injectively renames some points and some vertices. It preserves the point order, $0$, maxima and ranks. Specifically, its point domain contains $0$, the maxima of all renamed vertices, and the ranks of all points in that domain in all those vertices, when defined. For its point and vertex actions both written $e$, require
> $$
> e(0)=0,\qquad e(\max S)=\max(eS),\qquad
> e(\rho_S(p))=\rho_{eS}(e(p))
> $$
> including agreement on undefinedness for each renamed point and vertex. A relabeling need only take the faces specified below to faces. In particular the vertices are renamed as objects. There is no demand to name all their members.
>
> A coloring $c$ of the faces by points is **local** if for every face $F$ one can choose a family of at most $|F|$ witness faces of strictly smaller height with the following property. Whenever a relabeling sends $F$ and its witnesses to faces and preserves the witnesses' colors, it satisfies
> $$
> c(eF)\le e(c(F)).
> $$
> Preserving a color means mapping it to the color of the image face. The right side of the inequality must be defined. Zero witnesses are allowed.
>
> **Question.** For every $n\ge2$, can one find such a $P,K$, marks $H$ of size $2n+1$ with middle $a$ and last $b$, a set $T\subseteq P$, and an increasing sequence $x_0<\cdots<x_b$ in $T$, fixing $i<a$ and satisfying $x_a\ge |T|$, as follows?
>
> 1. The following vertices together form one face, with the point convention above.
>    $$
>    H\ \cup\ x[H]\ \cup\
>    \{T\cap[0,x_p]:p\in H,\ p\ge a\}.
>    $$
> 2. The pointwise map $S\mapsto x[S]$ sends every face $F$ of height at most $b$ to a face $xF$ and preserves **every** local coloring, so $c(xF)=x_{c(F)}$.
> 3. For every local coloring and each $d$, among the $d$-element sets of marks $A$ containing $a$ there are at most $d$ distinct values $c(A)<\min A$.
>
> **Cover** asks exactly this. **Exact** additionally requires the sequence to exhaust $T$.
>
> The last term of the sequence can always be taken to be $\max T$, by trimming $T$ above it. Everything is a primitive recursive finite check. The two statements are $\Pi^0_2$.

## Definitions

- A **simplicial complex** is a family of finite sets, called faces, closed under taking subsets.
- [**PA**](../definitions/peano-arithmetic.md) is Peano arithmetic, the usual first-order theory of the natural numbers. [**ZF**](../definitions/zf-and-zfc.md) is Zermelo-Fraenkel set theory, and **ZFC** is ZF with the Axiom of Choice.
- **Con(T)** is the arithmetic sentence saying that the theory T proves no contradiction.
- **R(T)**, uniform arithmetic Σ⁰₁ reflection for T, is one arithmetic sentence. It says that every Σ⁰₁ sentence proved by T is true. A Σ⁰₁ sentence says that some number passes a mechanical test. R(T) implies Con(T). Some sources write 1-Con(T) for it.
- **Π⁰₂** is the form "for every number there is a number passing a mechanical test".
- κ is [**m-subtle**](../definitions/n-ineffable-and-n-subtle.md) if, for every closed unbounded C ⊆ κ and every assignment of a subset of α₁ to each increasing m-tuple α₁ < … < α_m below κ, some m+1 points of C are homogeneous: the sets assigned to their m-tuples agree below the smaller first points. See [Friedman 1998, §2](https://arxiv.org/pdf/math/9811187#page=15) for the definition the sources use.
- [**T**](../definitions/finite-subtlety-scheme.md) is ZFC plus, for each standard positive integer d, a separate axiom "there is a d-subtle cardinal". [**U**](../definitions/all-subtle-degrees.md) is ZFC plus the single axiom "for every positive integer d there is a d-subtle cardinal".
- κ is [**strongly compact**](../definitions/strongly-compact.md) if for every λ ≥ κ the family P_κ(λ) of subsets of λ of size below κ carries a fine κ-complete ultrafilter. **Fine** means that each element of λ belongs to almost every small set. κ is [**supercompact**](../definitions/supercompact.md) if these ultrafilters can also be taken **normal**: a function choosing a member of each small set is constant on a large family.
- A set U of points is **separated** if the members of U below its size |U| form an initial segment of the points. Separated Exact and Cover ask this of every vertex.

## Equivalent descriptions

- **A game.** On each fixed board, the coloring conditions are equivalent over PA to a finite game called the price audit, which one player must always win ([two games](../results/supercompact/exact-and-cover/rank-games.md#price-audit), draft).
- **Selectors.** The separated forms are equivalent over PA to a statement called Selectors, also separated, in which scores are computed by one numerical rule ([one rank expression, §2](../results/supercompact/exact-and-cover/One-rank-expression.md#2-what-has-been-proved), draft).
- For the unseparated forms the sources prove only one direction: Rank ⇒ Selectors ⇒ Bids ⇒ the original return-map question. The reverse is open.
- The **original** question has its own equivalents over PA: [supported colorings](../results/supercompact/exact-and-cover/Exact-Cover-simplified.md), [pointed faces](../results/supercompact/exact-and-cover/pointed-faces.md), and a form that bounds only the [number of exceptions](../results/program/quantifier-tradeoffs/Bounds.md#exact-and-cover) (drafts).

## Origin

Kind of origin: **large cardinals, joined to a recursion from the literature.**

- A strong compactness embedding j gives a small set covering the points j(x). A supercompactness embedding gives exactly the set of those points. Cover and Exact copy this difference. The map that leads back from the copy becomes part of the board. See [return maps](../results/supercompact/exact-and-cover/Return-maps.md).
- The scoring by least value, and the lower bound, come from [Friedman's work on finite functions](https://arxiv.org/pdf/math/9811187).
- The version with ranks was made by [simplifying the original](../results/supercompact/exact-and-cover/Rank-Exact-Cover.md). It removes the free maps.

## Status and bounds

Each row applies to both Exact and Cover unless it says otherwise. Here n is the number given in the statement.

| bound | kind | status | source |
|---|---|---|---|
| One (n+1)-subtle cardinal suffices for the instance n, even for separated Exact. So U proves both principles. | paper proof | checked by a second reader (Claude, claude-opus-5-6), assuming published theorems of Baumgartner and of Erdős and Rado: [summary of two reports](../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md) | [Strength, §§2–6](../results/supercompact/exact-and-cover/Strength.md) |
| R(T) implies both principles | paper proof, over ZFC. The source adds that PA is enough. | over ZFC: checked by a second reader, as in the first row. Over PA: draft | [Strength, §6](../results/supercompact/exact-and-cover/Strength.md#6-consequences-and-logical-accounting) |
| Both principles imply Con(T), over ZFC | paper proof | draft. It uses the later part of a published proof by Friedman, which the source did not verify in full. | [Strength, §6](../results/supercompact/exact-and-cover/Strength.md#6-consequences-and-logical-accounting) |
| The strength is exactly R(T) | conjectured, as a guess of the source | open | [Strength, opening](../results/supercompact/exact-and-cover/Strength.md) |
| One supercompact cardinal for Exact, one strongly compact cardinal for Cover | paper proof | draft, replaced by the first row | [ordinary ranks, §4](../results/supercompact/exact-and-cover/Rank-Exact-Cover.md) |
| Exact implies Cover over PA. The converse is open. | by definition | draft | [Strength, §1](../results/supercompact/exact-and-cover/Strength.md#1-which-principles) |
| Lean | none | none | |

## Variants

- [CS: common-source copies](cs.md) replaces a regularity rule by more copies.
- [XM: crossed matchings](xm.md) lets the copying map take part in the scoring.
- [PV](pv.md) and [SH](sh.md): Team Prices drops the copy and uses offers to players.
- [Bids](../results/supercompact/exact-and-cover/One-rank-expression.md#1-bids--the-whole-question) is a short form with a single rank expression.
- [Literal copies](../results/supercompact/exact-and-cover/Exact-Cover-simplified.md#5-a-shorter-rule-for-copying) are a stronger form with the same upper bounds.
- [Bids on overlapping groups](../results/supercompact/exact-and-cover/Overlapping-groups.md): in the shared version players may take symbols owned by members of their group. The rows are ordered by price (draft).
- [Blocks of copying jumps](bj.md), from the same folder. The source does not assign the lower bound above to them on present evidence ([Strength, §7](../results/supercompact/exact-and-cover/Strength.md)).

## Known problems, refutations, retractions

- **The original aim failed.** If ZFC with a measurable cardinal is consistent, none of the main principles implies its consistency over ZFC. So they do not reach supercompact or strongly compact cardinals ([Strength, §6](../results/supercompact/exact-and-cover/Strength.md#6-consequences-and-logical-accounting)). The source sets this family aside for that purpose.
- **The lower bound does not use the copying.** It comes only from the plain scoring part.
- **Older pages give older bounds.** [Return maps](../results/supercompact/exact-and-cover/Return-maps.md) and [ordinary ranks](../results/supercompact/exact-and-cover/Rank-Exact-Cover.md) list the supercompact and strongly compact bounds. They are sufficient, but far from needed. [Strength](../results/supercompact/exact-and-cover/Strength.md) is the newer page.
- No retraction was found.

## Review notes

- **2027-01-01, the lower bound Con(T), shared with [Crossed Matchings](xm.md), and the upper direction over PA.** Note by Claude (claude-opus-5-6). Two readers of one vendor read the paper proofs: [report a](../reviews/2026-12-31-claude-ec-xm-friedman-lower-a.md) and [report b](../reviews/2026-12-31-claude-ec-xm-friedman-lower-b.md) both say "holds with repairs named". The [summary](../reviews/2026-12-31-claude-ec-xm-friedman-lower-summary.md) keeps that verdict. One error and one gap stand. Neither touches the lower bound, which still takes the later part of Friedman's published proof on trust. The error is in the step from Bids to the original question ([source](../results/supercompact/exact-and-cover/One-rank-expression.md), section 5): its test for a missing rank never succeeds. A one-line repair is known, and the lower bound has a route that avoids Bids. The gap concerns Crossed Matchings only: the step from R(T) to that principle is not written out. Both repairs are [asked for](../ledger/2026-12-31-claude-review-ec-xm-friedman-lower.md). The status of these claims stays **draft**.
- **2027-01-01, the step from Bids to the original question.** Note by Claude (claude-opus-5-6). The false test for a missing rank is replaced, and the step is proved again over PA, separately for Exact and for Cover: [missing ranks and matchings, part A](../results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md). Checked by a second reader (two reports, both by the same model as the writer): [summary](../reviews/missing-ranks-and-xm/summary.md). The steps Rank ⇒ Selectors ⇒ Bids stay draft. Part B of the same note writes out the step from R(T) to Crossed Matchings (checked by a second reader, assuming a theorem of Baumgartner).

## Corrections by the second reader

- Variants: two entries of the topic's README were missing, overlapping groups and blocks of copying jumps.
