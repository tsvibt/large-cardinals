# Complexity and kind of each principle

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from one record for each of the 72 principles on the site. Not peer reviewed.

**How sure this is.** The classifications were made by an AI system (Claude, claude-opus-5-6) and read by a second AI reader of the same model. They are not peer reviewed. For four entries, CD, TC, U3 and PQ, the second reader could not confirm the record against the source, because the full statement is missing from the sources used here.

This page says two things about each principle: how many quantifiers its statement needs, and whether it builds pieces of a model. Both matter for the [scope of the collection](criteria.md#scope-since-1-january-2027).

## How to read the tables

**The class as written** counts the switches between "for every" and "there is", where these range over all numbers or all finite objects. What follows must be a check that a computer can finish. A quantifier with an explicit computable bound does not count, because a computer can go through all cases.

- **Π⁰₁**: for every x, the check succeeds.
- **Π⁰₂**: for every x there is a y.
- **Π⁰₃**: for every x there is a y such that for every z. **Π⁰₄** adds one more "there is".
- **Σ¹₁**: there is an infinite set of numbers with a property that speaks of numbers only.

The class belongs to the wording. A statement may be equivalent to a simpler one.

**The lower class** is given where the record names one, together with the theory over which the two forms are said to be equivalent. Some of these equivalences are drafts or announcements, and the last column names the source. PA is Peano arithmetic. EFA and PRA are weaker theories of arithmetic. ACA₀ and ACA are theories that also speak of sets of numbers. A dash means that the record names no lower class with a base theory. The last column may still mention a simpler form.

**The kind** is one of two.

- A **combinatorial statement** asks about finite objects such as tables, trees, games or colorings (for JI: one countable system) for their own sake.
- A **model-fragment construction** mainly asks for, or encodes, pieces of a model of some theory. These words are the project's mark for a principle that ranks lower in interest, for want of simplicity.

The line between the two is a judgement. For example, [Greedy words](../principles/gw.md#known-problems-refutations-retractions) is listed as combinatorial, although its own notes say that it may be a model construction in disguise.

**The last column** gives the reason or the source. "Cited" names the texts that the record gives for the class. "Counted by the first reader" means that the record names no text, and the class was read off the statement.

## Totals

| class as written | how many | which |
|---|---|---|
| Π⁰₁ | 12 | ST, FM, L2, FR, K4, WA, HB, FE, AP, A1, IX, ZM |
| Π⁰₂ | 49 | all others |
| Π⁰₃ | 5 | FC, LF, FB, FD, SR |
| Π⁰₄ | 1 | BR |
| Σ¹₁ | 1 | JI |
| not settled | 4 | CD, ND, TC, U3 |

Two of the 72 are model-fragment constructions: **BM** and **ZM**. The other 70 are combinatorial statements.

## Principles of this project

| code | principle | class as written | proved or claimed lower class | kind | reason or source |
|---|---|---|---|---|---|
| F | [Full-domain triples](../principles/f.md) | Π⁰₂ | — | combinatorial statement | Cited: [f.md](../principles/f.md), [full-domain-triples/README.md](../results/f/full-domain-triples/README.md#the-finite-question). |
| FC | [Expression colors](../principles/fc.md) | Π⁰₃ | Π⁰₂ over PA | combinatorial statement | The lower class comes from the equivalence with F. The older proof had a gap about the base theory PA; [a later proof](../results/f/words-and-cuts/finiteness-in-PA.md) stays inside PA and is checked by a second reader. Cited: [fc.md](../principles/fc.md), [F.md](../results/program/quantifier-tradeoffs/F.md#the-question). Lower class: [F.md](../results/program/quantifier-tradeoffs/F.md), [fc.md](../principles/fc.md), [f.md](../principles/f.md). |
| PF | [Partial functions](../principles/pf.md) | Π⁰₂ | — | combinatorial statement | Cited: [partial-functions/README.md](../results/f/partial-functions/README.md#scope-and-context). |
| Q | [Marked quadruples](../principles/q.md) | Π⁰₂ | — | combinatorial statement | Cited: [huge-P-variants.md](../results/f/full-domain-triples/drafts/huge-P-variants.md#1-the-questions), [Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean). |
| P | [Bare triples](../principles/p.md) | Π⁰₂ | — | combinatorial statement | Cited: [p.md](../principles/p.md), [2026-12-26-fixed-huge-candidates/README.md](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md#1-the-question-on-its-own). |
| UNF | [Unique normal forms](../principles/unf.md) | Π⁰₂ | — | combinatorial statement | Cited: [Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md#1-complete-statement). |
| JI | [One infinite jump system](../principles/ji.md) | Σ¹₁ | — | combinatorial statement | It says that there is a set of natural numbers, coding the system, that passes an arithmetical test. Cited: [Jumps.md](../results/program/quantifier-tradeoffs/Jumps.md#the-question), [ji.md](../principles/ji.md). |
| BJ | [Blocks of copying jumps](../principles/bj.md) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| RW | [Replay Windows](../principles/rw.md) | Π⁰₂ | — | combinatorial statement | For given numbers and a given board, who wins is decided by a finite search, so only the quantifiers on k and N are unbounded. Cited: [2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md](../reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md), [replay-windows/README.md](../results/rw/replay-windows/README.md). |
| 3Q | [Three Questions](../principles/3q.md) | Π⁰₂ | — | combinatorial statement | For given k, n and functions the game is finite, so only the quantifiers on k and n are unbounded. Counted by the first reader. |
| ET | [Extremal trees](../principles/et.md) | Π⁰₂ | — | combinatorial statement | Cited: [conflicting-trees/README.md](../results/rw/conflicting-trees/README.md#the-principle). |
| FP | [Finite pile](../principles/fp.md) | Π⁰₂ | — | combinatorial statement | Cited: [finite-pile/README.md](../results/rw/finite-pile/README.md#equivalence-over-pa). |
| S | [One public game](../principles/s.md) | Π⁰₂ | — | combinatorial statement | For given numbers and a given board the contest is finite, so only the quantifiers on d, k and N are unbounded. Counted by the first reader. |
| BM | [Boolean matrix copies](../principles/bm.md) | Π⁰₂ | Π⁰₁ over PA | **model-fragment construction** | A draft argues that one may add the bound $\|X\|\le b_{n+1}$, where $b_0=4$ and $b_{i+1}=100(b_i+1)^6$; with this bound the statement is $\Pi^0_1$. Counted by the first reader. Lower class: [woodin-matrix-copies.md](../results/rw/replay-windows/precursors/woodin-matrix-copies.md#8-arithmetic-calibration). |
| EC | [Rank Exact and Cover](../principles/ec.md) | Π⁰₂ | — | combinatorial statement | Cited: [Rank-Exact-Cover.md](../results/supercompact/exact-and-cover/Rank-Exact-Cover.md#1-complete-statement), [ec.md](../principles/ec.md). |
| XM | [Crossed matchings](../principles/xm.md) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| CS | [Common-source copies](../principles/cs.md) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| PV | [Private Team Prices](../principles/pv.md) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| SH | [Shared Team Prices](../principles/sh.md) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| GW | [Greedy words · 2 intervals](../principles/gw.md) | Π⁰₂ | — | combinatorial statement | A primitive recursive bound on the size of the witnesses (draft) gives a $\Pi^0_1$ form of the statement. Cited: [Vopenka-greedy-words.md](../results/unf/copying-jumps/Vopenka-greedy-words.md#3-claims-and-size-bound), [gw.md](../principles/gw.md). |
| LP+ | [Leftmost Paths · two grids plus](../principles/lp-plus.md) | Π⁰₂ | — | combinatorial statement | Cited: [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md#1-finite-question), [lp-plus.md](../principles/lp-plus.md). |
| CD | [Bounded descent in Cᵢ terms](../principles/cd.md) | not settled | — | combinatorial statement | The sources here leave the terms and their comparison to a cited work. Full statement not available in the sources. |
| DD | [Delayed deletion](../principles/dd.md) | Π⁰₂ | — | combinatorial statement | Cited: [dd.md](../principles/dd.md), [delayed-deletion.md](../results/delayed-deletion/statement/delayed-deletion.md). |
| DS | [Insertion on disjoint stars](../principles/ds.md) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |

## Principles from the literature

| code | principle | class as written | proved or claimed lower class | kind | reason or source |
|---|---|---|---|---|---|
| LT | [Laver periods](../principles/lt.md) | Π⁰₂ | — | combinatorial statement | Cited: [lt.md](../principles/lt.md). |
| LD | [No vanishing LD word](https://arxiv.org/pdf/math/9209202#page=14) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| LF | [Where does the period mass go?](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=18) | Π⁰₃ | — | combinatorial statement | The class is counted for the form with finite counts. Counted by the first reader. |
| ST | [Sierpiński support](https://arxiv.org/pdf/1812.02761#page=131) | Π⁰₁ | — | combinatorial statement | Counted by the first reader. |
| FM | [Powers in the final matrix](https://arxiv.org/pdf/1812.02761#page=131) | Π⁰₁ | — | combinatorial statement | Counted by the first reader. |
| ND | [First-row periods at arbitrary sizes](https://arxiv.org/pdf/2610.06106#page=10) | not settled | — | combinatorial statement | The second conjecture is $\Pi^0_2$; the first says that PA proves a $\Pi^0_3$ sentence, so it is itself $\Sigma^0_1$. The entry consists of two conjectures. |
| L2 | [Periods of rows one and two](../principles/l2.md) | Π⁰₁ | — | combinatorial statement | Cited: [l2.md](../principles/l2.md). |
| FB | [Few regressive values](https://arxiv.org/pdf/math/9811187#page=6) | Π⁰₃ | — | combinatorial statement | An $m$ that works for $n=m$ works for every $n\ge m$, by restricting the assignment to $[m]^k$, so the statement is equivalent to a $\Pi^0_2$ one. Counted by the first reader. |
| FD | [Two orders for the drops](https://arxiv.org/pdf/math/9811187#page=6) | Π⁰₃ | — | combinatorial statement | An $m$ that works for $n=m$ works for every $n\ge m$, by restricting the assignment and the two orders to $[m]^k$, so the statement is equivalent to a $\Pi^0_2$ one. Counted by the first reader. |
| GT | [Greedy trees · common ancestors](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=9) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| TD | [Greedy trees · equal depth](https://u.osu.edu/friedman.8/files/2014/01/FinTreNec98-1ia73bv.pdf#page=9) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| WS | [Williamson’s selection rule](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/AppLCtoGT97-1ogyghd.pdf) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| FR | [Free reductions · low coordinates](https://fomarchive.ugent.be/2010-March/014468.html) | Π⁰₁ | — | combinatorial statement | Cited: [Friedman · FOM 402, §§1–2](https://fomarchive.ugent.be/2010-March/014468.html). |
| K4 | [Four nested independent sets](https://fomarchive.ugent.be/2010-April/014526.html) | Π⁰₁ | — | combinatorial statement | Counted by the first reader. |
| SR | [Stable richness · two samples](https://u.osu.edu/friedman.8/files/2014/01/CMI_ExplicPi01042018-2ilxsqy.pdf#page=4) | Π⁰₃ | — | combinatorial statement | The source adds the explicit cutoff $n\ge(8k)!!$ and calls SR with this cutoff explicitly $\Pi^0_1$; it does not define the double exclamation mark. Counted by the first reader. |
| IC | [Invariant free choice](https://u.osu.edu/friedman.8/files/2024/09/TangibleFin080824.pdf) | Π⁰₂ | Π⁰₁ over EFA | combinatorial statement | Cited: [Friedman · Finite Invariant Choice, §§2–3](https://u.osu.edu/friedman.8/files/2024/09/TangibleFin080824.pdf). Lower class: [Friedman · Finite Invariant Choice, §§2–3](https://u.osu.edu/friedman.8/files/2024/09/TangibleFin080824.pdf). |
| IM | [Choice with midpoint](https://u.osu.edu/friedman.8/files/2023/12/TangIncFin121323.pdf) | Π⁰₂ | Π⁰₁ over PRA | combinatorial statement | Cited: [Friedman · Finite Tangible Incompleteness, §§3–5](https://u.osu.edu/friedman.8/files/2023/12/TangIncFin121323.pdf). Lower class: [Friedman · Finite Tangible Incompleteness, §§3–5](https://u.osu.edu/friedman.8/files/2023/12/TangIncFin121323.pdf). |
| KG | [Kernels in finite games](https://fomarchive.ugent.be/2010-June/014848.html) | Π⁰₂ | Π⁰₁ over EFA | combinatorial statement | Cited: [Friedman · FOM 433, §5](https://fomarchive.ugent.be/2010-June/014848.html). Lower class: [Friedman · FOM 433, §5](https://fomarchive.ugent.be/2010-June/014848.html). |
| UK | [Upper shift kernels](https://u.osu.edu/friedman.8/files/2014/01/KernStruThm100910-1lu0b8v.pdf#page=6) | Π⁰₂ | Π⁰₁ over ACA₀ | combinatorial statement | The source adds that the norms of the elements of $A$ can be bounded explicitly in $n$ and $k$, and calls the theorem with this bound explicitly $\Pi^0_1$. Counted by the first reader. Lower class: [Friedman · Kernel theorems, §2](https://u.osu.edu/friedman.8/files/2014/01/KernStruThm100910-1lu0b8v.pdf#page=6). |
| US | [Shifted free sequences](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=3) | Π⁰₂ | Π⁰₁ over EFA | combinatorial statement | Cited: [Friedman · 3.2–5](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=3). Lower class: [Friedman · 3.2–5](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=3). |
| TC | [Touching independent vertices](https://u.osu.edu/friedman.8/files/2025/03/TangIncFinite030425.pdf) | not settled | — | combinatorial statement | The source calls the statement explicitly $\Pi^0_1$, for a height bound that it does not specify. Cited: [Later chapter outline](https://u.osu.edu/friedman.8/files/2025/03/TangIncFinite030425.pdf). Full statement not available in the sources. |
| WA | [Wild anticipation](https://fomarchive.ugent.be/2009-September/014016.html) | Π⁰₁ | — | combinatorial statement | Cited: [Friedman · FOM 364, §3](https://fomarchive.ugent.be/2009-September/014016.html). |
| IS | [Internal upper shift](https://fomarchive.ugent.be/2009-October/014119.html) | Π⁰₂ | — | combinatorial statement | A second printed form bounds all numerators and denominators by $(8k)!$ and is then $\Pi^0_1$. Counted by the first reader. |
| LC | [Lower chains on distinct tuples](https://fomarchive.ugent.be/2009-November/014188.html) | Π⁰₂ | — | combinatorial statement | Cited: [Friedman · FOM 372, §6](https://fomarchive.ugent.be/2009-November/014188.html). |
| EG | [Extreme greedy towers](https://fomarchive.ugent.be/2009-December/014271.html) | Π⁰₂ | — | combinatorial statement | Cited: [Friedman · FOM 379, §3](https://fomarchive.ugent.be/2009-December/014271.html). |
| DC | [Extreme greedy down cliques](https://fomarchive.ugent.be/2010-January/014281.html) | Π⁰₂ | — | combinatorial statement | Cited: [Friedman · FOM 385](https://fomarchive.ugent.be/2010-January/014281.html). |
| U3 | [Upper image stability · FUIS/3](https://u.osu.edu/friedman.8/files/2014/01/CMIstatus042918-1qbagkz.pdf#page=5) | not settled | — | combinatorial statement | No statement is recorded. Full statement not available in the sources. |
| PQ | [Pointed continuations · Q](https://u.osu.edu/friedman.8/files/2023/06/TangIncUpdate062623.pdf#page=9) | Π⁰₂ | — | combinatorial statement | The source says this of the statement as printed, and adds that a double exponential bound on numerators and denominators would make it $\Pi^0_1$. Cited: [Friedman · §3.3, Q](https://u.osu.edu/friedman.8/files/2023/06/TangIncUpdate062623.pdf#page=9). Full statement not available in the sources. |
| HB | [Shift-closed finite bases](https://fomarchive.ugent.be/2016-February/019495.html) | Π⁰₁ | — | combinatorial statement | Cited: [Friedman · FOM 653, §§1, 4](https://fomarchive.ugent.be/2016-February/019495.html). |
| OT | [Greedy cliques with an open thread](https://fomarchive.ugent.be/2010-January/014282.html) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| FE | [Logarithmic set equation](https://u.osu.edu/friedman.8/files/2014/01/Pi01120905-1dzbx5f.pdf#page=4) | Π⁰₁ | — | combinatorial statement | Cited: [Friedman · Prop. A, 1.12–14](https://u.osu.edu/friedman.8/files/2014/01/Pi01120905-1dzbx5f.pdf#page=4). |
| AP | [Four-step antichains](https://fomarchive.ugent.be/2005-November/009395.html) | Π⁰₁ | — | combinatorial statement | Cited: [Friedman · FOM 258, §§1 & 3](https://fomarchive.ugent.be/2005-November/009395.html). |
| A1 | [Three powers only](https://fomarchive.ugent.be/2005-November/009395.html) | Π⁰₁ | — | combinatorial statement | Counted by the first reader. |
| BR | [Boolean relations · sections](https://fomarchive.ugent.be/2002-April/005410.html) | Π⁰₄ | Π⁰₁ over ACA | combinatorial statement | The posting says that a triple exponential expression in the size of $T$ can replace the words “sufficiently large” and bound the numbers used, and that this gives explicit $\Pi^0_1$ forms with the same announced strength. Counted by the first reader. Lower class: [Friedman · FOM 145](https://fomarchive.ugent.be/2002-April/005410.html). |
| IX | [Induced copies avoiding one integer](https://u.osu.edu/friedman.8/files/2014/01/Pi01013006-2gf3fze.pdf#page=3) | Π⁰₁ | — | combinatorial statement | Cited: [Friedman · Proposition C](https://u.osu.edu/friedman.8/files/2014/01/Pi01013006-2gf3fze.pdf#page=3). |
| ZM | [Zero matrix products](https://webusers.imj-prg.fr/~olivier.finkel/talks/EXPOSE-TAMC-2017.pdf#page=29) | Π⁰₁ | — | **model-fragment construction** | For a fixed finite list, it says that no finite product of matrices from the list is the zero matrix. Cited: [finitary-search.md](../literature/finitary-search.md#finkel-gives-a-real-example-if-encodings-count). Full statement not available in the sources. |
| PH | [Paris–Harrington](https://arxiv.org/pdf/1601.08185) | Π⁰₂ | — | combinatorial statement | Cited: [Freund · Paris–Harrington](https://arxiv.org/pdf/1601.08185). |
| KM | [Regressive Ramsey](https://arxiv.org/pdf/1603.06695#page=2) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| KS | [Regressive pairs](https://shelah.logic.at/files/180814/649.pdf#page=1) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| AR | [Adjacent Ramsey](https://arxiv.org/pdf/1603.06695#page=2) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| KT | [Finite Kruskal](https://u.osu.edu/friedman.8/files/2014/01/ConIncompAmst051010-yjlo1h.pdf#page=21) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| LS | [Long finite sequences](https://u.osu.edu/friedman.8/files/2014/01/LongFinSeq98-2f0wmq3.pdf) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| GS | [Goodstein termination](https://arxiv.org/pdf/1405.4484#page=6) | Π⁰₂ | — | combinatorial statement | Cited: [Rathjen · §2](https://arxiv.org/pdf/1405.4484#page=6). |
| HY | [Kirby–Paris hydra](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0912-7.pdf#page=3) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| EW | [Every worm dies](https://arxiv.org/pdf/2112.07473#page=4) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| E2 | [Binary worms](https://arxiv.org/pdf/2112.07473#page=10) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| ETW | [Worms beyond ω](https://arxiv.org/pdf/2112.07473#page=10) | Π⁰₂ | — | combinatorial statement | Counted by the first reader. |
| BD | [Descending positive braids](https://arxiv.org/pdf/0711.3785#page=12) | Π⁰₂ | — | combinatorial statement | The class uses that the order and the complexity of positive braids can be computed. Cited: [Carlucci, Dehornoy & Weiermann · §3](https://arxiv.org/pdf/0711.3785#page=12). |

## Not in the tables

Five pages in [principles/](../principles/README.md) have no record of this kind yet: [Partial Swaps](../principles/partial-swaps.md), [Deletion](../principles/deletion.md), [A Family of Arrows](../principles/arrows.md), [square-root descent](../principles/root-descent.md) and [filtering of Laver rows](../principles/laver-filtering.md).

Older ideas that the wider scope may let in are listed in [candidates under the wider scope](../results/program/wider-scope-candidates.md).
