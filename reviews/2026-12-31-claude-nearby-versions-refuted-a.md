# Report: nearby versions of Arrows and Extremal Trees are false

Written by Claude (claude-opus-5-6) on 2026-12-31 from the five files listed under "Read", at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the files)
reader: Claude (claude-opus-5-6), referee a of two; the other report was not seen
other vendor: yes
claim: five nearby versions of Arrows and Extremal Trees are false: (1) choosing the set from the same row, for k = 4 at every n from 4 on; (2) a clique short by one diagram; (3) arrow covers with no bound on overlap; (4) extremal-tree covers with no bound on overlap, for the stronger sibling condition; (5) families of partial maps closed under all restrictions, already for d = h = 2.
verdict: holds as written

## The claim as I understood it

Each principle says: for all parameters some n works for every input. To refute a version, it is enough to fix the parameters and give a bad input for every n.

| no. | version | what must be shown | verdict |
|---|---|---|---|
| 1 | [Two equal maxima](../results/measurable/arrows/Maxima.md#the-question), with the witness (y, U) required to have y = x | for k = 4 and every n from 4 on, a relation A such that every set C of 2^n rows with one parity of first differences carries 2^(4n) conflicting maps, all bad | holds as written |
| 2 | [Arrows](../results/measurable/arrows/Arrows.md#the-question), with a clique of size q^k - 1 in every block, where q is the number of columns | for every k from 4 on and every n > k, a family with such cliques and no good member | holds as written |
| 3 | Arrows, where on every block each horizontal function contains at least one diagram of the family, with no upper bound on how many | for every k from 4 on and every n > k, such a family with no good member | holds as written |
| 4 | the [cover theorem for trees](../results/rw/conflicting-trees/README.md#stronger-cover-theorem) with the upper bound on multiplicity removed, and with the parity condition on all sibling pairs | for d = 2, k = 6 and every n, a four-coloring such that every full tree of height 6 contains a bad pattern with at most 6 internal vertices | holds as written |
| 5 | the [rank formulation](../results/rw/conflicting-trees/Alternatives.md#3-the-exact-obstruction-to-hereditary-closure) by partial maps, with the family also closed under restrictions | for d = h = 2 and every n, a four-coloring such that no such family exists for either parity | holds as written |

All five are finite statements with explicit constructions. Nothing beyond elementary arithmetic is used, and no published theorem is cited in these arguments.

## Read

- [Rows.md](../results/measurable/arrows/Rows.md), the section "The counterexample", line by line.
- [2026-12-30-arrows.md](../results/measurable/overlapping-covers/notes/2026-12-30-arrows.md), the sections "The finite rule", "A clique short by one fails" and "Unrestricted covers fail" (with its subsection on linear overlap), line by line.
- [Alternatives.md](../results/rw/conflicting-trees/Alternatives.md), "Common conventions" and section 3, with the definitions of section 2 that it uses.
- [README.md of the trees](../results/rw/conflicting-trees/README.md), "The principle" and "Stronger cover theorem".
- [RW.md](../results/program/quantifier-tradeoffs/RW.md), "Why we still need adaptive offers".
- For definitions: [Arrows.md](../results/measurable/arrows/Arrows.md), the question and the extremal family in [Maxima.md](../results/measurable/arrows/Maxima.md), and "Prescribing counts" in [MATRIX.md](../results/rw/three-questions/MATRIX.md).

## Checked

**1. Same row.** With k = 4 the set B = [5,n] has the required size n - 4, and it is empty at n = 4.

- *Even.* The last position 2n is even, so C contains two rows that differ only there. They have the same t, because t is read from odd positions. On the row ending in 0 the only set with even third member is U_0(t), and four visible members need h at least t. On the row ending in 1 it is U_1(t), with t - 2 members at such h. The input {1,2,t} beats it, and the cut at t - 2 loses the mark t. So the two maxima differ.
- *Odd.* All odd positions split, so every t occurs. Only B has odd third member and enough members. The cases b = 0 (h < t) and b = 1 (h at least t + 3) follow as stated. The switch from 1 to 0 in the sequence of last bits then gives h at least t + 3 and h < t + 1. At n = 4 there is one value of t, and either last bit is impossible.
- *Count.* Fixing at most two arguments, padding to four and taking all answers gives exactly 2^(4n) maps. C has at least 16 rows, so padding is possible.

**2. Short by one.** Every projected start has one mark because h > k. An end that advances would need more than a marks and must equal a projected start, so nothing advances. Stopping forces each output to equal its input. That is the one deleted diagram. The fraction q^(-k 2^n) of uncovered functions is also right.

**3. Unrestricted covers.** Projected starts have at most two marks, and a is at least 4, so all arrows must stop. The bit string runs from 1 to 0 and so has a descent. A descent at i forces i < h < i + 1, at the two sentinels as well. Since n > k, each descent uses at least one real start and at most two, so padding by the k dummy starts works. Each function contains exactly one diagram per descent. The bound floor((n-k+2)/2) is right and is reached. The lower bound (n-k)/b^k in the subsection also holds.

**4. Tree covers.** The coloring has prescribed counts that are visible at each prefix, do not increase, and end at 1. The cyclic palettes realize them because each node has four children. In a full tree, look at the children of the root and of the depth-one vertices.

- If two sibling pairs there have different parities, the pattern through the two parent vertices fails at every t.
- Otherwise all these sibling sets have one parity p. Each has 2^n members, so it is inclusion-maximal and the two-row obstruction applies. It gives two points of depth two, or one, with no good scale of parity p. The pattern through them contains a sibling pair, so only scales of parity p are possible. It has at most five internal vertices.

The obstruction itself is right. For Even, one first row with both choices of the first bit of row two needs t at least 2j and at most 2j - 2. For Odd, every j from 2 to n occurs, and the good sets are the intervals i < j or i > j, so their common intersection is empty. Pairwise meeting intervals of integers have a common point, so two of them are disjoint or one is empty. The case n = 1 also holds.

**5. Closure under restrictions.** Even fails already when a singleton is extended by a second input with the same first rank. For Odd, one-point extension keeps the first offer, and restriction to the new input then gives a singleton at the next marker. The chain from j = 2 to j = n ends at a singleton with no good scale. The case n = 1 has no good scale at all.

**By computer.** I wrote one script from the definitions. I did not run the scripts in the repository.

- Version 1: odd case for n = 4 to 11 with every assignment of last bits, even case for n = 4 to 14.
- Versions 2 and 3: k = 4 and 5, n = k + 1 to k + 4, all levels a < h, all outputs.
- Versions 4 and 5: the actual coloring for n = 1, 2, 3. For n = 1 and 2, and for Odd at n = 3, I searched all offers: no fixed tree of offers works, and the largest family closed under restrictions is empty. For Even at n = 3 I used a sample of offers.
- I also recounted the 83,204 triples mentioned in Rows.md by a formula.

No exception was found.

## Not checked

- The equivalences in the same files: the same-row variant in Rows.md, the reduction for bounded overlap, the double cover example, the positive part of the cover theorem, sections 1 and 2 of Alternatives.md, and the equivalence of the rank formulation with RW. The refutations do not use them. They matter only for how close each false version is to a principle.
- The repository's check scripts, the remark on one computable coloring for all widths, and the files UNIFORM.md, Stopping.md, Proofs.md and Rooted.md.

## Findings

Errors: 0. Gaps: 0. Minor: 4. None affects a conclusion.

1. Place: the claim's short title, and Rows.md, first paragraph.
   Problem (minor): the same-row refutation concerns Two equal maxima. It is not an argument about the displayed Arrows question with a same-row witness. The principle page says this correctly; a short summary can lose it.
   Repair: say "in the form with two equal maxima" wherever the result is listed.
2. Place: README.md of the trees, last paragraph of "Stronger cover theorem".
   Problem (minor): three short steps are left to the reader: sibling sets of one parity are maximal because of their size; the pattern in the second case contains a sibling pair, which fixes the parity of t; and the parameters are d = 2, k = 6. The bound "at most six ... when those nodes are at depth at most two" is loose, since only parents at depth zero and one are inspected.
   Repair: add one sentence for each.
3. Place: the same paragraph, "take its prefix counts below 2n and set the final leaf count to one".
   Problem (minor): RW.md has a finite coloring and an infinite one, and it is unclear which is meant. The marker defaults to n in the first and to infinity in the second.
   Repair: name one. The argument works for both.
4. Place: Alternatives.md, section 3, the Even and Odd paragraphs.
   Problem (minor): the text does not say that the Even half uses no restrictions, so that only Odd uses the closure condition. In Odd, the first step needs no extension if the given singleton already has j = 2, since extension is offered only at a new input.
   Repair: one clause for each.

## Confidence

About 98 percent for each of versions 1, 2, 3 and 5, and 97 percent for version 4. An error in my reading of a definition would change this, most likely the meaning of "cover" in version 4 (I used: at most k internal vertices, full trees of height k) or of "extend by any one new input" in version 5. A single n where some construction has a good member would refute the corresponding item.

## What the result depends on

Nothing else in this repository beyond definitions and the elementary realization of prescribed counts, which I checked here. The five files are drafts for these claims. I changed no status.
