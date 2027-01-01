# Report: other forms of Delayed Deletion, left-edge colors, and a refuted coloring

Written by Claude (claude-opus-5-6) on 2026-12-31 from the five files listed under "Read", at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the files)
reader: Claude (claude-opus-5-6), referee a of two; the other report was not seen
other vendor: yes
claim: over PA, Delayed Deletion is equivalent to its forest, tree-color and monoid forms; the tree form with the rewrite tested along the left edge is equivalent to the Laver period statement; and one explicit width-four coloring passes the root tests but fails one level down the left edge.
verdict: holds as written

## The claim as I understood it

DD says: for every k there is a finite set of masks such that every pair A, B has an answer C in the set, with CA = AB and d(C) = A(d(B)), and some member H has d(H) = 0 and H^k(0) below the marker. Here d is the first moved point.

1. **Forests.** DD holds exactly when there are arbitrarily tall families of rooted forests on one finite vertex set, with nested root sets, such that for all a, b some c in the family satisfies ac = ba and Fix(c) = a^{-1}Fix(b). The same is claimed for arbitrary self-maps, with periodic points in place of roots.
2. **Tree colors.** DD holds exactly when, for every k, some finite palette colors the binary trees through every depth, subject to (E) and the rewrite (D) at the root, with the kth right comb not in the last color. Testing (D) along the right edge changes nothing. The form is also equivalent to a question about finite tables. The order on the colors can be replaced by a tournament.
3. **Monoids.** DD holds exactly when nilpotent elements of finite monoids with zero, chained idempotents and rule (M) have unbounded index. There is also a version with point stabilizers.
4. **Left edge.** If (D) must also hold after right arguments are appended, the color form is equivalent to LT (unbounded first-row periods in the Laver tables). Left combs suffice as the appended arguments, and allowing all contexts gives the same principle.
5. **Refuted hope.** A DD board together with a choice of answers gives a coloring that passes the root tests. That same coloring need not pass the left-edge tests. This does not separate DD from LT, and the files say so.

| part | place | verdict |
|---|---|---|
| 1 | README.md, "DD and the forest theorem" | holds as written |
| 2 | Trees.md | holds as written |
| 3 | Monoids.md | holds as written |
| 4 | Left-edge.md | holds as written |
| 5 | Checks.md, first section | holds as written, recomputed |

## Read

- [README.md](../results/delayed-deletion/forests-and-tree-colors/README.md), [Trees.md](../results/delayed-deletion/forests-and-tree-colors/Trees.md), [Monoids.md](../results/delayed-deletion/forests-and-tree-colors/Monoids.md), [Left-edge.md](../results/delayed-deletion/forests-and-tree-colors/Left-edge.md) and [Checks.md](../results/delayed-deletion/forests-and-tree-colors/Checks.md), line by line.
- [check.py](../results/delayed-deletion/forests-and-tree-colors/check.py), read but not run.
- The statements on the pages [dd.md](../principles/dd.md) and [lt.md](../principles/lt.md).
- Dougherty and Jech, [section 3, pages 9 to 12](https://arxiv.org/pdf/math/9209202#page=9).

## Checked

**Forests.**

- The count equivalence, a(j) ≤ i exactly when j ≤ A(i), gives Fix(a) = [0, d(A)] and the reversed composition. A DD answer is therefore exactly a root-preserving and edge-preserving map, in both directions. The ban on collapsed edges is exactly the inclusion of a^{-1}Fix(b) in Fix(c).
- For arbitrary cycles I rechecked all four steps. Step 1 uses (2) with the two roles exchanged, which is allowed because (2) is required for every ordered pair. Step 2 uses that a permutes P(a). Step 3 applies step 2 to b and F, and F is properly below P(b) there. In step 4 the restricted family is still closed, because P(c) contains P(b), which contains P(h).

**Tree colors.**

- Deductions 1 to 3 follow from (E) and (D) alone. The replacement of (x, y) by (yx, yy) keeps the product color and strictly raises the second color, so it must stop, and it can stop only in a contradiction. Nothing assumes that equal colors can be exchanged before deduction 2 proves it.
- The bounded version is correct. At most s - 1 increases of the color set can meet s + 1 disjoint blocks. There are B + 1 nested nonempty row sets and at most B rows, so two consecutive sets agree. The longest term used in the square has depth t + B + 2, the end of the block. The quantifier order (one palette, then every depth) is respected, since one board serves all depths.
- In the unordered version I redid the three bullets and both cases that follow. Each use of "apply the claim again" has a genuine directed triangle as its hypothesis. A direct count puts the largest depth near A + 5s + 12, below the stated A + 6s + 20. The example with a missing edge is correct.

**Monoids.**

- The answers for cuts are correct, including an index sent to the marker and pairs of cuts. The products on both sides give complete answers. Every idempotent mask is a cut.
- The equivalence of XAB = XA with ℓ(X) ≤ A(d(B)) holds also when B is the identity.
- In the converse, one c is chosen for the e with the largest Me. I checked that any other x with xab = xa lies in Me: its own answer d has an idempotent power f with fab = fa, so Mf lies in Me. This is the critical step, and it needs only the chain on the ideals Me.
- The remark on adjoining a zero is right in all cases. In the stabilizer version I checked that stabilizers of different points differ, that the maps are monotone with steps zero or one, and that the lift at the greatest x fixes exactly the points up to x.

**Left edge.**

- *From LT.* The valuation coloring satisfies (E) by projection to size 2^(r+1). (D) is an equality of table elements, so it survives every context. A single table serves all depths.
- *Erasure.* The chain is uv, t(uv), (tu)(tv), ((tu)t)((tu)v), (tu)v. The two outer comparisons use one continuation fewer. The first factor (tu)t has color at least r because prefixing never lowers a color. No left argument is replaced by another of equal color.
- *First returns.* The index doubles or stays at each cutoff. The colors strictly between are below r, so the new first index is exactly 2m. Hence the last color first appears at a power of two.
- *Rows.* The recursion is the defining recursion of the Laver table, and it refers only to later rows and earlier columns. The identification is therefore with the actual table and not just with something similar.
- *Period.* The k outputs are distinct because the right-comb colors strictly increase. Prefix congruence is used only from the root tests, where it is proved.
- *Budget.* Erasure from starting depth p with d arguments needs about p + 3d + 3 levels. Doubling costs at most Q units and the row induction at most Q^2. Both fit below D, and the available depth 10D + 10s + 20 is ample. One finite coloring suffices, so the two-quantifier form is justified.

**Base theory.** Every construction is a finite, explicitly bounded object, and every induction is on a bounded statement or a statement about such objects. I found no compactness step and no infinite branch. PA is enough.

**Cited theorem.** I looked up Dougherty and Jech. Inequality (3.2'), Proposition 3.2 (a), (c), (d) and the proof of Theorem 3.1' give what is used: entries above the row number, power-of-two periods, reduction to smaller tables, periods that never shrink, and left distributivity.

## Verified independently

With my own short scripts, in under two seconds:

- **Width four.** The 14-mask board is complete. The listed answer 0011 for (1010, 0110) is legal. All 14^3 root rewrites preserve color and (E) holds on all pairs. The values are u = 0010 and v = 0011, both of color 0, then ux = 1111 of color 4 and vx = 1110 of color 3. The right combs have colors 0, 1, 2, 4. This is exactly the table in Checks.md.
- **Width five.** With least answers on the 26-mask board, the same expressions give root color 0 twice, then 5 and 3. The starter survives three passes.
- **Laver tables, levels 1 to 6.** (E) holds. The first-row periods are 1, 2, 4, 4, 8, 8 and the numbers of masks are 2, 4, 8, 14, 26, 42, as printed in Checks.md. At every level these masks are closed under composition and satisfy rule (M).
- **Cycles.** For 49 nonempty families of self-maps on four points, each the largest family closed under (2) for a random chain of periodic sets, every inverse-image map was a mask with the predicted first move.
- **Small color tables with one element per color.** For one to three ordinary colors, all solutions of (E) and (D) satisfy deductions 1 to 3. With three ordinary colors in a directed cycle there is no solution.

## Not checked

- I did not run check.py. Its exhaustive counts for families on two and three points are not confirmed here.
- The scripts do not test the finite depth estimates. I checked those by hand.
- Two linked files were not read: the [DD handoff](../results/delayed-deletion/laver-reversal-attempts/DD-research-handoff.md) and the [successor theorem](../results/delayed-deletion/laver-reversal-attempts/dd-successor.md). They are cited as earlier work, and no step depends on them.

## Findings

No error and no gap. Four minor points, none of which affects a step:

1. Place: Checks.md, "A concrete distinction between witnesses", first paragraph.
   Problem (minor): the text does not say that the exception is what produces the failure. With the least answer everywhere, u and v are both 0010, and this triple no longer fails. So the refuted coloring is the one with the exception, not the least-answer coloring at width four. At width five the least answers themselves fail.
   Repair: say this in one sentence.
2. Place: Left-edge.md, "Erasure", last sentence.
   Problem (minor): a reader may take it to say that (D) below the root is used only there. "First returns" and "Rows" also apply (D) with arguments still to be appended.
   Repair: say that those two steps use the left-edge contexts too.
3. Place: Monoids.md, "From DD", first paragraph.
   Problem (minor): the order of the two inductions is not stated. It matters slightly: first fix a generator on the left and build up the right factor, then build up the left factor, so that the intermediate answers are available for every right argument.
   Repair: state this order.
4. Place: Left-edge.md, "Classical facts", the link text, and "Finite budget".
   Problem (minor): the link text has a stray mark before "3, Proposition 3.2", where a section sign is meant. The letter D names both the distributive test and the number of continuations.
   Repair: correct the mark and rename the number.

## What the result depends on

- Dougherty and Jech, section 3: published, and its statements and the proofs of the parts used were read.
- No other result of this repository. The forward direction of the left-edge theorem uses the Laver tables directly, not the separate proof that LT implies DD.
- DD implies LT stays open. Nothing in these files claims it.

## Confidence

About 96 percent that the equivalences and the left-edge theorem are correct as stated, and over 99 percent for the width-four example. My view would change if a term in the erasure or doubling argument were shown to exchange two trees of equal color on the left without justification, or if a finite coloring passed the left-edge tests to the stated depth while its palette's table had a first-row period below k.
