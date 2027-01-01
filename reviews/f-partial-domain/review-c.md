# Report: Between P and F: how far can a row stay alive by elementary means? (reader c, on the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/f/partial-domain-variants/README.md](../../results/f/partial-domain-variants/README.md) at commit b1fbe0eace90. The SHA-256 of the note began with da958d689a10, that of the script with 391cd918e519. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6). The repairs are by another job of the same model
reader: Anthropic Claude (claude-opus-5-6), a fresh job that wrote neither the note nor the repairs, and opened reports a and b only after it had its own verdict on every proof
other vendor: no. Writer and all three readers are the same model, so they can share blind spots
claim: Theorems 1 to 6 and Propositions 7 and 8 of the note, as they stand after the repairs. (1) V^h is equivalent to F over PA. (2) U_φ is equivalent to P over PA for φ = f(b) with f provably total, and for φ = f(N) with f provably sublinear. (3) A fixed fraction of the interval gives M, hence G, hence no primitive recursive bound. (4) V_r gives S_mix for fixed r, and S₁ for r up to 2^⌊K/2⌋ − 1. (5) A witness for F((r+1)k), k ≥ 4, gives a table with V_r(k) in which no four levels pass with r − 1. (6) After thinning, a remaining failure uses the input mark and the tested mark in its rows. (7) Some variants are equivalent to P over PA and have no primitive recursive bound. (8) With at most four marks only one two-row configuration is left.
verdict: holds as written

The verdict is for the theorems, the propositions and their proofs. Two remarks outside the proofs needed a word. I made both changes, and they touch no theorem.

## Verdict per part

| part | verdict |
|---|---|
| §2, facts A1 to A4 and the table of readings | holds as written |
| Theorem 1, with the new conditions on h | holds as written |
| Theorem 2, Step 1 | holds as written. It repeats §2 of the [block note](../../results/f/stretched-probes/README.md), a draft, which I also went through |
| Theorem 2, Steps 2 and 3 and both choices of lengths | holds as written |
| Theorem 3, with the new last sentence | holds as written, given the growth bound for G |
| Proposition 7 | holds as written, given the same bound and the witnessing theorem |
| Theorem 4, with the new definition of c⁺ | holds as written |
| Theorem 5 and "Consequence" | holds as written |
| Theorem 6 | holds as written |
| Proposition 8 | holds as written |
| §4, the remark on a witness that dies at once | holds with the repair named (finding 1) |
| §8, the two items on readings | holds with the repair named (finding 2) |
| §6, the four failed repairs, and what is said about the walk tests | read, no fault seen. Not certified: these lines rest on draft notes |

## Checked

**Theorem 1.** Kept marks are old marks, and a kept d after c is at least the h-th old mark after c. For a function h, unboundedness of K/h(K) is what is used, and totality is needed to speak of h(K).

**Theorem 2.** I redid the block construction. Changing a representative on the left is harmless because R_j sends the root at j' ≥ j to e. On the right, x(j(s)) ≥ j(v) because v ≤ x̂(s). In left distributivity I did the cases X∗Z = E, X∗Y = E with X a root, X∗Y = E with X not a root, and both ordinary. The caps agree in each. Λ is closed under x̂ because lengths do not decrease and x(i) ≥ i. In choice (a), p_b is the number of the level b_0 in the new table. In choice (b), N = nM. Both give M_b − 1 at least φ. PA can run the recursion because it proves f total.

**Theorem 3.** In (a), u(c) < u(q) because u(q) is ordinary. In (b) there are m old marks after t and up to c, because t and c are both kept. Each doubles the distance from b. The values of b, c and N do not change when marks are dropped, so φ does not change either.

**Proposition 7.** This text had no reader before.

- (a) The last k of 2k marks lie at level k or higher, and every level is below h(k) < f(k) ≤ f(b). So U_φ tests each kept t. This gives M(k) with at most h(k) levels for all large k, against Theorem 3(a). For f = A, "i ≤ b + A(b)" is decided by asking whether A(b) ≤ i − b − 1, so the test is primitive recursive.
- (b) For M = A(n + 1) I checked both ranges of z. The bound M − 1 is an integer, so rounding up does no harm. In the second half, k < 2^(j+1) and N ≤ h(k) < A(j + 1) give s(N) ≤ j. Then 2^m ≥ log₂ k, as needed. For k = i² and large i, m ≤ i, so at least i marks are kept. A given primitive recursive bound may be replaced by a nondecreasing one, as the text assumes.

**Theorem 4.** (a) The distance bound 2^(j−1) starts at j = 1. The square test uses c − x(p) = x(b) − x(p) ≥ b − p. (b) I went through i ≤ a, i = b, i ≥ f, b < i < f, and a < i < b with f below, at or above c. The mark f⁺ is at most the spare mark q between f and c, because q is in the list L. For f > c the color ">" is impossible because c itself can be q.

**Theorem 5.** The cut value x(c − r) lies strictly between c and the next old mark. That mark exists because r ≥ 1. The added roots make c − r, …, c − 1 the last r levels of H before c. For an arbitrary row V of H, the two displayed equations follow by repeating A2, also where values are ∞. The rightmost generator has ordinary first and second images, so it is one of the X_abc. D sends levels of H to levels of H. So V kills the r-th level of H before γ, and the test with r − 1 exempt levels includes it for every δ.

**Theorem 6.** The spare mark exists on the needed side each time. V does not change when a mark that no row uses is replaced.

**Proposition 8.** This text had no reader before. I went through all orders of u against a, b, f, and then of v and w. In each branch I recomputed the value of g∗h that the text uses, and counted the marks. The branch list is complete. With u < a the four marks are u, a, b, f, so v and w lie in {a, b, f}, and the three choices are the ones treated.

**Base theory.** All proofs are about one finite table, with Ramsey's theorem for fixed arity in Theorems 4(b) and 6. PA is enough. Primitive recursive arithmetic is mentioned only for statements with a primitive recursive test.

**Computation.** [check.py](../../results/f/partial-domain-variants/check.py) ran in 3.5 seconds and printed what §8 reports. I also wrote programs of my own, which are not kept.

- *Blocks:* 97 block tables over small subalgebras of the classical tables with 8 to 64 elements, all satisfying the order condition, with random nondecreasing lengths. Closure, order and the start of each product held in all cases. Distributivity was tested on all triples, or on 400,000 random ones in the three largest tables.
- *Theorem 2, lengths:* on the 31-element table with four marks I used the lengths 2, 4, 8, 16, 32 (from f(x) = x + 1) and the equal lengths 6 for f(N) = ⌊√N⌋. All claimed values x(a + s) = b + s and x(b + s) = c + s came out.
- *Theorem 5:* 753 random partial families of trimmed rows in tables with 128, 256 and 512 elements, r = 1 or 2. All 4,256 rows with three ordinary levels kill the r-th level before the third one. These are not complete marked families.
- *Proposition 8:* all pairs of triple rows in the classical tables with 64 to 4096 elements, with readings c − j for j up to 3 and with p and c also allowed outside the rows. No case with at most four marks occurs, not even the displayed one. So the proposition was not contradicted, but these tables do not test its one positive case.
- *The composed row of §6, fourth repair:* T∗g is ∞ at t in all 138,069 cases in the same tables, counting only rows that respect the order condition of §2. I have no proof.

## Not checked

- The growth bound for G. I read its statement and proof once and rely on the [summary of two reports](../2026-12-31-claude-f-variants-and-growth-summary.md).
- The witnessing theorem for primitive recursive arithmetic, and the standard facts on the Ackermann function. Both taken on trust.
- The construction of P, the walk criterion and the marks-only form. They are used in remarks, or to drop the hypothesis P from Theorem 2.
- No literature search was made. None of the steps needs one.

## Findings

1. Place: §4, the paragraph after the choice for (b).
   Problem: the row [x, c_1] is said to be ∞ "at b_1" whenever M_c ≥ 2. If M_b = 1, there is no level b_1.
   Repair: "at the level just after b_0". That level is b_1 or the first level of the next block. Its image is at or above c_1 in both cases, so the cut sends it to ∞. Done.
2. Place: §8, "The open reading" and "Readings with spread marks".
   Problem: the full classical table does not satisfy the order condition of §2 from 32 elements up, because row 1 makes too many moves. The script also counts pairs with such rows as candidates. So "no local law forbids the reading" does not follow from the count alone.
   Repair: generate the subalgebra for each pair found. I did this for the 60 pairs in the table with 128 elements, and for all 4, 24 and 112 + 2 pairs with spread marks. In each the order condition holds. So the counts and the conclusion stand. The text now says this. Done.

## The gaps named by reports a and b

I read both reports after the above and compared each finding with the present text.

| finding | closed by the present text? |
|---|---|
| a1, "elementary" for every computable f | yes. §1, §4, "The border" and §7 state the conditions, and Proposition 7 proves that they are needed |
| a2 and b1, Theorem 5 needs a witness for F((r+1)k) | yes, in §1, in "Consequence" and in §7 |
| a3 and b6, base theory | yes, in Theorems 1 and 3(b) |
| a4 and b3, "smallest configuration" | yes, by Proposition 8 and the example with five marks |
| a5, status words | yes |
| b2, "every witness" | yes. The new example had the small slip of finding 1 |
| b4, rows that die at t | yes. The text claims only what is known |
| b5, the row 4 → 16 → 65536 | yes |
| b7, "next mark" | yes. c⁺ and f⁺ are fixed before the Ramsey step |

## What the result depends on

- The [action facts and the growth bound for G](../../results/f/full-domain-triples/drafts/huge-P-variants.md): the growth bound is checked by a second reader, in two reports.
- The [block construction, §2](../../results/f/stretched-probes/README.md): draft. Three readers of this note have now gone through that section without finding a gap. This report does not change the status of that file.
- The [walk criterion](../../results/f/compatible-rows/README.md) and the [marks-only form](../../results/f/strict-overlap/README.md): drafts, used only in remarks.
- The [construction of P](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md): checked by a second reader with stated assumptions. Used only to drop the hypothesis P.

Whether V_r implies F stays **open**. I found no argument for either side.
