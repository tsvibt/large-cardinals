# Report: Three first moved numbers cost nothing

Written by Claude (claude-opus-5-6), an AI system under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/three-first-moved.md](../../results/unf/one-infinite-family/three-first-moved.md). The note was not yet committed when it was read: the repository stood at commit 73288f3e9215, and the SHA-256 of the note begins 7b9d9c3d0f04. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the note and did not read the other report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading
claim: the Theorem (for all 1 ≤ k < l there is a primitive recursive family with the row law that answers all requests (0,b) and (b,b) with b ≥ 1, all (k,b) with b ≥ k and all (l,b) with b ≥ l, and RCA₀ proves this as one sentence about all k and l), the Corollary for any three first moved numbers, and the two-part Observation of section 7
verdict: holds as written

I found no error and no gap in the Theorem, the Corollary or the Observation. The findings below are small matters of wording. None is needed for the proof.

## Checked

**Definitions and start.** The words agree with section 1 of the source note. The starting table satisfies M1 to M4. In the order of section 2 every request has b ≤ N when it is treated. Facts F1 and F2 follow from M2 at the place 0 and from disjoint blocks. Requests (k,k) and (l,l) are covered by the kind (b,b).

**The known steps (section 3).** I checked M1 to M4 for the places of both kinds after each of the requests (b,b), (0,b) and (k,b). This includes the last row, whose domain contains old places only because b ≤ N. In the step (k,b) no point is inserted inside a block of the second kind, because such a block is disjoint from the block of every e in Z.

**The new step, definitions (section 4).** I followed the recursion on points for R1, R2 and R3. Small cases tried on purpose:

- d_u < k, k ≤ d_u < l and d_u = l in row (f,u). For k ≤ d_u < l condition M2 says nothing about the block of k. The proof does not use rigidity there.
- c_u = d_u, and a row with c_x = d_x in R1;
- f + L = b, where the segment of f stands after the last p(x);
- u·k = k with c_u > k, and u·0 = 0;
- a domain end D_t equal to p(πf) in R3.

In each case the map is defined on exactly the stated interval, is strictly increasing, and has its values below the row. Claims A and B hold. M3 and M4 are used exactly where they are needed.

**The row law (section 5).** The criterion is right, including the arguments at the domain end and beyond it. I recomputed every case. In the four cases for r = t in G_f, the two inequalities that make the right sides defined are correct: u0 + k ≤ d_{uv} because u0 + k − 1 = u(k−1) < u(d_v), and v0 + k ≤ d_u because v(k−1) < v. The induction is not circular: the law for (f,v,s) uses the law for s < (f,v,s), and the law for p(x) at (f,v,t) uses the same law at t < (f,v,t).

**The new marks (section 6).** M1 to M4 were checked for each kind of row and each kind of place. The old places keep their numbers and their π, so the marked tables extend one another.

**Size and base theory.** The estimate s_{x+1} + 1 ≤ (M+2)(s_x + 1) is right. Iterated along the stages it gives a primitive recursive bound, not an elementary one, and the note claims no more. The statement about all stages has a decidable matrix, and k and l are only parameters of one primitive recursive definition. So RCA₀ proves the sentence for all k and l, nonstandard ones included.

**Corollary.** The shift by m₁ sends an answer to (a,b) to an answer to (m₁+a, m₁+b). Requests (b,b) with b ≤ m₁ are answered by the inactive rows b. The case m₁ = 0 is the Theorem itself.

**Observation.** Both parts were checked line by line. In part 2 the products and all arguments lie in the ranges where the law applies, and p(d_v) = d_g holds because an active row takes its own number only at its domain end. The hypotheses of part 2 are not empty in a family that answers all requests with first moved number 0, 1, 2 or 3. Choose t for (0,2), then v for (2,d) with d ≥ max(t,3), then u for (1,3), then p from an answer to (3,D) with D above all of them.

**The script of the note.** I read it and ran it. It took 83 seconds. Every number in section 8 of the note came out again: the pairs, the 5,084 steps of the new kind, the largest table through 598, the counts 1,290, 3,429 and 165, and the list 3, 5, 6, 9, 11, 12, 16, 19, 21.

**A second program.** I wrote another program from the text of the note, with points kept as symbols. It is not in the repository.

| test | extent | result |
|---|---|---|
| the step (l,b) from every table through at most 6 that begins with the starting table, with every marking that satisfies M1 to M4, and every b | (k,l) = (1,2), (1,3), (2,3): 118,179 steps | row law, M1 to M4 and the answer hold in all |
| the same from random tables through 9 to 11 | also (2,4): 11,557 steps, new tables through at most 414 | the same |
| the steps (b,b), (0,b), (k,b) from every marked table of the first kind (through at most 5 for the first pair) | 44,184, 44,184 and 33,154 steps | the same |
| the family of section 2, compared with the script of the note | (1,2), (1,3), (2,3), (2,5), up to b = 4, 4, 4, 6 | equal rows and equal marks |
| the shift in the Corollary | m₁ = 0, 1, 2, 3, at most 120 rows each | row law holds |
| part 1 of the Observation | 216 pairs (u,t) in 300 random tables built by the steps | holds |

These tests start from marked tables that the construction itself need not produce. Of the steps (l,b), 65,401 had a place f other than k in F, and 84,213 active rows of the kind (f,v,t) occurred.

**Are M3 and M4 needed?** I ran the step on tables through 6 for (k,l) = (1,2) whose marking violates only M3, or only M4. It failed in 649 of 1,201 and in 407 of 420 cases. So the tests can fail, and the two conditions do real work.

## Not checked

- Part 2 of the Observation was checked by hand only. I had no finite table with its hypotheses to test.
- The row law in the steps (0,b) and (k,b) is taken from the source note, as the note says. My program tested it, but I did not write out its proof again.
- The upper bound from a Vopěnka cardinal, cited in section 7, is a draft elsewhere. Nothing in the Theorem uses it.
- No literature was needed or consulted. The note cites no published theorem.

## Findings

None of these affects the verdict.

1. Place: section 4, proof of Claim B, case t = (g,v,t′).
   Problem: the inequality π′t ≥ (g,v) uses Claim B for t′ and g, since σ_{g,v} is defined only from p(πg) on. The text does not say that the proof is an induction.
   Repair: add "by induction on t, as for Claim A".
2. Place: section 6, "Size".
   Problem: s_x is the number of points below p(x), but there is no point p(b).
   Repair: say that s_b is the number of all points.
3. Place: section 7, the sentence before the Observation.
   Problem: "The next lines make this precise" can be read as a proof that no construction with rigid copies works for four numbers. The Observation proves that certain rows must stretch a distance. It does not define "rigid copies" for four numbers. Section 9 states the limits correctly.
   Repair: for example "The next lines show one thing that such a construction must do".
4. Place: outside the note, sections 6, 8 and 9 of the source note.
   Problem: they still call the case of three first moved numbers open.
   Repair: a dated pointer to this note there when it is merged.

## What the result depends on

- [One infinite family of increasing lists](../../results/unf/one-infinite-family/README.md): section 1, Lemma 1, and the constructions in the proofs of Theorems 1 and 3. Status: checked by a second reader, the same model as the writer.
