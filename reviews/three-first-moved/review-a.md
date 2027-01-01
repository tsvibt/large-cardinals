# Report: Three first moved numbers cost nothing (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/unf/one-infinite-family/three-first-moved.md](../../results/unf/one-infinite-family/three-first-moved.md). The note was not yet committed when it was read. The text read has SHA-256 beginning 7b9d9c3d0f04, and its script has SHA-256 beginning 3c42168a6fae. The last commit before it was 528de8b. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and did not see the report of reader b
other vendor: no. The writer and the reader are the same model, so they can share blind spots
claim: (Theorem) For all 1 ≤ k < l there is a primitive recursive family with the row law that answers all requests (0,b) and (b,b) with b ≥ 1, all (k,b) with b ≥ k, and all (l,b) with b ≥ l; RCA₀ proves this as one sentence about all k and l. (Corollary) The same for any m₁ < m₂ < m₃ in place of 0, k, l. (Observation) The two inequalities of section 7.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Theorem | holds as written |
| Corollary | holds as written |
| Section 3, the requests (b,b), (0,b), (k,b) with the second kind of place | holds as written |
| Section 4, the new rows, Claims A and B | holds as written |
| Section 5, the row law | holds as written |
| Section 6, M1 to M4, size, base theory | holds as written |
| Observation in section 7, parts 1 and 2 | holds as written |
| The remarks around the Observation | a description of an obstacle. They prove nothing about four numbers, and the note says so |
| Section 8 | reproduced |

## Checked

**The logical skeleton.** The step for one request starts from an arbitrary marked table, so nothing depends on how the table was made. The definitions in section 4 go by recursion on the point. Row (f,v,t) uses only row t, and t < p(f). Claim A for f uses M3 and M4 of the old table and Claim A for smaller places only. Claim B is the same. So there is no circle between "the rows are defined", Claim A, and Claim B. In section 5 the row (f,v,s) uses that row s respects its arguments, and s is smaller. In the case g = p(x), q = (f,v,t), the smaller argument t is used for the same g. M2 to M4 for the new table use only smaller rows and points.

**Facts F1 and F2.** Both use that the block of 0 moves rigidly when d_u ≥ k. F2 uses disjointness of a place of the first kind from the block of k, which is of the second kind. M1 gives this. Rows u with d_u < k may have any first moved number below k. The definition R2 covers them, because then the domain ends inside the block of p(πf).

**Section 3.** The new places were checked for every kind of row, the last row included. For (k,b): a point (e,u) with u ≥ k between the images of πf and f forces e ≥ πf, by disjointness. This is the one place where M3 for the new table could have failed.

**Section 4.** No insertion is made inside a block or directly after p(πf+k−1). The image of σ is an interval. The domain of each row is exactly the initial segment that is claimed, also when f+L = d_x, d_u = k, v+k = d_u, or D_t = p(πf). Every value lies below its row. For f = k the gap is empty and the old rows come back.

**Section 5.** The criterion "g respects q" is right, also at r = D_q and above it. I computed every case again. In the four cases with c_u and c_v, all points that are named exist: u0+k ≤ d_uv, v0+k ≤ d_u, and v0 ≥ l and u0 ≥ l by F2. The equations used are (uv)(u0) = u(v0) and, for c_u ≥ k, u0 = 0. Each use of the law or of Lemma 1 has its arguments below the size of the row.

**Section 6.** M2 for p(f) has two cases, uk = k and uk ≥ l. The formula π′(i_f(uk)) = i_f(u0) is right in both. M3 and M4 were checked for t inside blocks, where the row is inactive and c_t = t. In the case π w ≥ l, a point (f,v,t′) after (f,πw) has v ≥ πw, again by disjointness.

**Order of the requests.** Before number b is treated, N ≥ l + 2(b−1) ≥ b. The requests (k,k) and (l,l) are of the form (b,b), so no request of the Theorem is left out.

**Size and base theory.** The recursion s_{x+1} ≤ (M+1)(s_x+1) gives the bound (M+2)^b. One step is an elementary function of the coded marked table, k, l and b. Its iteration is primitive recursive, and RCA₀ proves that it is total. The sentence "if the table is marked, then the next table is marked, extends it, and answers the request" has only bounded quantifiers over the coded tables. So the inductions inside one step, and the induction over the stages, are available in RCA₀. Since k and l are parameters of the computation, one sentence for all k and l is proved. No comprehension beyond computable sets is used.

**Corollary.** The law after m₁ inactive rows was computed again. Requests (a,a) with a < m₁ are answered by the inactive rows, and (m₁,m₁) by row m₁.

**Observation.** In part 1, 1 < d_u holds because t < d_u and t ≥ 3. In part 2, p(x) ≥ x gives p(v) > 2, so the row p(v) is active. Then d_{p(v)} = p(d_v) ≥ p(3) > u, so Lemma 1 and part 1 apply.

**By computer.**

- The script of the note was read and run again, in 84 seconds. It gave the numbers that section 8 states.
- I wrote a second program from the text, without using code of the first. It makes random small tables that obey the row law, not only tables that the construction produces. It chooses random places that satisfy M1 to M4. Then it carries out the new step for every possible b. For (k,l) in (1,2), (1,3), (2,3), (2,4), (3,4), (3,5) it made 67,162 marked tables through at most l+9 and 329,441 new steps. In each it tested the full law for the new rows, M1 to M4, the old places, the last row and the size bound. Nothing failed. About 7,800 of the tables have an active row that fixes 0 and moves another number of the first block. About 1,760 have a place with π not 0. The program is not kept in the repository.
- Part 1 of the Observation held in all 260 cases found in tables of the construction. Part 2 was checked by hand only.

These runs are tests of examples.

## Not checked

- Lemma 1 and the row law for the constructions of Theorems 1 and 3 in the [source note](../../results/unf/one-infinite-family/README.md) were read again and agree with their use here. I did not write a new proof of them.
- The guess about growth in section 7, and the remark that a Vopěnka cardinal gives finite tables for four numbers. The second rests on a draft, as the note says.
- No literature was searched. The note cites no published theorem.

## Findings

No gap. No repair is needed. Two remarks for the writer:

1. Place: section 9, second item, "a set of first moved numbers with strength has at least four members".
   Remark: this is meant for the supply with all requests (b,b) added, as in the Theorem. It is right in that sense. Three words would say so.
2. Place: the source note, the end of section 6, the row on strength in section 8, and the fourth item of section 9.
   Remark: they call the question for three first moved numbers open. If the status of the present note is raised, they need a pointer to it. This is not an error in the present note.

## What the result depends on

- [One infinite family of increasing lists](../../results/unf/one-infinite-family/README.md), section 1, Lemma 1, and the constructions of Theorems 1 and 3: checked by a second reader of the same model as the writer.
