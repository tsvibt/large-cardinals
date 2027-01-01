# Report: Delayed deletion and the strength of finite filters, sections 1 to 6

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/statement/delayed-deletion.md` at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), one of two separate readers from the same vendor
other vendor: yes
claim: PA proves that unbounded first-row periods of the Laver tables (LT) imply Delayed Deletion (DD), and that DD implies uniform Σ₁ reflection for PA. Also: the 26-mask board grown from 01101 admits no left-distributive choice of answers.
verdict: holds as written

The lower bound uses one outside theorem, Freund's Theorem 3.12. I checked its statement and its conventions, not its proof. No status was changed with this report.

## The claim as I understood it

A mask of width N is read as the map a that sends i to the position of its i-th 1, with the value N for "none left" and a(N) = N. Such a map is strictly increasing until it reaches N, and a(i) ≥ i. Its first moved position is d(a), with d = N for the identity. A board is a finite set of such maps in which every a, b have some c with c∘a = a∘b and d(c) = a(d(b)). DD says: for every k there are a width N and a board containing a map h with d(h) = 0 and hᵏ(0) < N. Different answers need not fit together.

1. **LT implies DD, in PA.** LT says that for every k some Laver table has a first row of period at least 2ᵏ.
2. **DD implies reflection, in PA.** If DD holds, then for every sentence "there is y with θ(y)", θ with bounded quantifiers only, and every PA-proof of it, the sentence is true. This is one arithmetic sentence, quantified over all proof codes, nonstandard ones included.
3. **The 26-mask board.** No binary operation on this board picks, for each pair, one of the legal answers and is left-distributive.

## What I read, and what I did not

- Sections 1 to 6 line by line. Sections 7 and 8 once, for context. They are **not** covered by the verdict.
- `principles/dd.md`, and the statement part of `principles/lt.md`.
- `results/delayed-deletion/statement/check-delayed-deletion.py`, read, then run. It passed.
- Freund, *A uniform characterization of Σ₁-reflection over the fragments of Peano arithmetic*, arXiv 1512.05122v1: the introduction, Theorem 3.12 with its proof, and the passages that fix the conventions. I did not check the proof of the theorem.
- Hu, *Classical Laver tables and the Wholeness Axiom*, version 1: only the part on tables and row actions (Lemma 3.1 to equation (3.5), pages 6 to 8). The large-cardinal theorem of that preprint is not used in sections 1 to 6.
- Not opened: Dougherty, Qi. The note reproves what it takes from them, and I checked those proofs in the note.
- For the format of this report I looked at the opening of an earlier report on a different claim (the stationary-partition lower bound). I saw no report on the present claim.

## Checked

**§1.** The translation of the board rule into maps is right, also in the order of composition. A board can be reached exactly when a finite set closed under "some answer" contains the starter. The remark on the latest possible start is true: the position a(d(b)) is kept by A, so an answer that started later would keep it too. If a(d(b)) = N then a∘b = a, so all ones is a correct answer. The statement is Π⁰₂.

**§2, composites.** I recomputed both cases, including the first moved positions. They use d(uv) = min(d(u), d(v)), which holds because these maps never decrease a position. All later sections work in the closed family. The starter and its orbit do not change.

**§2, LT implies DD.** The step that carries the weight is the valuation law: the 2-adic valuation of r∗x depends only on r and on the valuation of x. It has a short proof from basic facts. Write 2^(o_m) for the period of row r at level m. Then r∗x is zero at level m exactly when 2^(o_m) divides x. So the valuation of r∗x is the largest m ≤ N with o_m at most the valuation of x. This also shows that the action lists the levels where the period doubles, that it is strictly increasing below N, and that its first moved position is the valuation of r. With left distributivity, equation (1) follows for a_(r∗s), a_r and a_s. Existence of the tables, reduction between levels and "stays or doubles" are finite inductions, available in PA. Under LT, ordinary induction on k gives a level at which the first k points of the orbit of 0 under row 1 are all visible. Visible values do not change at higher levels. Row 1 moves 0. Nothing beyond PA + LT is used.

**§3.** The obstruction is valid as an argument. In each of the two rows A∗B = 10100 and A∗D = 01100 are forced. Left distributivity then equates the one product 10100∗01100 with A∗(B∗D), which is 00100 in the first row and 00110 in the second, for every allowed value of B∗D. The masks A, B, D of both rows are on the 26-mask board.

**§4.** The transfer principle holds: an arrow diagram with first moved position p is carried by u to its image with first moved position u(p), as long as the last image is visible. The three operations follow, and the counts 2M, M·2^M and 2^M are right. So is the distance bound c − a ≥ 2^M(b − a). I followed the four-pass example arrow by arrow. It gives 8 steps, hence e ≥ 256 and width at least 257. The same argument gives width 5 for three passes.

**§5.** This is the centre of the proof.

- *Statement of the estimate.* The input n, the line lengths, the number of nodes and the interval are all bounded by N. So the induction is an ordinary one on one integer, for all charts on one board. It works for nonstandard forests. No transfinite induction is hidden.
- *Zero.* Correct.
- *Successor.* The deleted action carries the input line to M witnesses based at c from x_(k−1) to x_k. A copying action fixes a and b and moves c, so each copy is a chart with the same a, b and a new third anchor. The new initial arrow comes from the old one by transfer. There are 2^M ≥ n + 1 charts, each on a strictly shorter interval. Each returned line has length at least max(2, value), which is exactly the input that the next chart needs. Unused charts are crossed with adjacent arrows, and the first of these in each chart comes from two self-transports, as stated.
- *Limit.* The deleted action carries the line to M witnesses based at p = x_(t−1). Here p lies above c, so a, b, c stay fixed. Pivots below p stay. Pivots from p on move with the copy, and p itself goes to the first point of the new copy. This gives the right parents, including children of node t. Keeping n + 1 copies gives α[n]. If nothing was discarded, the node count is at least k + 2, since 2^M ≥ 4. So the measure falls in both cases, and the length condition on the input line is unchanged.

**§6.** The tail shifts exist by induction on i, for i < L. The index construction is correct. The displacement needed after each point has been placed is nonnegative, no intermediate index exceeds L, and placed points stay fixed. For the node actions the displacements of the last two points are both iM + 1. The first displacement is the index of p_i, which is between 1 and iM + 1. So the map is allowed and its first moved position is 0. The last point has index L, which is visible. The initial arrow and the input line check. For k = n + 1 and n ≥ 2 the number of passes is n² + 2n + 2, as stated.

**§6, reflection.** Freund's Theorem 3.12 is proved in IΣ₁ with the quantifier over n inside the theory. That is what is needed here. His conventions, read off from his own computations, agree with the note: F_(β+1)(k) is the (k+1)-fold iterate at k, the sequence for ω is k ↦ k + 1, ω₀ = 1, and ω_(n+1) = ω^(ω_n). The note gives convergence for every index i and every input n, including n = 0 and 1, so the hypothesis "F at ω_i is total" is met for every i ≥ 2. A PA-proof uses finitely many induction instances, so it is a proof in some IΣ_i, by a primitive recursive translation. The base theory stays PA throughout. Reflection implies consistency, and the last remark is the second incompleteness theorem.

## Verified independently by a small script of my own

The script was written from the definitions and shares no code with the note's checker. It is not kept in the repository.

| Check | Outcome |
|---|---|
| Board grown from 01101 with the stated tie-break | 26 masks; the starter survives three passes |
| Board grown from 01011 | 8 masks; not a row record at level 5 |
| The table of §3, among all 32 masks and on the board alone | every entry agrees |
| Composites of board masks keep the rule | yes for the 26-mask board (it is already closed) |
| Valuation law for all r and x, equation (1), first moved positions, reduction between levels | levels 1 to 8 |
| Limit step of §5: double the block M times, read off the parents, keep n + 1 copies, compare with α[n] computed separately | 2996 cases, forests of 2 to 7 nodes, M = 2 and 3 |
| Node actions of §6 from tail shifts | 3234 cases, forests of up to 6 nodes, M = 2, 3 and 5 |

No board with a long orbit is small enough to test the whole chain of §§5 and 6 on an actual board. Those cases test the combinatorics of points and indices only.

## Not checked

- The proof of Freund's Theorem 3.12, and the sources it rests on.
- Sections 7 and 8, including the three-rank version and the upper bound through Hu's main theorem.
- Priority, and how close the argument is to Dougherty's and Qi's texts.
- A formal proof in PA. I checked that each induction is over a number and a statement that PA can express.

## Findings

No error and no gap. Four minor points, none of which changes the argument.

1. Place: §2, "Left distributivity and the valuation law give (1)".
   Grade: minor.
   Problem: the valuation law is the one fact about the tables that the proof cannot do without, and the text only names it. The cited page does contain it, with a proof, and says that the finite assertions are provable in PA.
   Repair: add the three-line proof given above. Then LT ⇒ DD no longer leans on a preprint.
2. Place: §6, the citation of Freund.
   Grade: minor.
   Problem: results of this kind depend on the chosen fundamental sequences and on the indexing of ω_i. The note does not say that its choices are Freund's. They are.
   Repair: one sentence that says so.
3. Place: §6, "On finite codes the tree evaluation satisfies the usual defining equations".
   Grade: minor.
   Problem: the step from "a finite computation tree exists" to "the standard formula for F converges" is asserted in one line.
   Repair: say that one runs the induction of §5 directly for the standard bounded-quantifier formula for F, whose recursion clauses are provable in IΣ₁. Nothing else in §5 changes.
4. Place: §4 and §6, wording.
   Grade: minor.
   Problem: §4 speaks of masks "on the board", but the transports also use composites (the square of the starter in the example, and powers of the tail shifts in §6). Only §6 recalls that composites are allowed by §2. In §6 the letter j is both the starter and an index, in "send u_j to u_(j+1)".
   Repair: say at the start of §4 that the board has been closed under composition, and rename the index.

## What the result depends on

- No other result in this repository.
- Basic facts on Laver tables (existence, reduction between levels, periods that stay or double), all provable in PA.
- Freund's Theorem 3.12, for DD ⇒ reflection only. The width bound N > 2^(F_α(n)) does not use it.

## Confidence

About 97% that both implications and the board claim are correct as stated, given Freund's theorem. Three things would change this: a mismatch between Freund's hierarchy and the one used here that I missed, since he takes his definitions from two papers that I did not open; a flaw in his internal quantification over n; or a configuration in the limit step of §5 in which a copied node gets the wrong parent. I looked for the last one by hand and by script and found none.
