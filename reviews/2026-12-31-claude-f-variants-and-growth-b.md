# Report: the order of the variants of F, the growth of their tables, and no way back to the Laver period statement

Written by Claude (claude-opus-5-6) on 2027-01-01 from [the variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md) and the section "LT comparison and limits" of [the upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md#lt-comparison-and-limits) at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), second of two readers of this claim, working without contact with the other
other vendor: yes
claim: For the statements that quantify over every number of marks, Q implies C, C implies F, F implies G and G implies P, and no primitive recursive function bounds the size of the tables for Q, C, F or G. Assuming Hu's Theorem A, the Laver period statement LT implies Q and F over PA, and under consistency assumptions neither gives LT back. A 28-element table satisfies F but not C on the same four marks.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 5.

## The claim as understood

A table of order r is a finite left-distributive table with identity e, where "the r-th power of row x sends y to e" is a total preorder. The classes are the levels. P, F, C and G use order 3, and Q uses order 4. Each asks for a table with k marked levels for every k.

- **P:** every three marks a < b < c are the levels of x, x∗x, x∗(x∗x) for some x.
- **F:** P, and for four marks a < b < c < d some such x sends every level below c to a level below d.
- **C:** P with one chosen x per triple. For every later mark d there is an endomorphism T with a → b → c → d such that T, cut at d by the third power of a row at level d, is exactly the row of x on every label.
- **G:** P, and for four marks some row starts at a, sends a to b, and sends c to at most d.
- **Q:** every four marks are the levels of x and its next three iterates.

The implications are between the statements for all k. They change the number of marks, and Q to C also changes the table. The growth claim is that the least size for k marks eventually exceeds every primitive recursive function of k.

"No way back" means: PA does not prove Q → LT or F → LT. For T_H (ZFC with one axiom "there is an n-huge cardinal" for each standard n ≥ 1) the assumption is Con(T_H). The second file weakens this to Con(ZFC + H(2)), where H(2) gives one 2-huge cardinal.

## Read and not read

- **Read line by line:** the variants note, §§1 to 5, and the last part of §6 ("What this would calibrate"). The section "LT comparison and limits" of the referee report.
- **Read for context:** the page on F, the finite statements and the "Optional check of U §4" in the referee report, and part of the earlier growth note. I did not need the growth note, the cut note or Dougherty's paper: the variants note gives enough to rebuild each step.
- **Looked up:** Hu's preprint, version 1, Theorem A and equation (2.2).

## Checked

1. **Basic facts (§3).** I rederived every identity from left distributivity and the total preorder. Endomorphisms that fix e are strictly increasing on levels until they reach the top. The r-th power of a row at level d fixes levels below d and sends the rest to the top. Only e is at the top level.

2. **Q implies C.**
   - For labels v, v′ at the same level d, the cuts of y by v and by v′ form a family of pairs closed under left and right multiplication. Each pair has equal levels. So each pair is identified in the quotient, and "the cut at d" is one map there.
   - The argument needs a cut label to send level d to the top. It does. Otherwise y would map the levels below d strictly into themselves, hence identically, although it moves its own level.
   - The labels with third iterate e form a subalgebra that meets every level. On it the third and fourth powers of each row are equal.
   - With x the cut of z at the next original mark d₀, and T the row of z followed, if d > d₀, by a row starting d₀ → d, the equation holds on every label. The same x serves all d. The two spare marks are enough, because d₀ and d are followed by enough original marks in each case.

3. **C implies F.** T(c) = d is ordinary, so T(i) < d for i < c. The cut at d fixes such levels, so x(i) = T(i) < d.

4. **F implies G.** With p and q the discarded marks between b, c and between c, d, the row u = t∗x satisfies u(a) = b and u(c) < u(q) = t(x(p)) < t(q) = d. The inequality u(c) < u(q) is legitimate because u(q) is ordinary. G implies P by definition.

5. **Growth (§5).**
   - In order 3, a crossing row u has u(b) > c, since u³(a) is the top. So each appended chain starts strictly beyond the old end. This is the step where G does its work, and it holds.
   - Each step at least doubles the distance from the base.
   - Both copying rules give exactly 2^l steps. The rows used for copying start at b in rule 1 and at c in rule 2, so they fix a, and they fix a and b, as needed. Every image stays below an ordinary bound, so nothing reaches the top.
   - In the nested induction I checked that all three hypotheses pass from index j to j − 1. The first two points of the copied list really are z_j and η₀, because copying only appends.
   - The final calculation gives 1 + 2^m levels. I get 5 for four marks and 257 for five.
   - The inequality D_j(2t) ≥ 2H_{j−1}(t) for t ≥ 4 follows by the stated induction. The descending calculation reaches any fixed j with input above 2k once k is large.
   - From k marks for Q one gets C and F for k − 2 marks in a table that is no larger, and then G for ⌊(k − 1)/2⌋ marks. So the bound carries over to Q, C and F.
   - A primitive recursive bound on a code of the table would bound its size. So PRA proves none of the four statements, by the witnessing theorem.

6. **LT implies Q and F over PA.** Theorem A says that PA proves LT equivalent to reflection for T_H. Equation (2.2) is one sentence, with internal quantifiers over formula codes, numerical inputs and proofs. The statement "there is a table for k" is Σ⁰₁. T_H has a fixed proof that it holds for all k, and PA can specialize that proof to each numeral. So (2.2) applies. The base theory stays PA throughout.

7. **No way back.** If PA proved F → LT, then S = ZFC + H(2) would prove LT, hence reflection for T_H, hence Con(T_H), hence Con(S). By Gödel's second theorem S would be inconsistent. The same argument works for Q, C and G, because S proves each of them. Con(T_H) implies Con(S), so the assumption in the first file also suffices.

8. **The 28-element table.** See the next section.

## Verified independently by computation

I wrote my own short script and did not run the project's checkers.

- The closure of 25, 2 and 0 in the Laver table on 0 to 31 has 28 elements. It omits exactly 1, 5, 9 and 17. All laws of an order-3 table hold.
- On marks 0, 1, 2, 4 the witnesses are 25, 13, 3 and 2, each unique. Row 25 passes the test of F.
- I listed all 32 endomorphisms that fix 0. Exactly four send levels 0, 1 to 1, 2, and they are the four in the note's table, with the same images and the same rows. Only (2, 12) sends level 2 to level 4, and its cut equals no row. So C fails. The values 18 and 26 are right.
- The 31-element and 45-element examples satisfy F and the C equation as stated. The 31-element one has no row for G. The 46-element table has row 15 for Q.
- The 1,090-element example has the stated size, comparison and witnesses. Row 13 sends levels 0, 1, 2 to 1, 4, 16. For this one I took distributivity from the big table.
- The cut lemma of step 2 above holds in the quotients of the 32-, 28- and 46-element tables.

## Not checked

- **Hu's Theorem A.** A preprint, taken on trust. I compared only its statement with the use made of it.
- **That ZFC + H(2) proves Q** (§6 of the note, and U1 to U4 of the referee report). I used this as an input. Two other readers checked it: [summary](2026-12-31-claude-f-tree-algebra-summary.md).
- The standard facts about the hierarchy H_i, and the PRA witnessing theorem, used from memory.
- The test of the two old five-mark tables with 2,226 and 6,859 labels. The claim does not use it.
- Priority and prior work (§7), and the remark that G is the "weakest target".

## Findings

All are minor. None affects the claim.

1. Place: variants note, §5, paragraph "Why this dominates every primitive recursive function", last sentence.
   Problem: only the thinning from F to G is described, while the conclusion is drawn for all four. Q also loses two marks on the way to C.
   Repair: say that Q with k marks gives G with ⌊(k − 1)/2⌋ marks in a table that is no larger. The majorant "through 2k + 2" in the text already covers this.

2. Place: variants note, §4 and the chain in §1.
   Problem: no base theory is named for the implications. The separation from LT needs none of them in PA, but "LT implies F over PA" by way of Q does.
   Repair: say that the steps are finite checks and inductions on finite lists, so PA proves them. The referee report says this for the direct route from Q to F.

3. Place: referee report, "LT comparison and limits".
   Problem: the section writes out only F, while the claim also names Q.
   Repair: one sentence. The argument uses only that S proves the statement and that it has the form "for every k there is a checked table". Both are true of Q.

4. Place: variants note, §5, the two copying rules.
   Problem: it is not said why the copied steps stay below the top level, which the transport rule needs.
   Repair: add that the image of the current end is at most the next bound, which is an ordinary level.

5. Place: [the page on F](../principles/f.md), section Variants, "No arrow is known to be strict except where P is concerned".
   Problem: the growth argument separates P from G over primitive recursive arithmetic, if that theory proves P. It does not show that PA fails to prove P → G. The provability of P in that theory is still a draft in [the source for P](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md).
   Repair: name the base theory in that sentence.

## What the result depends on

- ZFC + H(2) proves Q: checked by a second reader ([summary](2026-12-31-claude-f-tree-algebra-summary.md)). Needed for the two statements about LT only.
- Hu's Theorem A: an outside preprint, not verified here. Needed for the two statements about LT only.
- The implications, the growth bound and the 28-element table use no other result of this repository.

## Confidence

About 97% for the chain of implications, 96% for the growth bound, and over 99% for the 28-element table. About 96% for the two statements about LT, given Hu's Theorem A and the proof of Q from H(2). What would change this: a case of the nested induction in which a copied crossing loses its first two endpoints, a fault in Theorem A, or a fault in the proof of Q from H(2).
