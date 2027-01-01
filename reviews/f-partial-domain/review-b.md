# Report: variants between Bare Triples P and F

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/f/partial-domain-variants/README.md) and its script, both not yet committed when read (working tree on top of commit 32234a0a8ff2; the note's SHA-256 begins `fe92b54a42ec`, the script's `0df0a4c47909`). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b of two, working without sight of the other report
other vendor: no. A fresh job of the same vendor and model that took no part in the work
claim: (1) Delaying d by h marks gives a statement equivalent to F. (2) Asking a row to stay alive on the first f(b) levels above b, or on the first f(N) levels for sublinear f, gives a statement equivalent to P over PA. (3) Asking it on a fixed fraction of the interval implies the marks-only test M, hence G, so there is no primitive recursive bound. (4) Exempting the last r levels below c (V_r) still implies S_mix for fixed r, and S₁ for r up to about 2^(K/2). (5) From a witness for F((r+1)k) one gets a table with V_r(k) in which no four levels pass the test of V_(r−1).
verdict: holds with repairs named

**No lemma and no proof of Theorems 1 to 6 failed.** The repairs concern sentences around the theorems. Two of them change what a reader would take away: finding 1 (a conclusion stated without its condition) and finding 2 (a false "every").

## Checked

I rebuilt each step from the definitions. The proofs below use only finite combinatorics, primitive recursion or a provably total recursion, and finite Ramsey for a fixed arity. All of this is available in PA. I found no circular step.

1. **Definitions.** Table, levels, rule 1 and rule 2 agree with the [page of F](../../principles/f.md) and the [page of P](../../principles/p.md). S₁ and S_mix agree with [two tests](../../results/f/two-tests/README.md) and [compatible rows, §1](../../results/f/compatible-rows/README.md). G agrees with [the variants note, §1](../../results/f/full-domain-triples/drafts/huge-P-variants.md). The table of readings in §2 is right. In particular i ≤ x(b − 1) is the same as x(x(i)) < d for all i < b, by monotonicity.
2. **Facts A1 to A4.** I rederived A1 from left distributivity and the total preorder. For A3, a root exists at each level, and the cut formula holds on inputs at or above j because the predecessor of j is already raised to j or higher. A4 is strict increase applied between a and b.
3. **Theorem 1.** Correct, for constant h and for a function h.
4. **Theorem 2, Step 1.** I went through the block construction in full: the product does not depend on the chosen representative on either side, left distributivity holds in each case (X∗Z = e; X∗Y = e with X a root; X∗Y = e with X not a root or Y a root; both products ordinary), and the order is comparison of starts. I agree with the writer that there is no gap.
5. **Theorem 2, Steps 2 and 3.** The set Λ is closed because lengths do not decrease and x(i) ≥ i. So the labels with cap in Λ are closed under the product. The level b_s is the s-th level after b₀ when s < M_b. In (a), M_b − 1 ≥ f(p_b), where p_b is the number of b₀ in the new table. In (b), N = nM is the number of ordinary levels of the new table, and M − 1 ≥ f(N). The recursion for M_i is fine in PA for provably total f.
6. **Theorem 3.** In (a), u = t∗x starts at a, sends a to b, and u(c) < u(q) = t(x(p)) < t(q) = d. In (b), m doublings along q₀ < … < q_m give c − b ≥ 2^m (t − b). Keeping every m-th of mk marks leaves k. I also reread the growth argument for G (§5 of the variants note): both copying rules, the nested induction with its three hypotheses, the descent from k marks, and the comparison with the functions H_i. It holds.
7. **Theorem 4.** (a) The gaps satisfy m_(j+1) − m_j ≥ 2^(j−1), so kept marks are at least r + 1 apart. Both tests follow. (b) All four cases hold. In the last case c itself is an allowed q because b < y(i) < c < f.
8. **Theorem 5.** There are exactly r old marks between kept neighbors and after the last one. So c − r > b, and the next old mark after c exists. The cut level v = x(c − r) lies strictly between c and d. The levels c − r, …, c − 1 are all in H, so they are the last r levels of H below c. In the main step, D maps levels of H to levels of H. The values D(c − r) < … < D(c) = γ are ordinary because γ is. So V kills r levels of H below γ. The argument does not use δ and does not need α, β, γ to be marks.
9. **Theorem 6.** Both replacements keep the order pattern and use a spare mark that is not among the named marks. The contradiction follows in each case.
10. **The script.** I read [check.py](../../results/f/partial-domain-variants/check.py) and ran it (Python 3, about one second). Its output agrees with §8 in every number.
11. **My own computations**, with separately written code (not kept):
    - The block table over the 31-element P table with lengths 2, 4, 8, 16, 32. These lengths come from the recursion in (a) for f(x) = x + 1. The row [x, ∞] works for each of the four triples. Closure and the order were tested on all pairs, distributivity on 300,000 random triples. Two smaller block tables with unequal lengths passed all instances. With decreasing lengths the set is not closed, as expected.
    - The mechanism of Theorem 5 on 269 random partial families in the classical tables of size 128 and 256, with r = 1, 2, 3. All 511 triple rows found kill the r-th level of the subalgebra below their endpoint. These families are not complete, so this tests the lemma and not the whole theorem.
    - The counts 60 and 15 for the open reading, and the values 4, 8, 11, ∞ of row 65551, came out the same.

## Not checked

- The construction of P, used only to make Theorem 2 unconditional. I relied on the [existing summary](../2026-12-31-claude-p-elementary-construction-summary.md).
- The walk criterion and the marks-only form, used in the text around Theorem 6. I read them and saw no problem, but this report is not a review of those notes.
- The witnessing theorem for primitive recursive arithmetic, a standard fact, taken on trust.
- The conditional lower bound for S that §6 mentions.
- I made no literature search. None was needed for the steps.

## Findings

1. Place: §1, third bullet ("No argument can succeed by thinning …"); §6, "Consequence" after Theorem 5; §7, row "all but the last r levels" ("No repair inside the table").
   Problem: a condition is missing. Theorem 5 starts from a witness for F((r + 1)k) with k ≥ 4. So the smallest case needs a witness for F(8). F is open here, and no such table is exhibited. Without one, Theorem 5 produces no table, and nothing is ruled out. The theorem itself states the condition. The three summaries drop it.
   Repair: add "provided F(2k) has a witness for some k ≥ 4, for example if F is true, which follows from a 2-huge cardinal". The barrier keeps its point, since V₁ ⇒ F is of interest mainly when such witnesses exist.

2. Place: §1, first bullet ("tables in which every witness stays alive on the first f(b) levels above b").
   Problem: false as worded. The table K of Theorem 2 also contains the label [x, c₁] whenever the block of c has at least two levels. It has the same trajectory a₀ → b₀ → c₀ and is already ∞ at b₁, the next level. In my computed example one such row occurs for each of the four triples. The theorem claims only one good row per triple, and that is what the definition of U_φ asks.
   Repair: "in which every marked triple has a witness that stays alive …".

3. Place: §6, "The step that breaks", the claim that the displayed pattern u < a < b < w is the smallest one not excluded for l = 2.
   Problem: a step is missing. Theorem 6 does not exclude the pattern with w = b, that is g: a → b → c and h: u → a → b, which needs only four marks. There p = a and c are both marks of the rows.
   Repair: one line. If w = b then (g∗h)(b) = g(b) = c. So by strict increase c − (g∗h)(a) ≥ b − a ≥ r + 1, and the reading is outside the last r levels. I went through all pairs of triples on at most four marks. With this line added, the only pattern left is the displayed one with w = c. So the claim is right. It would help to say that w = c is allowed, and that for general r the reading is c − j with 1 ≤ j ≤ r.

4. Place: §6, fourth repair ("they die at t").
   Problem: no reason or reference is given for the composed row. The row g: a → b → t dies at t. For the transferred row T∗g with T: t → c → s, the cited note only treats inputs below t. I know of no proof that T∗g is ∞ at t. In the classical tables of size 64, 128 and 256 it is, in all 728 cases.
   Repair: give a proof, or say "the rows g die at t, and nothing is known to control the composed row from t on". No theorem uses this sentence.

5. Place: §4, "Where the construction of P itself stops".
   Problem: the row 4 → 16 → 65536 ends at the last mark of the six-mark table. So no later mark d exists, and none of the tests applies to it there. "This row fails the test i ≤ x(b − 1)" has no instance in that table. The values given for the row are right (17 is killed, 15 goes to 51).
   Repair: "would fail for every possible later mark, since it is ∞ at 17 and at 51".

6. Place: Theorem 1, last sentence; Theorem 3(b), last sentence.
   Problem: small omissions about the base theory. For a function h, equivalence over PA needs h to be arithmetically defined and K/h(K) to be provably unbounded. For "primitive recursive arithmetic does not prove it", the statement U_φ must be expressible there, for example with ε rational and φ primitive recursive.
   Repair: add these words.

7. Place: Theorem 4(b), first lines.
   Problem: "next mark" is used for two lists. The rows x of (a) satisfy x(i) < c⁺ for i < c − r, where c⁺ is the mark after c in the list **before** the Ramsey thinning. The proof needs this, and it is what (a) gives.
   Repair: say once that c⁺ and f⁺ are taken in the list before thinning. They are then at most the next spare mark.

## What the result depends on

- [The block construction, §2](../../results/f/stretched-probes/README.md): draft. I read §2 in full and it holds. I did not review the rest of that note.
- [The variants note, §§3 and 5](../../results/f/full-domain-triples/drafts/huge-P-variants.md): the growth bound is checked by a second reader ([summary](../2026-12-31-claude-f-variants-and-growth-summary.md)).
- [Compatible rows](../../results/f/compatible-rows/README.md) and [strict overlap, §2](../../results/f/strict-overlap/README.md): drafts. Used in the text around Theorem 6 and in the remarks on W₁ and W₂, not in the proofs of Theorems 1 to 6.
- [The construction of P](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md): checked by a second reader with stated assumptions. Used only for the unconditional form of Theorem 2.

The implication V_r ⇒ F stays **open**, as the note says. So does the side on which i ≤ x(b − 1) lies. I found no argument for either.
