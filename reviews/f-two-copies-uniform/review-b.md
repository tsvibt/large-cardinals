# Report: The two-copies lower bound for F as one proof in PA

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/f/full-domain-triples/two-copies-uniform-proof.md). The text read has SHA-256 beginning `339a4540dd94`. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate job that took no part in the work
other vendor: no; writer and reader are the same model and may share blind spots
claim: There is a primitive recursive g such that PA proves, as one sentence: for every code p of a ZF proof of a Σ⁰₁ sentence s and every w with Check_F(g(p),w), s is true, with a witness below the number of levels of w when s is in the form "there is y with θ(y)", θ bounded and relational. Here g(p) = H+1+(m+3)(2H+4), H = 2n+12, m = (n+4)(3n+7), and n is the size of the translated refutation.
verdict: holds with repairs named

I found no false step in the main theorem. Finding 1 is a mismatch of definitions with a repair of one line. It changes no cost and not the function g. The other findings are smaller. I did not open the other reader's report.

## Checked

I read the whole note and worked out each step of sections 1 to 11 again by hand. The points I tested hardest:

- **§1.** All four parts of 1.1, and 1.2. In 1.2 the chosen word for an action matters only for which action J▷K is, and nothing later compares two choices.
- **§2.** In 2.2, the level and the two images of R_i, the visibility of D_i through M_{i+1}, the strict step P_i(T_i) < T_{i+1}, the case H = 1, and the bound P(P(x)) < N_1 for x < b. The mark count 2H+4. In 2.3, all edges, the last transport by L that puts the cell above B_H, and the block count (ℓ+1)+1+1.
- **§3.** The witness from B to T need not be permitted, and the transported ones are, as the note says.
- **§§4 and 5.** Covariance, raising, passing. In 5.2, the step (x at T^{m+1}, then J) = (x, then JQ), which uses Fix(Q,T^0_0). It holds also for parameters derived from a retained source, because then Qλ = λ.
- **§6.** The recursion is well founded: each filter looks only at the candidate, lower cells at the same time, and later times. 6.1 uses (L2) for the label JX at the slots J▷L and id, and the time J(t) is visible.
- **§7.** The ranks, and the costs m+2 and m+3 for the two closures, including the case of two parts. 7.3 and 7.4 with costs g and 2g+2.
- **§8.** 8.1 to 8.6 line by line. The places I tried to break: the input range when p_c = a_c (8.2 uses J(L(p_c)) ≥ J(p_c), in the right direction); the action I in 8.3, which fixes everything below T_0 because a_c = A_0; the order of times T^0_0 < C_0 < W(T^0_0) in 8.5(a); the identity I(x at T_0) = QWx in 8.5(b); and the largest position used, b+1 = 2e+11 ≤ H. There is no circle between the bits of a record and its membership in Λ.
- **§9.** All rules, 9.2 to 9.6, and the sum in 9.7. In 9.4, the raised list (Z_0,…,Z_{r−1},Z_{r+1}) is exactly what makes J an allowed action for C. In 9.5, all levels used are at positions below r, and no visibility of Q(T_H) is needed.
- **§10.** Both directions of (10.1), well-founded labels, every axiom of Z, the relativization 10.2, collection 10.3, and Replacement for functional formulas. The constants 𝔠, 𝔡 do not occur in the formulas to which (A5) is applied.
- **Uniformity.** For one table w, "closes at cost m" is a statement about finitely many frames and values, so the induction over the refutation is an induction on one primitive recursive property with parameters. I saw no use of openness, of an infinite structure, or of a truth predicate beyond finite evaluation.

**Definitions.** The table, the order x ≤ y and the two rules agree with [the page of F](../../principles/f.md). Rule 2 is used once in 2.2, for the one action A, with the bound for all levels below c, as on that page. Number of marks: exactly k.

**Computations.**

- I read and reran the [check script](../../results/f/full-domain-triples/check-two-copies-uniform.py). It ends without a failure in under one second and prints what §13 reports: 29 tables with 2 to 4 elements, 7 tables from Laver tables, one edge check.
- I recomputed (9.8) separately for n from 1 to 4999. The largest leaf cost is 4g+10+2n. The total n(g+1)+4g+10+2n is m−2, so the slack is exactly 2. The formula (11.1) is (9.8) written out.
- With my own code I tested 1.1, 1.2 and 2.1 on classical Laver tables with 2^5, 2^7, 2^9 and 2^10 elements, with levels given by the power of 2. (The note's script reports that the order with exponent 3 is not total on the full tables with 2^5 and 2^6 elements. I therefore used the known levels and tested only the facts about actions in 1.1 and 1.2.) No failure in 20,000 random pairs of word actions for each table. At height 1 there were up to 14 edges and 130 transports by 2.1(a), all correct. No two edges could be composed, and no edge of height 2 exists there.
- I also looked in these tables for the rows needed by 2.2 with H = 1. There is no such configuration up to 2^10. So 2.1(b) and 2.2 rest on the hand check only.

**Citations.** I opened pages 10 to 26 of Boyang Hu, *Classical Laver tables and the Wholeness Axiom*, [preprint 2612.03816v1](https://hexagonmath.org/pdf/2612.03816v1), 2026. The numbers in the note's table of changed lemmas match its statements 5.2, 5.4, 6.1, 6.2, (6.5), 7.1 to 7.4 and 8.2. I compared headings and formulas, not Hu's proofs, which the note does not need.

## Not checked

- No computation reaches cells, labels, records or frames. For sections 4 to 9 there is only the reading by hand.
- The translation of ZF proofs in 10.4 is given by templates. I checked that each template is a uniform argument. I did not write it out as a program.
- §12. The claim for ZFC rests on a translation of proofs that is cited and not proved in the note. The claims for Mahlo cardinals and for subtle cardinals rest on drafts that I did not referee. The note says so.
- I did not compare the note with the Lean package.

## Findings

1. Place: §9, (A1), "x is a number" abbreviates "the cell of x is bottom"; used in (A4), in N_θ, and in 9.2, 9.3 and 9.4.
   Problem: written out, this is "there is a cell c with cell(x)=c and c is bottom". It has a quantifier over cells, so it is not in the class 𝔅, which allows only bounded quantifiers over numbers. Then 9.3 cannot say that the matrices of (A4) and of N_θ are in 𝔅, and "otherwise 9.2 closes" in 9.4 is not covered either.
   Repair: let "x is a number" abbreviate the atom x =_N x, and add to (A1) the axiom "if cell(x)=c, then x =_N x iff c is bottom". Its matrix is in 𝔅 and it is true. Another repair is one more clause in 9.2: the quantifier is witnessed by cell(x), which is fully qualified because E_{cell(x)} is part of G_x. The bounds 2|χ|+4 and (9.8) stay.

2. Place: §8, Remark 8.7, "Everything above holds with these changes", and the last sentence, "this game gives the main theorem for Z".
   Problem: a side remark, not used in the main theorem. In that game cells need p_d < a_d. But 9.3 proves (A2) with the cell p_d = T^1_0 = A^d_0, which is then not allowed.
   Repair: take p_d = T^0_0 and A^d_i = T^1_i. All coordinates of c and c' are below T^0_0, and eligibility does not mention p_d. The extra 1 in the constant K raises the cost of a comprehension leaf by 1. This still fits into (9.8), because the slack there is 2. One sentence should say this.

3. Place: §9, (A4), the recursion clauses, against 9.3, "the axioms are stated in that form".
   Problem: (A4) states them with an unbounded "there is w". The bounded form is meant.
   Repair: write the bounds in (A4): w <_N w' for Add, and w <_N w' or w =_N w' for Mul. Or say in 9.3 that 9.2 works for the unbounded form too, since a witness w ≤ w' is present exactly when one exists.

4. Place: §9, the table of rules, (∃−), "v a name in Γ, or 𝔠, 𝔡".
   Problem: if Γ has no name for a label, no label can be put in. The refutation has to bring in a new name by a cut first. This is possible, and the last two sentences of the proof of 9.1 cover it, so completeness is not lost. The text does not say it.
   Repair: allow any variable v in (∃−), with the value 0 or **0** when it does not occur in the conclusion, as the proof of 9.1 already does.

5. Place: §1, "Its classes are the levels", against 9.7, "the number s of levels of w", and 11.3.
   Problem: with the definition in §1 the class of e is a level too, so there are s+1 levels. In 9.7, s counts the levels below the top. The statements of the main theorem remain true with either count.
   Repair: write "the number s of levels of w below the top" in 9.7.

6. Place: the whole text, letters.
   Problem: O is the column of the two copies and also the start of a retained source; A is the audit, an action, the coordinates of a cell and an induction formula; F is the principle and a column in 8.5(a). In 8.5 and 9.5 a reader can take the wrong O. No step fails.
   Repair: use another letter for retained sources, as §5 does with O'.

## The five steps the writer asked to have read most carefully

(1) 8.5(a), the place of u at C_0: correct. (2) 8.3(b): correct; the stored pair stays below c because Q fixes everything below a_c. (3) 9.5: correct on prefixes; the needed bound is Q(T_{r−1}) ≤ T_r. (4) 5.2: correct, by 5.1. (5) 5.2 inside 8.6(a): correct; the source fixes λ only, and the pair enters as new names at the first column.

## What the result depends on

The main theorem uses only the definition of [F](../../principles/f.md). The statements in §12 depend on [the two-copies draft](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), [the audit](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md) and [the finite subtleties draft](../../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md), all with status draft. The note should stay a draft until finding 1 is repaired and looked at again.
