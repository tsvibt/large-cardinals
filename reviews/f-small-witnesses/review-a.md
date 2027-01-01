# Report: Small witnesses of F: 28 elements for four marks, at least 66 levels for five

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [results/f/small-witnesses/README.md](../../results/f/small-witnesses/README.md), not yet committed (working tree on top of commit 0aad99505639; SHA-1 of the note read: 58e349418a6d33fa63e81a2f03205a4eb736104b). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a, a fresh job that took no part in the note and has not seen the other reader's report
other vendor: no, both are Claude; no reader from the other vendor was available to this job
claim: (1) every finite table for P(4), so for F(4), has at least 28 elements with e counted, and 28 is attained; (2) the least size among subalgebras of A_3 to A_9 with F(4) is 28 in A_5 to A_9, with none in A_3 and A_4, and the 28-element ones have no proper image that keeps e alone; (3) every table for F(5) has at least 16(d-a)+2 >= 66 ordinary levels and at least 89 elements, with the stated equality case; (4) in a table for F(5) with fewer than 257 ordinary levels, every row D at level d with D(D(d)) ordinary has D(d) < X(c)
verdict: holds as written

## Checked

I read the whole note, the script and its output line by line. I rebuilt each argument by hand before accepting it.

**Definition.** The definition of F(k) in §1 agrees with the one in [principles/f.md](../../principles/f.md): the same laws, the third-power comparison, marks that are distinct levels below the top, and rule 2 read over all levels below c, marked or not.

**Base theory.** Every proof handles one finite table with finitely many choices. The clips need one chosen element per level. Induction is used only on numbers. Nothing infinite and no largeness assumption enters, so Peano arithmetic suffices. I found no circular step. Lemma 1 uses only the laws and totality of the preorder, and each later result uses only earlier ones.

**Lemma 1.** All identities were derived again: U_y L_y = U_y, U_y U_y = U_y, U_p U_q = U_p for p <= q, and the tie (1). Strict increase, x(i) >= i on a finite chain, and both parts of item 2 follow as stated.

**Lemma 2.** Both parts hold, also for v = ∞. The hypothesis x(v) = ∞ of part 2 is always met when δ(y) < v (finding 1).

**Lemma 3.** The values of z, f, g, h and h*x were recomputed by transport. The subalgebra inherits the comparison, and its levels are some of the old ones. So rule 2 passes down. The use in §4 needs the direction "a table for F(4) contains such a closure, which again satisfies F(4)". That is what the lemma gives.

**Lemma 4 and Theorem 1.** U_{s+} preserves products and e, so its range is a subalgebra. I recomputed the first moves and further values of all 28 elements and compared every two groups. The elements fall into classes by first move: three for p→q and for p→r plus one clip each, two for p→t, one for p→s, four for q→r, two for q→t, one for q→s, two for r→t, one each for r→s and t→s. That is 4+4+2+1+4+2+1+2+1+1 = 22, and with the six that have no first move it is 28. The separation by products is right: b_1*c, b_2*c and b_3*c send q to ∞, t and s, and y*(f*c) and U_s(y)*(f*c) send q to s and ∞. Levels between the five named ones cause no harm, because each clip uses the actual next level. The count N+23 in the original table is right: the 22 elements lie in A, and the N clips and e have square e.

**Theorem 2.** All values of B_1, B_2 and of the four rows at level a were recomputed. The condition X(i) < p is used for i = c and i = w = X_2(b), both below d. Rule 2 for the marks (a,b,d,p) gives exactly this. Each row that is used for doubling has an ordinary second value, as the doubling step needs. The chain b, c, d, B_1(c), v, B_2(c), u has six doublings. So u-a >= 16(d-a), p-a >= 16(d-a)+1, and there are at least 16(d-a)+2 levels. The corollary 66+23 = 89 is right, since an F(5) table contains the two rows of Theorem 1.

**Equality case.** With 66 levels every inequality is tight. This gives a = 0, b = 1, c = 2, d = 4, w = 3, v = 16, u = 64, p = 65 and X(i) = 4^i for i <= 3, for every choice of the rule 2 row X. The remark on at most 81 levels is right.

**Proposition 3.** The list argument holds. Replacing the last point x_l by y keeps the list increasing and weakens only the last step. All points of the list and all second values of its rows are at most y, so their images are ordinary. R fixes a, so the image rows start at a. D*B_1 sends b to D(d) and D(d) to D(v), and D(v) <= D(D(d)) is ordinary. The lengths are 1, 2, 4, 8, which gives distance 256 and 257 levels. I also tried to get length 8 without D by using B_2. This fails, as it must: the row B_2 sends v to X(X_2(c)) = X(d) = ∞. The four rows of level d in the last table were recomputed and are right. Each has an ordinary second value.

**Images in §4.** The argument that a congruence isolating e joins only elements of one level, and the converse, are right. The refinement in `coarsest` computes the largest congruence inside the partition into levels.

**Script.** I read `search.py` and ran it again (7 seconds). The output agrees with `search-output.txt` except for timings. The numbers in the note agree with the output.

**My own computations**, with separately written code except that the third item reuses table functions of `search.py`:

- Left distributivity of A_3 to A_9 holds on all triples. The search needs it, because Lemma 3 is applied inside A_n.
- All 4,852 subalgebras of A_5 that contain 0 were listed, without Lemma 3 and with the levels computed from the definition. Exactly five satisfy F(4), and the same number satisfy P(4). Their sizes are 28, 29, 29, 30 and 31, always on levels 0, 1, 2, 4. The same listing in A_3 and A_4 finds none.
- In A_5 to A_8 every generated table satisfies the bound N+23 and has at least 22 elements with y*y not e. The transport formulas of Theorem 2 and Proposition 3 hold in 496 instances, with the value ∞ allowed. These instances do not meet the hypothesis on X, so they test only the formulas.

## Not checked

- Uniqueness of the 28-element table among all tables. The note does not claim it.
- The sentence in §5 that a hand search found no better forced row. It is a report of a search and not a claim of proof.
- Whether the five actions in the last part of §5 extend to a table. The note leaves this open.
- The full listing of subalgebras was done only for A_3 to A_5. For A_6 to A_9 I rely on the note's argument, which I checked, and on the script.

## Findings

None of these is a gap. All are optional improvements of wording.

1. Place: §2, Lemma 2(2).
   Problem: the hypothesis x(v) = ∞ follows from δ(y) < v by the last sentence of part 1, applied to the level j just below v. A reader may think that it is a real restriction.
   Repair: say that it always holds, and drop it.
2. Place: §4, "Why the search is complete".
   Problem: applying Lemma 3 inside A_n uses left distributivity of A_n. The script does not test this for the whole of A_n, and the note gives no source.
   Repair: say that it is Laver's theorem and cite it, or mention the direct check for n <= 9 reported here.
3. Place: "In short", second point, "The bound used so far was 17".
   Problem: no source is given.
   Repair: link the [five-mark note](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-2/README.md), where 17 is the least number of ordinary levels for P with five marks.
4. Place: §5, "Why the argument stops at 66", "Doubling distances can therefore give nothing better from these five rows".
   Problem: the formulas i+1, i+2, 4i, 16i and 4^i hold only where the value is ordinary. For example X_1(2) = ∞, not 3, and B_1(16) = ∞, not 64. Also the sentence covers only the six steps listed in Theorem 2, not every product of the five rows.
   Repair: state the domains, and say "from these six steps".

## What the result depends on

Nothing else in this repository for the proofs. The theorem that 28 is attained rests on one explicit table. The script and my own code both check it from the definition.
