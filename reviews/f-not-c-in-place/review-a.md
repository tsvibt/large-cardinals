# Report: Every witness of F can be changed into one where the continuation rule C fails on all its marks (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [F-without-C-in-place.md](../../results/f/full-domain-triples/F-without-C-in-place.md). The note was not yet committed when it was read. The branch stood at commit 0aad99505639, and the SHA-256 of the note began with a710bf0a2d73. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: (Main claim) Over PA, for every k ≥ 4, a finite witness of F(k) with n labels can be turned into a finite witness of F(k) with the same marks, in which C fails on every set of at least four marks for every choice of rows, labels v and endomorphisms T. The size is at most 1+(n−1)² in the first version and at most 1+(n−1)·binom(k,3) in the second. (Proposition 6) In the second version the test x∗x = L_v³(y) fails for every choice of rows on the first three marks and any later mark.
verdict: holds as written

## What was read

The whole note and the whole of `tagged-table-check.py`. Also the variants note `drafts/huge-P-variants.md`, §§1 to 4, for the definitions of F and C and for the 28-element table; the finite statement on the page `principles/f.md`; and §§1 and 2 of the compatible-rows note. No outside literature was used, and the note cites none.

## Checked

**Definitions.** F(k) agrees with the two rules on the page for F. The row may depend on the later mark d there and here. C agrees with the variants note: for each triple one row x, chosen before d, and then T and v that may depend on d. The negation proved is the strong one: for the first triple and its next mark, no x, T, v exist at all. So the order of the quantifiers over x and d cannot matter.

**Lemma 1.** I derived each identity again from distributivity.

- Reflexivity of ≤ gives L_y⁴ = L_y³, so U_y is idempotent. If p ≤ q then U_pU_q = U_p.
- In (2), w = U_q(p) is not e because q ≤ p fails. Totality gives w < q. Then U_w = U_wU_q = U_qU_p, which gives w ≤ p. The equation U_pU_q = U_p gives p ≤ w. No later part is used, so there is no circle.
- Strict increase until ∞ uses part 1 and (2) only. Extensivity follows by induction on a finite chain.
- Part 3 is right also for u = e, which moves nothing.

**Lemma 2.** The first factor u that moves a exists because D(a) ≠ a. The factors before it fix a, and they do not lower b or c. The factors after it do not lower anything. So u(a) ≤ b, u(b) ≤ c and u(c) ≤ d. Hence u³(a) ≤ d is ordinary, against Lemma 1(3). Factors that move b or c before a is moved are covered. This was the place I most expected to fail, and it does not.

**Lemma 3.** I checked every case with E among P, Q, R and the products. The comparison on a closed subset H is inherited because L_P³(Q) = E is an equation inside H.

**Lemma 4.** The factor Q in P = Q∗R may be E or may carry another tag. Neither matters. The word has its letters in H_G, which is what Lemma 2 for H_G needs.

**Theorem 5.** T fixes E and preserves products, so it preserves ≤ and acts on levels. The value x∗ĝ has the ordinary level b, so nothing on the way from T(ĝ) to L_v³(T(ĝ)) is E, and the tag is g. T and D agree on ĝ, hence on ĝ∗ĝ and ĝ∗(ĝ∗ĝ). These have levels a, b, c, so D shifts three levels. If d is not a level of H_G, then T(c) = d is impossible from the start, so the statement is still true. The level of v is not used.

**Main claim.** First version: every x ≠ e of A has the copy (x,x), so all levels, rows and bounds survive. Second version: each mark lies in some triple since k ≥ 4, so each mark is a level of H_G. The levels of H_G form a subset of those of A, so the condition "for every level i < c" only gets weaker. The bound for the next mark gives the bound for all later ones. Both size bounds are right. For a set of at least four marks, the first four members have a row g in G in both versions.

**Proposition 6.** In x∗x = L_v³(y) the left side has the tag of x and the right side the tag of y. In the second version every g in G runs through three marks. Extensivity and the minimality of a, then b, then c among the marks force g: a→b→c. The remark for a selected row x = ĝ and any four marks is also right.

**Base theory.** All objects are finite. The inductions are on the chain of levels, on the length of a word and on the stages of generation. The existence of a word in Lemma 4 is a statement with one unbounded existential number quantifier, so induction for such formulas is enough, and PA has it. The argument is uniform in k and n, nonstandard values included. Neither F(k) for any k nor any large cardinal is assumed.

**§§5 and 6.** In the first version, the quotient by "not told apart" gives back a reduced A: labels with one image in A are never told apart, and every parameter from A has a copy in H. The laws for the richer tags in question 2 follow from f_xf_y = f_{x∗y}f_x. The statement that the variants note begins its proof of Q ⇒ C with such a quotient is correct.

**Script.** I read it and ran it. It took 0.2 seconds and gave every number in the table of §7: 31 and 28 labels, 69 labels in both second versions, 335 and 243 in the first versions, the rows 25, 13, 3, 2, and no solutions after tagging.

**A separate program.** I wrote my own check, which computes levels from the comparison alone.

- I took 1,116 different subalgebras of the Laver tables with 8 to 64 labels, each with at most 40 labels and with the order-3 comparison. Lemmas 1 and 2 held in all of them. For Lemma 2 all words and all increasing triples of levels were searched.
- I tagged random sets of rows from those with enough levels. No solution of the equation in Theorem 5 appeared, with v allowed to be any label. Only 17 pairs (x,y) with the right levels occurred, so this part is a weak test.
- In the 28-element table I confirmed that 25 is the only row 0→1→2, 2 the only row 1→2→4 and 16 the only label of level 4. Also L₁₆³(2) = 18 and 25∗25 = 26. The labels 18 and 26 act alike on levels, and no single product tells them apart. The term (x∗13)∗2 does.
- In the 31-element table, multiplication by 1 has level values 0→1→2→4, preserves products and satisfies L₁₆³T = L₁₇. The script of the note checks only the last of these three facts.

## Not checked

- Whether the two questions in §6 are known or easy. I did not try to answer them.
- The proof in the compatible-rows note beyond what §5 of the note says about it.
- No example with five or more marks was computed, by the note or by me. For those the result rests on the proof.

## Findings

No gap in the proof. Three remarks on wording. None affects the claim or the verdict.

1. Place: §5, second item, "So no argument can show that C holds in the given table after discarding marks, however large k is."
   Problem: this needs witnesses of F(k) for the k in question. If F(k) had no witness for some k ≥ 4, the statement "every witness satisfies C" would hold there for the empty reason. The sentence before it has the condition, and the item on existence says that F(k) is not proved.
   Repair: begin with "So, if F(k) has a witness, no argument can show".
2. Place: §3, Lemma 3, "Its order, its levels and the action on levels are those of A".
   Problem: a closed subset H may have fewer levels than A. The second version in §4 says this correctly.
   Repair: "its levels are among those of A".
3. Place: §7, the row "C before tagging", and the script.
   Problem: the script asserts L₁₆³T = L₁₇ and closure, but not that T preserves products or that T moves levels 0, 1, 2 to 1, 2, 4. Both are true: the first is distributivity, and I checked the second.
   Repair: add two assertions to the script, or say that these two facts come from the variants note.

## What the result depends on

Nothing in the repository beyond the definitions. The comparison with the 28-element table in §5 uses §2 of the variants note, which is checked by a second reader for that claim. The statement that F and C are not separated by this result is correct and should stay beside the claim wherever it is repeated.
