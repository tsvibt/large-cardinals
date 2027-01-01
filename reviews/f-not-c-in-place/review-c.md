# Report: Every witness of F can be changed into one where the continuation rule C fails on all its marks (reader c, adversarial)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/f/full-domain-triples/F-without-C-in-place.md](../../results/f/full-domain-triples/F-without-C-in-place.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time: its aim was to break the claim.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), a separate run that took no part in the note
other vendor: no. Writer and all three readers are the same model, so they can share blind spots.
claim: (Main claim) Over PA, for every k ≥ 4, a finite witness of F(k) with n labels can be turned into a finite witness of F(k) with the same marks in which C fails on every set of at least four marks, for every choice of rows, labels v and endomorphisms T. It has at most 1+(n−1)² labels in the first version and at most 1+(n−1)·binom(k,3) in the second. (Proposition 6) In the second version the test x∗x = L_v³(y) fails on every set of marks that contains the first three and one more.
verdict: holds as written

The whole argument was read: Lemmas 1 to 4, Theorem 5, the main claim, Proposition 6, and also Corollary 7.

**I could not break it.** I tried the order of factors in Lemma 2, products that become E in the tagged table, levels lost in the second version, the order of quantifiers in C, nonstandard sizes, and small tables by program.

## Checked

**The definitions, against their sources.** F(k) agrees with the two rules on the [page for F](../../principles/f.md). There the second rule is stated for labels y with δ(y) < c, here for levels. That is the same, because rows act on levels. C agrees with §1 of the [variants note](../../results/f/full-domain-triples/drafts/huge-P-variants.md): one row x for each triple, then T and v for each later mark d. Theorem 5 excludes every x, T and v for a single d. So it refutes C whether x is chosen before or after d.

**Lemma 2, the step I thought weakest.** The danger is a word that moves b or c before it moves a. Let u be the first factor that moves a, and let b′ ≥ b and c′ ≥ c be the images just before u. Later factors never lower a level, so u(a) ≤ b, u(b′) ≤ c and u(c′) ≤ d. Then u(u(a)) ≤ u(b) ≤ u(b′) ≤ c, and u(u(u(a))) ≤ u(c) ≤ u(c′) ≤ d. This is below ∞, although u moves a, so Lemma 1(3) is contradicted. Early moves of b and c only help. The proof needs d to be ordinary, and it is.

**Lemma 1, which carries Lemma 2.** I derived each identity again.

- L_uU_y = U_{u∗y}L_u, hence U_uU_y = U_{U_u(y)}U_u and U_uL_y = L_{U_u(y)}U_u.
- Reflexivity gives L_y⁴ = L_y³, so U_y is idempotent.
- For δ(p) < δ(q) and w = U_q(p), the equations U_w = U_wU_q = U_qU_p and U_pU_q = U_p give w ≤ p and p ≤ w. They use the comparison of w with q only, so there is no circle.
- Strict increase up to ∞, and then u(i) ≥ i, need only a finite chain. The case u = e is harmless.
- Part 3 for δ(u) ≤ i is the definition of the comparison, and for i < δ(u) it is (2) with q = u.

**Lemmas 3 and 4.** I checked distributivity with each of P, Q, R, P∗Q, P∗R, Q∗R equal to E. Both sides have the same image in A, and a side that is not E has the tag of R. The comparison on a closed subset is the pulled-back preorder, so it is total. In Lemma 4 the left factor may be E or have another tag. Its letter still lies in H_G, as Lemma 2 for H_G requires.

**Theorem 5.** The level of x∗ĝ is x(a) = b, because ĝ itself has level a. So the product is not E, and its tag is g. An E at any earlier stage of L_v³(T(ĝ)) would stay E. So T(ĝ) has tag g, and it is D(ĝ) for a word D. T and D both preserve products. They therefore agree on ĝ, ĝ∗ĝ and ĝ∗(ĝ∗ĝ), whose levels are a, b, c. No agreement of T and D anywhere else is used. That T need not be a row, or a word, does no harm.

**Main claim.**

- First version: each x ≠ e has the copy (x,x), with the same action on all levels.
- Second version: for k ≥ 4 every mark lies in some triple, so every mark is a level of H_G. Unmarked levels may vanish, which only removes conditions from the second rule. The bound for the next mark gives the bound for all later ones. One generator for each triple is enough, and no second copy is needed for another d.
- Sets of marks: the first four members of any set with at least four give a failing triple. No induction on the set is needed.
- Sizes: the numbers of possible tags are n−1 and at most binom(k,3), which gives both bounds.

**Proposition 6.** The tag of x∗x is that of x, and the tag of L_v³(y) is that of y. So x and y come from one generator g: a₁→b₁→c₁. Words do not lower levels, and a, b, c are the first three marks. This forces a₁ = a, then b₁ = b, then c₁ = c. The note is right to stop there for higher triples.

**Corollary 7.** The proof is right. It uses that π(x) is itself a tag, which is true only in the first version. The note says so.

**Base theory.** The table, the marks and the tagged table are coded finite sets, also when k or n is nonstandard. The inductions are over the chain of levels, the length of a word, and the stages of generation. The word in Lemma 4 is one existential number quantifier, which PA handles. No reflection, soundness or consistency assumption enters, and no infinite or ill-founded model. The note does not claim that F(k) holds.

**Computation.** The script of the note ran in 0.2 seconds and gave the numbers of §7. I also wrote short separate programs that take levels only from the comparison.

- All 29 operations on 2, 3 or 4 labels with a fixed e, the three laws and a total preorder: Lemma 1 holds.
- 53 tables inside the Laver tables with 16 and 32 labels: no word of any length shifts three levels, which is Lemma 2. It also held in the tagged tables made from those with a suitable row.
- A search of all endomorphisms, before and after tagging, in 50 small cases. In the 31-label table, generated by 2 and 17, C holds for the levels 0, 1, 2, 4 before tagging. After tagging with these two generators (43 labels) no endomorphism satisfies (1). In the other cases there was no solution before or after.
- 541 tables inside the Laver tables with 32, 64 and 128 labels: for 38 rows g: a→b→c there was some row b→c→d, 76 pairs in all. None of those rows lies in the orbit of g under left multiplications. This is the core of Theorem 5.

I opened report a only after this, and it raised nothing that changes the verdict.

## Not checked

- Any computed example with five or more marks. For those the result rests on the proof.
- The open questions in §6, and the proof in the compatible-rows note.
- The proof of Q ⇒ C in the variants note, beyond its first step. The claim does not use it.
- Anything in Lean.

There is no step that I suspect and could not settle.

## Findings

No error and no gap in the argument. One optional remark on wording, outside the claim:

1. Place: "In short", the sentence "In the first version of the construction, C fails only because of labels that no level can tell apart".
   Problem: this is exact only if the given table is reduced and satisfies C. If C already fails in the given table, as in the 28-element table, it also fails for other reasons. §5 states both conditions correctly.
   Repair: add "if the given table is reduced and satisfies C".

## What the result depends on

Nothing in the repository beyond the definitions of F and C. The limit that the note states is right and should stay beside the claim: the result changes single tables and does not separate the unbounded F from the unbounded C.
