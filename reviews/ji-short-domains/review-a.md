# Report: Short domains in the infinite jump system JI (reader a)

Written by Anthropic Claude (claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [Jumps-short-domains.md](../../results/program/quantifier-tradeoffs/Jumps-short-domains.md). The note was not yet committed when it was read. The branch stood at commit d08aa46d5654, and the SHA-256 of the note began with 962d4035af15. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: (Theorem 1) Take an old system at or below a point M, closed under products and evaluation. Adjoin labels with old critical points and old domain ends whose every moved value is above M, and close. Then no new point at or below M appears, every label ending at or below M is old, and all label data are selected points. (Theorem 2) ZFC with one Vopěnka cardinal proves JI, assuming Theorem 8 of Hamkins.
verdict: holds as written

## What was read

The whole note and its script. Also Jumps.md, the JI page, the page on Vopěnka cardinals, all of upper.md on increasing lists, and pages 5 to 9 of Hamkins's paper.

## Checked

**The laws (section 1).** The three consequences follow from the first move law and strict increase. Consequence 3 gives every product that the distributive law mentions, including the outer product on the right side. The two counterexamples to the old sentence are right. I computed the products of (ii) by hand: f = (6,7,8,9,15) with f*g old, and f = (6,7,8,15,19) with f*g = (0,1,2,3,4,5,8,15).

**Lemmas 1 to 3.** In Lemma 1 the square law at i = x gives the value of the product at p_j(x), which is x. So the formula holds on the whole domain, and no value left open by the laws is used. In Lemma 3 the low fixation law is applied from the inside out. Each time the operand is the label f_0 itself, with B below the critical point of p_j. So the conclusion is equality of labels, as claimed.

**Lemma 4, the main step.** The induction is on the construction of the closure. Its hypothesis is only that f and g are each high or tame.

- Cases 1 to 3 cover everything. Case 1 uses only the first move law for h.
- Case 2 with g high needs h(c_h) > M. This is f(g(c_g)) ≥ g(c_g) > M.
- Step 3.1 uses Lemma 3 for g, which the induction hypothesis allows. Lemma 3 does not use Lemma 4, so there is no circle.
- Step 3.3: both hypotheses of distributivity hold, and p_j*g = g is an equality of labels. This is the place where a system without unique labels could have failed. It does not.
- Step 3.4: I looked for a failure with f_0(A_g) > A_{f_0}. The final bound A_h ≤ M forces each multiplier to fix A_e, one at a time from the inside. The order is right.

**Parts (a) to (c).** The step-by-step construction of S* works because no map lowers a point. Injectivity, finiteness and c_f < A_f are not used. The assumption that c_q and A_q are old is used only in (c).

**Lemma 5.** I redid the spine argument with its indices. The largest i with A_{x_i} ≥ t is the right choice: every later x_m then has domain below t, which is what fixes A_{y_m}. The term for y_s omits the term for x_i, so it is shorter. The second forest lies inside K and uses only the minimal choice of t. Well-ordering is used for that choice and for the absence of infinite branches.

**Section 5.** I opened the source: J. D. Hamkins, *The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme*, 2016, [arXiv:1606.03778](https://arxiv.org/pdf/1606.03778#page=7), Theorem 8, page 7. It is as the note reports. The clause on extendible cardinals indeed prints no bound θ < δ, so the note's paragraph on the bound is needed, and it is correct. The definition of a Vopěnka cardinal there agrees with the one in `definitions/`. In Lemma 6, tails, two sets, fewer than δ sets, clubs and inaccessibility all check. Tagging needs limit source heights, and the restriction remark supplies the other heights. Lemma 7 is right: Vopěnka-ness of δ is decided by V_{δ+1}, which the ultrapower by a normal measure contains. The recursion for P_β and E_β is not circular.

**Section 6.** The count of components, the source height M + ω·2, the comparison of T∩V_B with T|B, and the stationary set X are correct.

**Section 7.** The product, square, distributive, fixation and injectivity laws hold for actual embeddings. Each bounded statement about g is about an element of V_{A_f}, with A_f inaccessible. Respect for a predicate passes to products on the full domain, ends included. In the extension step, β < α gives β + 1 ≤ α, so each old a is extendible for P_β. The images b ↦ j(b) stay in E_0, so they are inaccessible. All hypotheses of Theorem 1 hold with S_0 = S and L_0 = L. Part (a) keeps the old points an initial segment, which is exactly what the tree needs. The rank count uses only countable α, and no infinite choice of embeddings is made. A branch satisfies every clause of JI.

**Base theory.** Theorem 1 is an induction on terms over a linear order. It uses no set theory beyond that. Theorem 2 is in ZFC. Choice is used for the sets A_i in Lemma 6, for the ultrapower, and for the repeated splitting in Lemma 7. The tree is countable, so the infinite branch needs no choice.

**Script.** I read it and ran a copy. It finished in 8.6 seconds with no failed assertion. It printed the numbers in section 4: 33,194 tables, 1,856 and 132, 27,208, 177,028 tests, 706 and 413. Its tests match the statements of Theorem 1(a), (b) and Lemma 4. The count 33,194 also stands in the earlier review b.

## Not checked

- The proof of Hamkins's Theorem 8. The paper says that it follows the proof of its Theorem 6. I read that proof but did not verify it, and I did not read its Lemma 1.
- The step from JI to finite UNF in Jumps.md. The note does not claim to have read it again, apart from the choice of a new mark.
- The increasing-list argument in upper.md as a whole. I read it only to check what section 6 says about it.

## Findings

No gap. Three remarks on wording. None affects a proof.

1. Place: section 5, "The published input" and "The bound θ < δ".
   Problem: the note says that it saw the theorem only through an automated reading.
   Repair: the statement is now confirmed from page 7 of the paper, including the missing bound. The writer can say so.
2. Place: section 6, "The set D_i of upper.md is used only at inaccessible points".
   Problem: D_i is also one of the tagged predicates for E_{i+1}, so its members at other limits enter there, as part of a fixed set.
   Repair: say "membership in D_i is used only at inaccessible points". The argument needs no more.
3. Place: section 2, "Which data the list argument uses", the phrase "inner multipliers".
   Problem: the maps that are the identity on the domain are the left multipliers p_j, which stand outside f_0.
   Repair: say "the multipliers p_j".

## What the result depends on

- Theorem 1 and Lemma 5: nothing outside the note.
- Theorem 2: Theorem 1, Lemma 5, and Hamkins's Theorem 8 in the direction from a Vopěnka cardinal to stationary sets. It also uses standard facts on elementary maps between ranks, normal ultrapowers and ranks of countable trees.
- [Jumps.md](../../results/program/quantifier-tradeoffs/Jumps.md) (draft) is the text being repaired. No step of Theorem 1 or Theorem 2 is taken from it unproved.

The status line of the note was not changed by this reader.
