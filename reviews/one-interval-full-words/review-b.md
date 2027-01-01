# Report: One interval and full words: the strength is that of "Ord is virtually Woodin" with long recursions

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/supercompact/one-request-deletion/one-interval-full-words.md) and [its script](../../results/supercompact/one-request-deletion/full_words_check.py), both not yet committed when read (working tree on top of commit 194511bebf6a; the note's SHA-256 begins `05ff8ee0c1ce`, the script's `0aad0f66951e`). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b of two, working without sight of the other report
other vendor: no. A fresh job of the same vendor and model that took no part in the work, so this reading is not independent
claim: Theorem 1: over ZFC, P_1 (Partial Swaps with one interval and all words, in lexicographic order) holds if and only if W is consistent, where W is GBC with the kernels Rec_d for each standard d and VJ. Theorem 2: ZFC with one virtually Woodin cardinal proves Con(W), W proves Con(S), and S proves Con(T_rem). The corollary: P ⇒ P_2 ⇒ P_1 ⇒ R over ZFC, with the two non-implications under the stated consistency assumptions, and Con(S) does not give P_1 if W is consistent. Proposition 3: with words compared by largest letter first, ZFC with n−2 remarkable cardinals proves instance n, so R implies that form over ZFC.
verdict: holds as written

The verdict covers Lemmas 1 to 5, the Coding Lemma, Theorems 1 and 2, the corollary and Proposition 3. It assumes the published results that the note names or takes from its source note, and the results of this repository listed at the end. It does not cover the lower bound sketched after Proposition 3, or the expectations in sections 9 and 10 of the note. I found no false step and no gap. The three findings are about wording and pointers.

## Checked

1. **The definition of P_1.** I compared section 1 with virtual.md, section 1, for one interval. The stages, the records, the range 0 ≤ i < j < n−1, the tested words and the requests agree. The extra set X_(i−1) is superfluous here, as the note says, since its letters are below b_i.
2. **Lemma 1.** The order of choice is right: κ for the one coded class, then β, then β′ above all codes, then the family, which is cut back to β+1. The code s is requested after the map f is given. Length and places are natural numbers below κ, so they are fixed, nonstandard ones included.
3. **Lemma 2.** In the step from a forcing to a family, two members may come from incompatible conditions. This does no harm, since each member is forced by one condition. Members send inputs from κ on above β because the generic map is increasing.
4. **Lemma 3.** Both directions, with λ a successor as well. Codes of sequences are bounded by β although the sequences need not lie in V_λ. The argument that κ is a cardinal is right.
5. **The limit order (4.1).** The index n is nonstandard, so each condition at standard i < j is available, and a letter of L that is moved by a has its partner in L. The full greedy equation follows from rule 1 at all later standard stages.
6. **The Coding Lemma (4.2).**
   - The gadget for "x=y or z=w": both choices of witnesses, and the forced contradiction, by hand. Five pairs suffice against four letters. Every triple used has three different positions.
   - The chain of links. If transition c succeeds, all other links hold, so false atoms of other transitions do no harm.
   - (T1) and (T2) give (1) without any induction along L. The set of earlier neighbors of w is described by the head of w alone.
   - The recursive call. At an equal stage the target has the higher gate, so it is later and not seen. This is the place where the order "phase, stage, gate" and the rule that the top formula is no negated atom are needed. Stages of different lengths, filled up with the least tag, keep the right order.
   - The test x<y. For x=y the flag makes the target later.
   - The claim is an induction on a finite number of subformulas, for all data, also data that no evaluation reaches. S is defined from K first, and its equation is derived afterwards. There is no circular step.
7. **Lemma 4.** The choices come in the right order: finite part, system, d and F, limit order, tags, then the record c above the tags. So one c serves for every t. The maps are cut at t ≤ b_j, which keeps all properties.
8. **Section 5.** Facts 1 to 6 by hand, with partial maps in place of total ones. In each use at most one letter at or above c is requested, and all letters below c are present in the same map. This matters most in Power Set, where all u < x must be fixed by the map that moves y. I read the proof of Lemma 4 of GK with the note's question. It uses definability, recursion, least elements with uniqueness, closure points and the pairing p, and no jump elsewhere. Clause (d) for formulas with the new symbols follows from fact 3, as said.
9. **The family is a set of M.** The labels q lie below the one letter a, by the axiom on Sw, which is in the better order too. The function from o(q) to the code of g_q is definable from relations in the class of definable relations. So Replacement applies.
10. **Section 6.** The name of a set of matchings exists: γ is chosen first, so that both labels of every member carry it, then γ′ above all labels. Then the letter a moves exactly these labels. The stages use finitely many choices outside M, with n standard. I checked each index in the last part: a moved label in X_(j+1) keeps its partner in X_(j+2), and l+2 ≤ n where requests are answered. Restriction to A changes no neighbor relation.
11. **Theorem 2.** Part 1: the tag for b gives κ > b, and the tag for the ordinals below δ keeps the values below δ even if the target height is above δ. Part 2: one recursion along Ord gives the truth class, also for formulas of nonstandard length, and VJ for a definable class is an instance of VJ in W. Part 3: the relations are defined for every ordinal in the place of λ, so it does no harm that g(λ) is arbitrary at first. The two uses of Lemma 2 of the source note are in L and in L_κ* and meet its hypotheses.
12. **The corollary.** Each of the three non-implications is an instance of the second incompleteness theorem with the right theory: ZFC + R, ZFC + P_1, and W.
13. **Proposition 3.** I read the proof of Theorem 2 of the source note again with the other order. Of the order it uses only that each word has a set of predecessors, that these have no larger letters, and that the greedy set is computed by a recursion on sets. All three hold. Indices i ≤ n−3 need n−2 cardinals. The added letter 0 in X_0 is below every critical point.
14. **The published statements.** I looked up two, through automated extracts of the web versions, without their proofs. Dimopoulos, Gitman and Nielsen, Definition 4.3, Proposition 4.4 and Theorem 4.5(iii), say what part 1 uses: for each A one κ < δ that works for all regular uncountable θ between κ and δ, with target (H_μ, ∈, A ∩ H_μ). Gitman and Hamkins, Definition 6 and Theorem 7, say what the note reports about weakly and strongly virtually A-extendible cardinals and the generic Vopěnka principle. The report on proper classes of virtually C^(n)-extendible cardinals is also there.
15. **The script.** I read it and ran it. It printed the three lines given in section 10 of the note, with 1500, 1176 and 169, in 2.3 seconds. It tests what the note says it tests.

**My own computations**, with separately written code (not kept). They cover what the script leaves out.

- *A complete list F.* I compiled a system of two definitions into an actual list of demands: one relation R without recursion, and one recursion along pairs of letters with a parameter, two unbounded quantifiers, a recursive call and a call to R. It has 13 and 18 gates, 19 tags, 50 transitions and heads of length 28. I decided exactly, for pairs of heads, whether some suffix satisfies all triples. This was done on 4 random systems of matchings with 22 letters, for 800 pairs of heads, many of them illegal or changed in one or two slots. In 126 cases a suffix exists. In all 800 the answer agreed with "some transition has all its atoms true", and then the target was one of the intended heads. So (T1) and (T2) stood the test against targets that nobody intended.
- *The equations.* On the same systems I compared the relations read off from the kept heads with the right-hand sides of their own equations: all values of R (285 true), and 1000 sampled equations of the recursion (342 true). No wrong bit.
- *The stages of section 6.* I ran the construction on the natural numbers with the labels of the note, small families closed under requests with two incompatible total maps, d=2 and F empty, for n = 3, 4, 5, with 20 runs each. An independent checker tested every rule of P_1, requests included (608 for n=5). All 60 witnesses passed. For F empty only the word (0,0) is kept, so preservation is trivial. This tests the counting of stages and the restriction, and not the use of VJ. I also damaged the n=5 witnesses by emptying the members that are added at the last tested stage. The checker rejected 19 of 20. In the one it accepted, all requests were already answered by older members, so the damage was harmless.

## Not checked

- The proofs of the published theorems. They were taken on trust.
- The lower bound for the form with largest letter first. It is a sketch, and the note says so.
- The expectations in sections 9 and 10, for example that S has the strength of the generic Vopěnka scheme, and the value for P_m.
- The coding on an ill-founded order by computation. All tests are on finite orders. For ill-founded orders the evidence is the proof.
- The results of virtual.md beyond the definition and the statement that P_2 gives the consistency of one virtually Woodin cardinal. I read its sections 4 and 5 but did not review them again.
- I made no search of the literature for the theory W.

## Findings

None of these touches a proof.

1. Place: "Depends on", third item.
   Problem: for "two intervals give the consistency of one virtually Woodin cardinal" it names section 6 of virtual.md. The argument for a fixed number of intervals is in sections 4 and 5 there. Section 6 only repeats it for all numbers at once.
   Repair: write "sections 4 to 6".
2. Place: section 3, the sentence "Part 3, the corollary and the table of the summary assume the published results that the source note cites".
   Problem: part 1 of Theorem 2 also assumes published results, Theorem 4.5 and Proposition 4.4 of Dimopoulos, Gitman and Nielsen. So does Proposition 3, through the source note. The header names the first of these, but this sentence reads as a complete list.
   Repair: add part 1 and Proposition 3 to the sentence.
3. Place: section 2, before Lemma 1, and section 7, part 2.
   Problem: VJ speaks of a class of 4-tuples, and the recursion in part 2 speaks of classes of assignments. That recursion along Ord follows from the kernels only as a scheme, and sets must be coded by ordinals. GK says this in its section 3.
   Repair: a pointer to GK, section 3, beside the one to section 7.

## What the result depends on

- [Greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md), sections 4, 5 and 7: checked by a second reader of the same model. I read these sections as far as the note uses them.
- [One request at a time](../../results/supercompact/one-request-deletion/README.md), section 4, Theorem 2 and Theorem 4: checked by a second reader of the same model, assuming published results.
- [Partial swaps and virtually Woodin cardinals](../../results/woodin/partial-swaps/virtual.md), for P_2 in the corollary and for the table: checked by a second reader for the claims used, assuming published results.
- Dimopoulos, Gitman and Nielsen, [The virtual large cardinal hierarchy](https://ar5iv.labs.arxiv.org/html/2109.06079), Theorem 4.5 and Proposition 4.4. Gitman and Hamkins, [the generic Vopěnka principle](https://ar5iv.labs.arxiv.org/html/1706.00843), for a remark only.
