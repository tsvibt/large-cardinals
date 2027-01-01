# Report: One interval and full words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/supercompact/one-request-deletion/one-interval-full-words.md) and [its script](../../results/supercompact/one-request-deletion/full_words_check.py), both not yet committed, in a working copy at commit 194511b. Not peer reviewed.

SHA-256 of the note as read: 05ff8ee0c1ce2c70ef08b657183fc9a52ab4f027c54f4d6d6a87ccf5ac6e92a5. Of the script: 0aad0f66951ef81a6387f43ca791943d312b88a12eed90e2e59d860f25f87776.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader a, a separate job that took no part in writing the note and has not seen the other reader's report
other vendor: no. The writer and the reader are the same model, so they may share blind spots
claim: Theorem 1 (ZFC proves that P_1 holds if and only if W is consistent), Theorem 2 (T_1 proves Con(W), W proves Con(S), S proves Con(T_rem)), the corollary on P, P_2, P_1 and R, and Proposition 3 (all words, largest letter first, from n−2 remarkable cardinals)
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4, none of which affects a step. The verdict covers all four claims. Theorem 2, part 3, the corollary and Proposition 3 assume the results named under "What the result depends on". The sketch of a lower bound after Proposition 3 and the expectations in sections 9 and 10 are marked as unproved in the note, and the verdict does not cover them.

GK is [greedy kernels on a countable order](../../results/vopenka/greedy-kernels/README.md). "The source" is [One request at a time](../../results/supercompact/one-request-deletion/README.md).

## Checked

**The principle (section 1).** I compared it with virtual.md, section 1, at m = 1. The letters of X_{i−1} are at most b_{i−1}, which is below b_i, so leaving them out changes nothing. X_{−1} is empty.

**The theory W (section 2).**

- *Lemma 1.* κ is fixed before β, and the larger β′ is chosen after β, so the order of quantifiers in VJ is respected. Every s that codes a sequence from β+1 is at most β′, so the request for s is allowed. Tags, lengths and places are below ω, so below κ. This also works when ω of the model is nonstandard.
- *Lemma 2.* In (1⇒2) the density of the members defined at ξ is exactly the one-request rule. In (2⇒1) the facts about R and about the order are statements about the ground universe once f is decided, so they hold there. The identity on κ is a member, so the set is not empty.
- *Lemma 3.* Both directions. Formula numbers, places and lengths are fixed. The index bound β exists by Replacement. The argument that κ is a cardinal uses the same κ for a large λ, which the statement allows.

**The limit order (4.1).** The greedy equation holds in both directions on all of L^d, ill-formed words included, because the stages of standard index are closed one step later. The condition j+1 ≤ l < n−1 is met for every standard l ≥ j+1, since n is nonstandard.

**The Coding Lemma (4.2).** This is the step with the greatest risk, and I spent the most time here.

- *Gadget.* If both equalities fail, four letters can spoil at most four of five disjoint tag pairs. The two choices of auxiliary letters in the other direction satisfy all five demands. I checked all ten by hand.
- *Links.* Right, also for one transition only. All positions within a triple are distinct.
- *Equation (1).* The bit of w depends on its head only: a transition reads the head of w, and by (T2) the target head differs, so the suffix of w cannot decide which word is earlier. This is an argument about one step. It needs no induction along L, and so no well-foundedness.
- *Order of slots.* Phase, then stage, then gate. A lower phase is earlier at any stage. A recursive call goes to a strictly higher gate, so at an equal stage it is later and absent. Hence it is present exactly when i′ < i in the lexicographic order on L^k. Padding of short stages by τ_1 respects this order.
- *Test x < y.* At x = y the higher flag makes the target later, so the test is false, as it should be.
- *Signs.* Each of the six kinds of formula gets the right sign, and they suffice for first-order logic.
- *A test of my own.* See below.

**One order (4.3) and facts 1 to 6 (section 5).**

- *Lemma 4.* The tags lie below c, so each map carries the word for R(x) to the word for R(f(x)). Monotonicity of the maps is not assumed in rule 2. It comes from listing the order in the system, and the note says so.
- *One member against one total map.* I went through every use of a jump in GK, sections 4 and 5: closure points, "every point is occupied", Power Set, and J(Ord). Each uses finitely many inputs at or above c, together with all inputs below c. Observation (★) supplies both. Power Set is the only place where all the fixed letters are needed in one and the same map, and they are in the domain of every member.
- *Lemma 5.* I read the proof of GK, Lemma 4, line by line for this question. Jumps enter it only through closure points and pairing. The claim of the note is right. Clause (d) then follows from goodness of the old order, because A, E and all kernels are definable there.

**The model (section 5).** The family is a set of M: its names are bounded by a, and the map from names to members has a definable graph, so Replacement applies. I checked that the class R is chosen before c, and c before t, as VJ requires. All schemes hold in one model, so ZFC gets Con(W) for the full list of Rec_d, with d ranging over the natural numbers of the universe.

**From a model of W to P_1 (section 6).**

- *Names.* γ is chosen first and γ′ after it. The letter for (𝒞, γ, γ′) moves exactly two letters for each member of 𝒞, and each of them does carry its matching, since its index is above all letters of the matching.
- *No circle.* The labels do not mention K. The matchings are a class defined from e, then K comes from Rec_d, then κ from VJ for K, then the names of the families. So K is not used before it is defined.
- *Stages.* d and n are standard, so the construction takes finitely many steps and needs Rec_d for a standard d only. I followed the indices through the restriction to A. Every partner that rule 2 mentions for letters of X_{n−1} is in X_n. A family letter a_{ij} first appears in X_{j+1}, as demanded. Requests stop at l = n−2, so their partners are in X_n.

**Theorem 2.** Part 1: the three tags do what is claimed. The members of the family are bounded in δ, so the family is an element of V_δ even if the forcing is not. Part 2: truth of an axiom of nonstandard length reduces to the axiom of W for the class that Sat defines. Part 3: only finitely many definable relations are used, so one instance of the scheme S suffices. The index bound is λ itself, because L_λ contains its finite sequences. Remark (i) of the source applies, because the new map goes from L_λ to some L_θ.

**Corollary.** Each of the four uses of the second incompleteness theorem has the right theory on both sides. P_2 ⇒ P_1 goes through consistency and is not claimed as a finite reduction.

**Proposition 3.** I read the proof of Theorem 2 of the source with the new order. The three properties listed in the note are the only ones about the order of words that it uses. An increasing map respects "largest letter first". The count n−2 is right. The thinning argument of virtual.md, section 2, does not look at the order of words.

**Programs.** The author's script printed what the note says, in 2.3 seconds.

I also wrote a separate program, which is not in this repository. For three systems of two definitions it builds all demands of section 4.2 from a list of transitions: one recursion along letters, and one along pairs of letters that calls the first. It has 17, 20 and 21 transitions. The letters are 14, with 11 tags, and for each system I took 5 random families of matchings.

- For 4000 pairs of heads per family, suitable auxiliary letters exist exactly when a transition has all its atoms true. About 1100 of the 4000 pairs were adjacent. The pairs include targets with one wrong slot and ill-formed targets.
- The bits at the top gates agree with both relations, computed directly, at all arguments.

So the two halves that the author's script tests apart were tested here on the same list of transitions. These are well-ordered finite examples. They do not test P_1.

## Not checked

- The implication from P_2 to Con(T_1) (virtual.md, sections 4 to 6) and Theorem 3 of the source were not read again step by step. I took their status as given.
- I opened the web versions of the two published papers, through automated extracts, and compared the statements used: Dimopoulos, Gitman and Nielsen, Proposition 4.4 and Theorem 4.5, and Gitman and Hamkins, Definition 6 and Theorems 7 and 8. They say what the note needs. I did not read their proofs.
- The absoluteness lemma and the facts on remarkable cardinals that the source cites were taken on trust.

## Findings

All four are remarks. None is needed for the verdict.

1. Place: section 7, part 3, the sentences that apply Lemma 2 of the source.
   Problem: a remarkable cardinal is by definition a cardinal. The note does not say that κ* and the κ_i are cardinals of L.
   Repair: one sentence. If q in L maps some μ < κ onto κ, then q is in L_λ for a large L-cardinal λ, and the embedding sends q to a map with the same values that should be onto a larger ordinal.
2. Place: section 7, part 1, "It is inaccessible".
   Problem: no source is given at this place. Proposition 4.4 of the cited paper is listed only at the top.
   Repair: name it here. It gives more, namely that virtually Woodin cardinals are Mahlo.
3. Place: section 2, after Lemma 3, the comparison with Theorem 4.5(iii).
   Problem: the published statement differs in one more way. It asks for one κ for each A, and Lemma 3 asks for arbitrarily large ones.
   Repair: say that a bound can be coded into A, as part 1 of Theorem 2 does. Nothing depends on this.
4. Place: section 7, part 1, the target H_μ.
   Problem: in the extract I read, the published definition does not say what μ is.
   Repair: none needed. The third tag keeps all values below δ whatever μ is, and the tagged tuples carry R.

## What the result depends on

- GK, sections 4, 5 and 7: checked by a second reader, of the same model. Used in Theorem 1 and Theorem 2, part 2.
- The source, Lemma 2, remarks (i) and (ii), Theorems 2 and 4: checked by a second reader, assuming published results. Used in Theorem 2, part 3, the corollary and Proposition 3.
- virtual.md: P_2 implies Con(T_1), checked by a second reader, assuming published results. Used in the corollary only.
- Published: Theorem 4.5(iii) of Dimopoulos, Gitman and Nielsen, in Theorem 2, part 1.

Theorem 1 uses no published theorem on large cardinals. The `Status:` line of the note was not changed by this reader.
