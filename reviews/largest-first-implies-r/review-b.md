# Report: Comparing words by their largest letter first: a finite reduction to Local Partial Swaps

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/supercompact/one-request-deletion/largest-first-implies-r.md) and [its script](../../results/supercompact/one-request-deletion/largest_first_implies_r_check.py), both not yet committed when read (on top of commit b7fa58444321; the note's SHA-256 begins `bf78137e0313`, the script's `48f26ac70146`). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b of two, working without sight of the other report
other vendor: no. A fresh job of the same vendor and model that took no part in the work, so this reading is not independent
claim: Theorem A: for n ≥ 3, d ≥ 2 and F, with h = max(10, |F|+4) and n' = h+n+3, there are d' and G, computed from d and F alone, such that every witness of P_1^max (all words, compared by largest letter first) for (n', d', G) contains a witness of R for (n, d, F), size bound included. The same holds for P_1 (all words, lexicographic order). Corollary, over ZFC and assuming published results: P_1^max, R and Con(T_rem) are equivalent, so ZFC, if consistent, does not prove P_1^max.
verdict: holds as written

The verdict covers Lemmas 1 to 4, Theorem A for both orders, and the corollary. The corollary assumes Theorem 4 of the note on R and Proposition 3 of the note on full words, and the published results behind them. I found no false step and no gap. The findings below are about wording, and none is needed for the proof.

## Checked

1. **The definitions.** I compared section 1 and the uses in sections 3 and 4 with the source texts: R in section 2 of the note on R, P_1 in section 1 and P_1^max in section 8 of the note on full words, and the general form in section 1 of virtual.md. The note uses the ranges as they stand there: 0 ≤ i < j < n−1, tested letters in X_(n−1), requests for j+1 ≤ l < n−1, and the greedy rule for l < n. The later word is written first, and "later" refers to the new order in P_1^max.
2. **The layout and the transitions.** The head has 3d+h+1 slots. There are (d−1) + r + 1 + (r+1) + 1 = d+2+2r transitions. Each equality atom joins a source slot to a target slot. Each transition changes the flag or the gate. The case F = ∅ works: there are four or more transitions, and the gate e then asks only about the gate m.
3. **Lemma 1.** I checked all ten demands of the two explicit suffixes, and the two choices for a D-atom. The letters used are tags, letters of target head slots and link letters. The tags are in the target because every true transition copies them. In the converse, five disjoint pairs are enough against four letters. No triple repeats a position, also when x or z is itself a tag slot, because each U contains a new suffix slot.
4. **Lemma 2 and Lemma 3.** The rejecting word lies over the same stage X'_l as x, and its flag keeps it in K' at every stage below n'. In the first case the letters of the target are among those of x, so its largest letter cannot be larger. In the second case y = (τ_1, …, τ_1) is needed, so that the head has no letter above M(w). The lemma is only used for such words.
5. **The two remarks on good words.** They hold for all tests C_i, and for any suffix of the target. The second one is used at stage l+1 in item 3 of Lemma 4, where l+1 ≤ n'−1. This is inside its range.
6. **Lemma 4, with the stages.** Item 1 needs l ≤ n'−1. Item 2 uses item 1 at the same stage. Item 3 uses Lemma 3 at l+1 ≤ n'−1. Item 4 uses items 2 and 3 at l+1 ≤ n'−2, and item 5 uses item 4 at l+1 ≤ n'−3. In item 3 I went through y < w, y = w and y > w. An equal first letter, and two first letters below τ_h, give the same largest letter, and then the lexicographic order decides correctly. In item 5 the limit M(w) on the free entries loses no local y < w. An entry y that is not local is discarded by item 4.
7. **The passage to R.** The greedy rule is used for h+l ≤ h+n−1 = n'−4, which is where n' = h+n+3 comes from. The word that tests the order of p and p' is over X'_(h+n), and its image is over X'_(h+n+1). Both lie at or below n'−1. The tags are below b_0 ≤ b_i, so a member q of the family fixes them. The equivalence "p' ≤ p iff s_q(p') ≤ s_q(p)" for all pairs gives a strictly increasing matching. Then s_q sends local words to local words, and the code of w to the code of s_q(w).
8. **Restriction.** The partner of each letter that is used lies one stage later: at j+2 ≤ n for the letters moved by a, and at l+2 ≤ n for the requests. So restriction loses no membership that the rules need. It can only shrink the other matchings, which makes the demands weaker.
9. **The size bound.** The count is |Y_l| + 1 + 2n + (1+n²)|Y_l|² + d|Y_l|^d, as in R, with |Y_0| = 1. The largest letter of Y_l is b_l. The partners named in item 8 are present again after thinning.
10. **Section 5, the lexicographic order.** With the weaker meaning of "good" every step of Lemmas 3 and 4 goes through. An entry y with letters above the first letter of w is now an earlier target in item 5, and item 4 discards it. Section 4 uses nothing else about the order.
11. **The corollary.** The chain P_1^max ⇒ R ⇒ Con(T_rem) ⇒ P_1^max uses Theorem A, Theorem 4 and Proposition 3 as they are stated there. Neither cited proof uses the present note, so there is no circle. The last sentence follows from Gödel's second theorem.
12. **Attempts to break it.** I tried a source whose flag is not a tag, an F with more than six triples (then h > 10), d = 2 with its single test slot, n = 3 (where no request is made), equal letters in w and y, and targets with a large suffix letter at each gate. None gives a counterexample.

**Computations.** I ran the script of the note. It printed the lines of section 7 (12.0 seconds here).

I also wrote a second program from the text of the note, without using the script's code. It is not kept in the repository.

* It gives the same word lengths and numbers of triples: (2277, 7501), (1703, 5601), (2879, 9503), (2955, 9752) and (2291, 7552) for (d, |F|) = (3,1), (2,1), (2,3), (3,2) and (2,2).
* For 560 pairs (source, target head) with d ≤ 3 and |F| ≤ 7 it decided exactly whether a suffix exists, once with all letters and once with the letters of the target head only. Both agreed with the transitions. There were 244 pairs without a true transition and 316 with one.
* It computed the coded bits for d = 2 with |F| ≤ 3 and |F| = 7, and for d = 3 with |F| = 1 and 2. It tested gate lo on good and on bad words, the gates m, e and α_k on good words, and gate end as a test of "is this word local". It used both orders. For d = 3 the gates lo, m, e and α_k were tested on 60 random local words per system. For d = 2 with |F| ≤ 3 it used three rules for which suffixes occur: only the smallest largest letter, a random selection, all. In the other cases it used the random selection. There was no failure.
* Leaving out the tests C_i, the split to m, or the split to the α_k gave failures in both orders. This confirms the last item of section 7, in which the note reports the same for its own script.

Like the script of the note, this program puts all letters in one stage. So the count of stages, the moves and the size bound were checked by hand only.

## Not checked

- The published results behind Theorem 4 of the note on R and Proposition 3 of the note on full words. I took them, and the proofs of these two statements, on trust. I read the statements and the short proofs that combine them.
- The expectation in section 8 that the proof works in elementary arithmetic. The note claims nothing there. I saw no step that needs more than bounded searches through finite sets.
- I did not search the literature.

## Findings

All four are remarks on wording. None affects a proof.

1. Place: proof of Lemma 4, item 4 ("The earlier targets over X'_(l+1) are the good words with …"), and the same phrase in item 5.
   Problem: only those good words are targets whose suffix satisfies G. The conclusion is right, since Lemma 1 gives at least one such suffix for each head, and by the second remark the bit does not depend on the suffix.
   Repair: say "good words with these heads and a suitable suffix; one exists by Lemma 1, and by the second remark the suffix does not matter".
2. Place: section 1, "Both principles ask for a finite chain".
   Problem: three principles are listed after it.
   Repair: "All three principles ask".
3. Place: section 7, part 2 of the script.
   Problem: it tests the coded bits for d = 2 and |F| ≤ 2 only, and only at the gates lo and end. The note says this about d and F, but not about the gates.
   Repair: add half a sentence. The second program above covers d = 3, |F| = 7 and the other gates on small cases.
4. Place: [One interval and full words](../../results/supercompact/one-request-deletion/one-interval-full-words.md), the status line, section 8 (the sketch) and the open question about "largest letter first".
   Problem: these passages call the implication from P_1^max to R open. They will be out of date when this note is merged.
   Repair: a dated pointer to this note, by the writer's side.

## What the result depends on

- Theorem A: no other result. It takes only definitions, the size count, and the device for disjunctions, which is proved again in the note.
- The corollary: [Theorem 4 of the note on R](../../results/supercompact/one-request-deletion/README.md) (checked by a second reader, assuming published results) and [Proposition 3 of the note on full words](../../results/supercompact/one-request-deletion/one-interval-full-words.md) (checked by a second reader, assuming published results). In both cases the readers are the same model as the writer.
