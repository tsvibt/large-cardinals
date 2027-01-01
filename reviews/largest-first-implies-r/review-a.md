# Report: Comparing words by their largest letter first: a finite reduction to Local Partial Swaps

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/supercompact/one-request-deletion/largest-first-implies-r.md) and [its script](../../results/supercompact/one-request-deletion/largest_first_implies_r_check.py), both not yet committed, in a working copy at commit b7fa58444321. Not peer reviewed.

SHA-256 of the note as read: bf78137e03137951688dc2876708c6ec0b1a01768fca42ff6642bb3160432d44. Of the script: 48f26ac7014684973efab4bb0475a31aed7edbe2275fc9d07f64887269d307c5.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader a, a separate job that took no part in writing the note and has not seen the other reader's report
other vendor: no. The writer and the reader are the same model, so they may share blind spots
claim: Theorem A (every witness of P_1^max for (n', d', G) contains a witness of R for (n, d, F), size bound included, and the same for P_1), and its corollary (over ZFC, P_1^max, R and Con(T_rem) are equivalent, assuming the published results cited in the two source notes)
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4, all of wording. The verdict covers Lemmas 1 to 4, Theorem A for both orders, and the corollary under the assumptions named below.

## Checked

**The definitions.** I compared the note with section 2 of the note on R and with sections 1 and 8 of the note on P_1. The differences are the four that the note must bridge: local words, the order, increasing matchings, the size bound. R asks only that X_0 is nonempty, and P_1 asks for min A in X_0, so nothing is lost there. The quantifiers are in the right order: n', d' and G depend on n, d and F only, and not on the witness.

**The coding (section 2).**

- *U.* If x, y, z are distinct, U would need y < x and x < y. So U says that two letters agree. This uses only that a letter moves earlier letters.
- *Transitions.* I went through each row of the table. Every equality atom does join a source slot to a target slot: written tags come from the tag slots of the source, and source controls are compared with the target's copies. There are (d-1) + r + 1 + (r+1) + 1 = d + 2 + 2r transitions. Each one changes the gate or the flag. This uses that the tags are distinct, which holds for the sources considered.
- *Distinct positions.* All three positions differ in each triple of G: in the links (e_{c-1} and e_c are different slots), in the gadget, and for a D-atom (the positions of T_k are distinct, and z' is new). The suffix of the source is never mentioned.
- *Lemma 1, part 1.* I checked all ten demands for the two choices of (b, t, u), and the two choices of z'. The assignment of the e_i breaks exactly the link of c, also for c = 1 and c = k_0. Every letter used is a tag or a letter of a target slot, so it occurs in the target head.
- *Lemma 1, part 2.* Four letters can spoil at most four of five disjoint pairs. The target head is arbitrary here, as it must be, since the greedy rule looks at all words.

**Reading the greedy set (section 3).**

- *Lemma 2.* No transition leaves flag τ_2, so there is no neighbor that is earlier. It holds for every l with h ≤ l < n'.
- *Lemma 3.* In the first case the letters of the target head occur in the head of x, so its largest letter is not larger. If it is equal, the first difference is at c_i, where w_1 < w_i. In the second case the target of C_2 has largest letter exactly M(w), and x has a larger one. The rejecting word is over the same stage as x, so only l < n' is needed. The hypothesis y = (τ_1, …, τ_1) holds at both places where the lemma is used: for targets of the call, and for the words with gate "end" in section 4.
- *Two remarks.* If a test target has largest letter M(w), the first difference from x is an increase, at c_i or at the flag. If its largest letter is above M(w), it is later. The second remark is an argument about one step and needs no induction along the chain.
- *Lemma 4, stages.* Item 1 uses only stage l. Item 2 uses item 1 at stage l. Item 3 uses Lemma 3 and the second remark at stage l+1 ≤ n'-1. Item 4 uses items 2 and 3 at stage l+1 ≤ n'-2. Item 5 uses item 4 at stage l+1 ≤ n'-3. So the bounds n'-1, n'-2, n'-2, n'-3, n'-4 suffice. The proof is not circular: item 3 mentions the bit of code(y) but does not evaluate it.
- *Lemma 4, item 3.* This is the step where the sketch in the earlier note failed. A target whose suffix has a letter between M(y) and M(w) is earlier than x, but Lemma 3 puts it outside K'. A target with y not local is outside K' too. For good targets I checked y < w, y = w and y > w, also when both first letters are below τ_h, where M(y) = M(w).
- *Lemma 4, item 4.* A word at gate e is kept exactly when all conditions hold together. It is a conjunction of D at all T_k with the condition of item 3. The pair is read with the later word w first.
- *Lemma 4, item 5.* The bound M(w) on the free entries excludes no local y < w, since all letters of such a y are at most w_1.

**Proof of Theorem A (section 4).**

- *Indices.* For l < n the stage h+l is at most n'-4, which is what item 5 needs. For i < j < n-1 the pair h+i < h+j is below n'-1. The tested stage X_{n-1} lies in X'_{n'-1}.
- *Restriction to A.* For a, x in X_l with l < n the partner lies in X_{l+1}. I checked that D_a stays nonempty (the partner is in X_{j+2}, and j+2 ≤ n), and that r' stays in D_a and x in D_{r'} (the partners are in X_{l+2}, and l+2 ≤ n).
- *Increasing pairs.* The word x is over X'_{h+n} and its image over X'_{h+n+1}, and h+n+1 = n'-2. Item 1 and Lemma 3 apply at both. The letters of x are tags, which are below b_i, and p, p', which are in B and moved by q. So rule 2 of P_1^max applies to x. Applied to all pairs p, p' this gives that s_q is increasing on B ∩ D_q. The argument does not use that the matchings are increasing, so it is not circular.
- *Preservation.* s_q(w) is local because of the last item, and then s_q(code(w)) = code(s_q(w)), slot by slot.
- *Size bound.* I recomputed the count: q_l for the old letters, q_l² for swaps, d·q_l^d for witnesses, at most 2n for family letters with one moved letter each, at most n²q_l² for requests, and 1 for the record. This is q_{l+1} with the n of R and not n'. The thinned stages keep the largest letters b_l. The partners needed after the restriction to Y_n are present one stage later, for the same reasons as above. The tags need not be kept, because K is read off before the thinning.

**P_1 (section 5).** I repeated Lemmas 3 and 4 with lexicographic comparison. The letters in the suffix and in y no longer matter, and the condition of item 4 discards entries y that are not local. Section 4 then applies without change.

**Base theory.** Theorem A handles a given finite witness, and all choices in it are from finite sets. There is no induction along the chain except the bounded construction of Y_0, …, Y_n. I see no step beyond elementary arithmetic. The note claims only that it expects this, which is right.

**The corollary.** P_1^max implies R by Theorem A. R implies Con(T_rem) by Theorem 4 of the note on R, and Con(T_rem) implies P_1^max by Proposition 3 of the note on P_1. The last step needs that a failure of P_1^max is provable in arithmetic. The thinning argument of virtual.md, section 2, gives this, since it nowhere uses which order the words have. The unprovability statement is the second incompleteness theorem.

**Runs.** I read the script and ran a copy. It printed the lines shown in section 7 of the note, apart from the time (12.6 seconds here). I also wrote a separate test from the tables of section 2, without using the author's code:

- the equality gadget, for all 82,944 quadruples on four random systems with 12 letters: no disagreement with "x = y or z = v";
- the bits of all codes, and the test "is w local?" at gate "end", for 14 random systems with d = 2 on 15 letters and 3 with d = 3 on 12 letters, in both orders. For d = 2 I let the suffix have either every possible largest letter or only the smallest one. For d = 3 I used the smallest and the largest. That is 62 runs with no wrong bit;
- words at gate "end" with a suffix letter that is too large: always rejected, as Lemma 3 says;
- without the tests C_i, or without the split to gate m, wrong bits appear in each of four systems.

This second program is not in the repository.

## Not checked

- The published results behind the corollary (on remarkable cardinals and absoluteness). I did not open them. They are taken on trust through the two source notes.
- The proofs of Theorem 4 and Proposition 3 in the source notes. I read their statements and the outline of the proofs, and did not referee them again.
- No witness of P_1^max is known explicitly for interesting parameters, so no run tests the count of stages, the moves or the size bound. Those parts were checked by hand only.
- The expectations in section 8 (many intervals, elementary arithmetic) are marked as unproved in the note. The verdict does not cover them.

## Findings

None of these affects a step.

1. Place: section 2.1, "Since x swaps only letters below x, D(x, y, z) does not change if y and z are exchanged".
   Problem: the reason given is not the reason. The symmetry holds because M_x is a matching, a set of unordered pairs. That x moves only earlier letters is used for the next sentence, about U.
   Repair: say "Since x names a matching".
2. Place: section 4, "Let x be the good or bad word with w = (p, p', …, p')".
   Problem: odd wording. The word is well formed, and whether it is good depends on p and p'.
   Repair: "Let x be the word with a well-formed head and w = …".
3. Place: section 3, Lemma 4, item 2.
   Problem: the bound l ≤ n'-2 is stricter than needed. The rejecting target is over X'_l, so l ≤ n'-1 is enough.
   Repair: none needed. The weaker statement is what item 4 uses.
4. Place: section 3, Lemma 4, items 3 and 4.
   Problem: items 3 and 4 pass from "some good target is in K'" to "every good target with this head is in K'". Item 3 names the second remark for this. Item 4 does not need it, because items 2 and 3 already hold for every good word, but a reader may look for it.
   Repair: one clause at item 4.

## What the result depends on

- Theorem A: no other result. It uses the definitions of R, P_1 and P_1^max, and the size count is repeated in full.
- The corollary: [the note on R](../../results/supercompact/one-request-deletion/README.md), Theorem 4 (checked by a second reader of the same model, assuming published results), and [the note on P_1](../../results/supercompact/one-request-deletion/one-interval-full-words.md), Proposition 3 (the same status), which uses the thinning argument of [virtual.md](../../results/woodin/partial-swaps/virtual.md), section 2.
