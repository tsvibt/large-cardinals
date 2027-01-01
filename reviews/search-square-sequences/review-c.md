# Report: A search from subcompact cardinals: finite threads for square-like colourings (reader c, on the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/supercompact/subcompact-search/README.md) at commit 12c7dd6a9ba7. The SHA-256 of the file read begins with 0202de29a9da. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6). The repairs are by another instance of the same model
reader: Anthropic Claude (claude-opus-5-6), a fresh instance that wrote neither the note nor the repairs, and opened reports a and b only after it had its own verdict on every part
other vendor: no. Writer, reviser and all three readers are the same model, so they can share blind spots
claim: Theorems 1 to 5, the Fact in section 6, Proposition 6 and the remarks on order types in section 7, as they stand after the repairs. In particular: over IΣ₁, ST, RT and the totality of F_x(x) are equivalent, and CL implies the Kanamori–McAloon principle.
verdict: holds with repairs named

One sentence needs a repair: in Theorem 4, from ST to the totality of F, the reason given for a true step is not available in IΣ₁ (finding 1). Everything else holds as written.

## Verdict per part

| part | verdict |
|---|---|
| Theorem 1, Theorem 2 | holds as written |
| Theorem 3, with the claim on marked slots | holds as written |
| Section 4: Lemmas 1 and 2, Proposition | holds as written |
| Theorem 4, from the totality of F to RT, and RT to ST | holds as written |
| Theorem 4, from ST to the totality of F | holds with the repair in finding 1 |
| Theorem 4, last sentence (PA proves ST, IΣ₁ does not) | holds, and does not need the repaired step (see below) |
| Section 6: Fact, Theorem 5 | holds as written |
| Proposition 6 | holds as written. The paragraph on the upper side is a sketch and says so |
| Section 7, remarks on order types | holds as written |

## Checked

**Theorem 3, step 2.** The claim now speaks of at most z marked slots with at most d levels, and of the time as long as only these and their descendants are used. I tried to break it with other free slots present, with b < z, and with p = 0. It stands.

- For d = 1 a marked slot creates nothing, so the time is at most b + z ≤ 2z.
- For the step, the number of marked slots and descendants at time x is at most z + (x−1)(x+2)/2, which is at most z + x². So z_i bounds both the time x_i and the number of slots to be marked again. That is the hypothesis of the claim for d.
- Between two uses of top slots the free top slots are simply not marked. This is the case that the first wording missed.
- The use of the next top slot adds one to the time, which is the "+1" in g_d. With z ≤ z_i the recursion z_{i+1} ≤ g_d(z_i) follows, and p+1 ≤ z+1 applications suffice, because g_d(x) ≥ x.
- At the root, b = z = 1 gives N+1 ≤ Q_{k−1}(1). For k = 2 this is N ≤ 1, which is exact.

**Theorem 3, step 3.** The case e = 2 of F_e(y) ≥ y·2^y is an equality, and y·2^y ≥ (y+1)² + y holds from y = 3 on. All iterates start at z ≥ 3. The count 2(z+1) and the last two inequalities are right.

**Theorem 4, from the totality of F to RT.** F_{2k−2}(3) exists, because a table of the values F_j(y) ≤ V for a given V is a finite object made by primitive recursion, and existence passes down in j and in y. In the step from d to d+1 of step 3, the iterates of g_d stay below iterates of F_e that occur in the computation of F_{e+1}(2z+2). That value is at most F_{e+1}(F_{e+1}(z)), which occurs in the computation of F_{e+2}(z) because z ≥ 2. So nothing above V is used. In the claim, if Q_{d+1}(z) ≤ B, then by induction on i the value z_i is at most g_d applied i times to z. Hence Q_d(z_i) is at most g_d applied i+1 ≤ z+1 times to z, which is at most Q_{d+1}(z). The claim speaks of sets of slots of one finite tree, which have codes below a fixed bound given by exponentiation. So induction on a bounded formula suffices. The last use is at d = k−1 and z = 1, where Q_d(z) = B. There is no hidden use of a value above B+1.

**Theorem 4, from ST to the totality of F.** The cut off table, the covering of all points from 2K³ to N, and the bounded form of Lemma 2 are right. In Lemma 2, if E_{j+1}(pu) ≤ N, then each iterate of F_j from u exists, because p times it lies below an iterate of E_j. For Lemma 1 see finding 1.

**The last sentence of Theorem 4.** PA proves ST by the direction above. That IΣ₁ does not prove ST follows also without the repaired step. If IΣ₁ proved this Π⁰₂ statement, ν_s would be bounded by a primitive recursive function. The Proposition of section 4, a statement about true natural numbers, excludes that.

**Proposition 6.** The quantifiers are in the right order: the N of CL depends on k alone and serves every e ≤ k. The cases k < e and e = 0 are trivial or excluded. F(S,T) ≤ min(S ∪ T), because the first e elements of S ∪ T contain its least element. The lift S* agrees with S up to max E, so its first e elements are S, whatever follows. All pairs (S,S) with |S| = e have the same shape. So f(S) depends on min S alone. F is a finite object of exponential size, which IΣ₁ can form. Nothing in the argument looks at |S*|, so it covers lifts of exactly ⌊N/2⌋ elements. A failure of KM in the form f(A) < min A is a failure in the form used here.

**Order types, section 7.** An ordinal ω^β that is cut into finitely many pieces has a piece of the same order type. The ordinals ω^β with β < κ⁺ are cofinal in κ⁺, and among finitely many colours one occurs for cofinally many β. For κ regular, κ^{n+1} consists of κ blocks of type κⁿ. Each block has a piece of full type, and one colour is chosen in κ blocks. The pieces are {α < δ : c(α,δ) = ξ}, and the second inequality bounds c on each piece by ξ. If χ is infinite and its cofinality is not ω, countably many bounds have a common bound below χ. At κ^ω the partition argument itself fails: give the block of type κⁿ the colour n. So the limit named there is real for this argument. I did not find an answer to the open question.

**Other parts.** I also read Theorems 1, 2 and 5, the Fact and Lemmas 1 and 2 line by line, and found no gap. In the last part of Theorem 5, every R_i lies above n, so the least point of S* ∪ T* is that of S ∪ T.

**Computation.** I reran a copy of [check_subadditive.py](../../results/supercompact/subcompact-search/check_subadditive.py). It took two minutes, and its output agrees with section 9, with the corrected label. I also wrote a small program of my own for finding 1, which is not in the repository. It computes the ends cut at N+1 and the colours from them, never the whole block. For seven pairs (K,m) with K ≤ 4, thirty values of N each, and all levels from 1 to K, all three parts of Lemma 1 held for the cut off blocks.

**Source.** I read Definition 1 and Theorem 2 of Kojman and Shelah in the [HTML version of their paper](https://ar5iv.labs.arxiv.org/html/math/9805150), through an automated reader. Part 1 of Theorem 2 is KM with f(A) < min A on {1,…,N}. Part 2 says that PA does not prove it. They credit the theorem to Kanamori and McAloon. This is what Proposition 6 needs.

## The gaps named in reports a and b

I read the reports after the above.

| finding | closed? |
|---|---|
| a2 and b1, the claim used while top slots are free | yes |
| a2 and b2, the induction inside IΣ₁ | yes, for step 2 and step 3 |
| a1 and b4, strength of CL | yes. Proposition 6 covers free lifts, which report b had left open |
| a3 and b5, order types | yes. The added case of finite χ is right |
| b3, the label in the script | yes |

Neither report names finding 1 below. Both say that Lemma 1 for the cut off blocks is a bounded induction. That is right, and it is the repair, but the note gave another reason.

## Not checked

- The proof of the theorem of Kanamori and McAloon.
- Dilworth's theorem, Ramsey's theorem and the theorem on the functions that IΣ₁ proves total are used as standard facts.
- The papers of Brooke-Taylor and Friedman and of Lambie-Hanson and Rinot were not opened.
- The sketch that CL follows from the 1-consistency of PA. It is not a claim of the note.

## Findings

1. Place: section 5, from ST to the totality of F, "Lemma 1 holds for the cut off blocks, since its three properties pass to initial segments."
   Problem: the cut off block is an initial segment of the whole block I_K(2K³). The proof works in IΣ₁ and supposes that the value for E_K(2K³) is above N. Then the whole block need not exist in the model, and its existence is close to what is to be proved. So the three properties cannot be inherited from it. The statement is true.
   Repair: run the induction of Lemma 1 on the cut off blocks themselves. It uses only that a block has at most q(m) smaller blocks, and that each of these is a cut off block of the level below. Both are true after the cut. The statement is bounded once exponentiation is available. This was written into the note after this reading.

## What the result depends on

No other result in this repository.
