# Report: One whole word, sharps give the determinacy back, and the exact strength of RW_1 (adversarial reading)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/rw/replay-windows/rw-one-word-converse.md](../../results/rw/replay-windows/rw-one-word-converse.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time: the aim was to break the claim, in one sitting of a few minutes.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), which wrote no part of the note
other vendor: no. Writer and reader are the same model, so this is not an independent reading
claim: RW_1 is Replay Windows with one whole word after the bits. T_1 is ACA_0 with determinacy of all bit games with Σ¹₁ payoff. (1) ACA_0 proves that T_1 is equivalent to "every real has a sharp". (2) PA proves that RW_1 is equivalent to the 1-consistency of T_1, and to: for every n, ZFC with "0^(#n) exists" is 1-consistent. (3) If T_1 + RW_1 is consistent, then in Π⁰₂ theorems PA + RW_1 lies strictly between T_1 and T_1 with Σ¹₃ induction.
verdict: holds as written

I could not break it. I read sections 1 to 5 of the note and Proposition 7 in full, and the parts of the two source texts that they use. The verdict takes the outside theorems under "Not checked" on trust. I formed this view before I opened reports c and d, of which I read only the last sections. I did not open reports a and b.

## Checked

The attacks, with the weakest-looking steps first.

1. **The cut argument in ACA_0 (Theorem 3, from RW_1 to 1-consistency).**
   - *Is the theory U consistent for the right reason?* The counterexample e can be a nonstandard number from outside. The finite part of U interprets K as max(n₀, e) + 1, so K is above e, and RW_1 is used only at that K. This is right.
   - *Is the game long enough?* K is above each numeral, so the run has one round for each number of the metatheory. The seed is forced to side A by two consecutive inspections, which needs three rounds.
   - *Does the false sentence stay false in the cut?* e is below K = t₀, which is in the cut. The cut is closed under exponentiation, so the bounded formula D₀ keeps its truth value.
   - *Closure of the cut.* I redid section 3.3 of the source text for both sides. The bit at c+1 is written after the index i is complete. If Keeper chose B, the opponent's word with the right bit gives a row that is constantly 1 on the cut. If Keeper chose A, a wrong bit gives a row that is constantly 0. Both are contradictions.
   - *Determinacy at depth one, comprehension, set induction.* The slot 2j+1 comes later than the play bits that it reads. In the comprehension game the announcement falls inside the cut, since otherwise A wins. No formula grows along the run.
2. **From 1-consistency to RW_1.** I looked for a hidden induction on H. There is none: k copies of one fixed step are put together, and k is a numeral in the proof that is built. The clause about live rows is kept in each round, also when a play is resumed before a word that Keeper writes. A new quiet row is covered by the cut chosen in its birth round, which is where the off-by-one could have been.
3. **Theorem 1, (iii) to (i).**
   - *Timing.* The node u_i has length at most i, so the rule after round i is decided.
   - *The change from q\* to p_i.* The ordinals given to old nodes change from position to position in q\*, but not in p_i. The order pattern is the same, and the sentence χ moves by (1).
   - *Where the contradiction comes from.* The ranks of p₀, p₁, … descend in the ordinals of the model, and the model is well-founded because T with one top point is a well-order. An empty tree T causes no trouble, since the top point remains.
   - *Nonstandard numbers.* The structures have the numbers of the universe of ACA_0, and truth in them is read from h for all formula codes.
4. **Lemma 2.** The chain has nonstandard length, and the union is taken over the numbers of the metatheory. Facts 1 to 4 are single statements about all i below the length, so no outside induction is needed. I checked that h_b satisfies (B1) for all axiom codes, and (B3) by the map into the structure on m + β. Well-orders in the sense of C are well-orders in the model, because a true descending sequence would pass to ordinals of a well-founded structure.
5. **Soundness against consistency (Theorem 4, Corollary 5, Proposition 6).** Each use of 1-consistency is for a Σ⁰₁ sentence in the form ∃b D₀. The numeral n in "S_n proves θ" may be nonstandard. The proofs allow this, because the sharps are given as one sequence and the structure has a satisfaction relation. The use of Gödel's theorem for strictness needs the consistency of T_1 + RW_1, and this is assumed. Ch(n) is Σ¹₃.
6. **Proposition 7.** The one place where the truth of a sequent could exceed Σ¹₃ is the number quantifier over its formulas. It goes into the Π¹₂ matrix without choice. Π¹₂ formulas never stand on the right.
7. **The source note, Theorem 3(c).** I read the proof once, looking for a hypothesis of Lemma B that is not supplied. In 5.3, 5.4(iv) and step 2 of section 6 the ordinals are c-admissible (or d-admissible) and above an infinite κ, as required. The supremum ζ₁ exists by Π¹₁ comprehension.

A small script in the Python standard library, not kept, tested three pieces of bookkeeping:

- the retagging step in the forcing lemma of the source note: 20,000 random cases with tags below ω·5, no failure;
- the switching output of section 3.3, for a model cut at 40 and all indices below 80;
- the order pattern of q\* against p_i: 3,000 random listings and trees, at every position, no failure.

These are finite tests. They support the bookkeeping only.

## Not checked

- The outside theorems: Silver's theorem that Harrington's principle gives a sharp, the theory of sharps in models of ZFC, and the standard facts of Π¹₁-CA_0 in section 5.1 of the source note.
- The textbook facts in section 6 of the note: normal forms, completeness in ACA_0, cut elimination with partial truth, conservation of ACA_0 over PA.
- Theorem 3(c) of the source note was read once, quickly. This is not a referee's check of it. Theorem 1, (i) to (iv), and what uses it, rest on it.
- The formalization in section 4 of the note is a list of points. I tested each point for a formula of growing complexity and found none. I did not write the formal proof.
- Manthe's paper, and the remark on RW_2, which rests on [fewer-replay-points.md](../../results/rw/replay-windows/fewer-replay-points.md).

I suspect no particular step. If there is an error, I think it most likely sits in the outside facts under Theorem 3(c) of the source note, because those were the least directly checked.

## Findings

1. Place: proof of Proposition 7, the list of the two kinds of formulas.
   Problem: no error. "If β is a well-order then M(h,β) is well-founded", with β free, is a combination of Π¹₁ formulas and is not named in the list. It is equivalent to a Π¹₂ formula and occurs only on the left, so the count is unchanged. [Report d](review-d.md) says the same.
   Repair: none needed.

## What the result depends on

- [one-whole-word.md](../../results/rw/replay-windows/one-whole-word.md), Theorems 1(c), 2 and 3(c): checked by a second reader of the same model, assuming the outside results named there.
- [replay-windows.md](../../results/rw/replay-windows/replay-windows.md), sections 3.1 to 3.4, at depth one: reread here for this claim. Its own header gives its status.
