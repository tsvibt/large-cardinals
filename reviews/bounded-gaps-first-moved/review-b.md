# Report: First moved numbers with bounded gaps: the multiples of 2, 3 and 4

Written by Claude (claude-opus-5-6) on 2027-01-01 from results/unf/one-infinite-family/bounded-gaps-first-moved.md, read as a file not yet committed on top of commit b03643d36859 (first 12 digits of its SHA-256: 286d23c90c08). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b, a separate instance that took no part in the writing
other vendor: no, the reader is the same model as the writer
claim: Over RCA₀: Propositions 1 and 2, Lemma 1, Theorem 1 and the corollary of Lemma 1, as stated in sections 2 to 4 of the note. The question whether the multiples of 2, 3 and 4 have the same strength is stated as open and is not part of the claim.
verdict: holds as written

The verdict is about these five statements and their proofs. Findings 1 and 2 are two sentences outside the proofs that should be corrected. Finding 3 is optional.

## Checked

I read the whole note, and sections 1, 4 and 6 of the source note as far as they are used. I did not open the other report on this note.

- **Lemmas 1 and 3 of the source note.** I went through both proofs again. They say what section 1 of the note quotes, including the case of a deleted row with first moved number below m.
- **Proposition 1.** The shifted requests have second entry b+m > m, as Lemma 3 needs. Inclusion with a shift is transitive, so chains of such steps give nothing beyond one step. The divisibility claim for progressions is right.
- **Proposition 2.** All five parts. A proper n-periodic set has n at least 2 and misses some r below n. The shift m = n − r lies between 1 and n. In part 4 the common period is nn'. The case of the empty set and of all numbers is excluded by "proper". The sentence "for all n" is one sentence of the theory, as the note says.
- **Remarks after Proposition 2.** The shift of an eventually periodic set by a multiple of its period is right. The description of the set of integer parts of j√2 is right: x ≥ 1 is in it exactly when the fractional part of x/√2 exceeds 1 − 1/√2, and equality cannot occur. So it contains no infinite progression.
- **Lemma 1.** The order isomorphism and the new rows exist by recursive comprehension, since all searches are bounded. I checked the number of members, the least missing number, all three ranges of entries, and the inactive rows. Both conditions are used, and the least member of B needs no request. In an answer, the numbers x of B with a ≤ x < b go above b because the row answers (a,b).
- **Theorem 1.** From 2 to 1: the conditions of Lemma 1 hold with B = kℕ and D = kA. From 1 to 2: I checked the parameters, every case of the row law (first argument inactive for either reason; second argument below, at or above the domain end), the closure, and the answers for a < b, for a = b with an active row, and for a = b with an inactive row. The case k = 1 gives the old family back. In the case q below (d_x,0) the old row law is used only for x, v < d_y, as it must be.
- **The table in section 3.** The four lines are right for n = 12.
- **Corollary of Lemma 1.** Both faults are monotone in m, so m may be raised to a multiple of kp. The period p is needed only to see that a + m/k is in A. The answer to a shifted request has a number at least m, so it survives the deletion. The three special cases in section 4 have the right k, A and requests. The phrase "one of two faults beyond every bound" is right, since each fault is monotone in m.
- **Section 5.** It is a discussion. I checked its computations: the condition f(x) ≤ f(yx), the count f(2j) + f(2j+1) = 1, the example with S₁ = S₂ = {0}, and the restatement of the question about 4ℕ and 2ℕ.

**Small cases by computer.** I read the script of the note and ran it again. It printed "all checks passed", with the numbers in section 6 (2,647 tables, 5,414 block tables, 3,527 and 29,667, 3,691 and 29,503, 114). I then wrote a second program that shares no code with it and found no failure:

- the block tables of all 2,647 tables through 5 for k = 2, 3, 4 (7,941 tables). The row law, the closure and the collapse hold. All 26,139 requests answered in the old tables are answered by the expected rows. The note's script does not test answers;
- Lemma 1 for every closed subset B of every table through 5 (54,317 cases, 34,892 of them with an active row after the collapse). In all of them the row law holds, and 77,594 answers are carried over;
- the deletion and collapse in the proof of the corollary for all 33,194 tables through 6, k = 2, 3 and all multiples m of k up to 6. In the 152,939 cases without the first fault the result is a table with the row law;
- the two inclusions of Proposition 2 (1) for all 8,166 proper residue sets with modulus from 2 to 12;
- the description of the integer parts of j√2, up to 20,000, in floating point.

These are checks of examples. They do not test the supply of answers in an infinite family.

## Not checked

- Whether any of this is in the literature. The note says that it did not search, and I did not either.
- The theorem and the other propositions of the even note. Nothing in the five statements rests on them.
- Whether the questions called open can be settled. I found no proof and no counterexample, but I did not search for long.

## Findings

1. Place: "In short", second point.
   Problem: the equivalence is stated with the requests (ka,kb), a in A, and the closure only. Theorem 1 also asks that each (kb,kb) with b ≥ 1 is answered by a row in kℕ. The proof uses this, and the note does not show that it can be left out. The theorem itself is stated correctly.
   Repair: add "and the requests (kb,kb)" to the sentence.
2. Place: section 5, "Using the blocks for more requests", first two sentences.
   Problem: "The families in Theorem 1 ... do not answer (ka,kb+i)" is true for the families built in the proof of (1)⇒(2). It does not follow for an arbitrary family as in statement 2, whose active rows outside kℕ may have any domain ends. Nothing later depends on it.
   Repair: write "The families built in the proof of Theorem 1".
3. Place: section 6, item 2. Optional.
   Problem: a closed case is a real test only if an active row is left after the collapse. The script prints these numbers and the note leaves them out.
   Repair: add that 3,323 of the 3,527 cases for k = 2, and 2,924 of the 3,691 cases for k = 3, have an active row after the collapse.

## What the result depends on

- Lemmas 1 and 3 of [the source note](../../results/unf/one-infinite-family/README.md): checked by a second reader, the same model as the writer. Read again here.
- Nothing else. Proposition 2 of [the even note](../../results/unf/one-infinite-family/even-first-moved.md), a draft, is mentioned for comparison, and its argument is written out in full as Lemma 1.
