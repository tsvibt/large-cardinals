# Report: the first letter in the compiler for Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/unf/copying-jumps/Greedy-words-first-letter.md) and [its script](../../results/unf/copying-jumps/first_letter_check.py), both not yet committed when read (working tree on top of commit 5e7b98c9faaf; the note's SHA-256 begins `03e338571db3`, the script's `c177468d5c00`). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b of two, working without sight of the other report
other vendor: no. A fresh job of the same vendor and model that took no part in the work
claim: Theorem 1: for every finite program of guarded recursions and every finite list of first-order questions there are a word length d and a finite pattern list such that, in every greedy structure with first letter τ, (a) the relations read off from the entry words satisfy their defining equations, (b) each root word W_j(z,u) is kept exactly when question j is true of z,u, for every z, (c) every true existential subformula has a least witness, and (d) the relations do not depend on z. Theorem 2: in the limit structure of GW_m one row preserves all questions on the list, with one parameter z from an earlier stage left unmoved.
verdict: holds as written

The verdict covers Lemma 0, Lemmas 1 to 4, Theorems 1 and 2, and the remarks in sections 6 to 8 of the note. The bound in section 9 of the note also uses sections 6 to 8 of [Greedy words and Vopěnka cardinals](../../results/unf/copying-jumps/Vopenka-greedy-words.md) (called V below). Those are a draft. I did not review them, so this report does not raise the status of the bound.

I found no gap in the argument. The findings below are about wording. None is needed for the truth of a statement.

## Checked

1. **Definitions.** Matching, the appended letter, first blockers, the sets X_i, the moving rows and the frozen first position agree with the [page of GW](../../principles/gw.md). Every pattern in the table is a legal pattern of GW: its pairs lie in {1,…,d+1}, and the appended letter is the product of positions d−1 and d, which are U and V. The tags are ordinary letters, so they enter neither d nor the pattern list. The order of choice is therefore right: program, then d and the patterns, then witnesses, then tags.
2. **Lemma 0.** I rebuilt it from the three requirements of GW. First blockers and products of letters from a standard stage appear one stage later. For a standard j > i with t ≤ b_j, the set S of requirement 3 contains every letter of L up to b_j, because n is nonstandard. Values of the row are products, so they stay in L. The bounds ac > t and at ∈ I follow as stated. For item 4 the parameter must come from X_(i−1), and the statement says so.
3. **The transition table.** I checked for each of the 17 rows that every target register is set, with the one intended exception in row 10. The registers are compared in the order Z, tags, phase, stage, gate. So the last column of the table is right in each row. Row 1 includes the case z = τ, where the phase decides. In row 17 equality of the stages gives a later word, because every entry gate of a block lies above its inner gates. This also covers a call from the body of one relation to another relation of the same block.
4. **Lemma 1.** The target v is arbitrary in this lemma. That is what is needed, since K is given on all of L^d. The pairs with target T_h force the phase and gate of the source. Distinct tags suffice for this.
5. **Lemma 4.** I recomputed the signs of all items, and of displays (2) and (3). In item 4 the matched words differ in one register only. So the least kept one carries the least witness, and only (K2) is used. Well-foundedness is not used anywhere.
6. **Theorem 1.** The induction is on the finite formula, for state words with arbitrary letters in the unused registers. So (c) holds for every assignment, and not only for assignments that some evaluation reaches. The relations are defined from K first. The equations are then derived. There is no circular step.
7. **Theorem 2.** All letters of a root word other than z are tags or arguments, hence at most t, and the tags lie below c. The image of a root word is the root word of the moved arguments. In scheme 2, c depends on z and the bound only, as V needs.
8. **Section 6.** The bodies for P, A and E express what section 6 of V describes: the pair order, the reserved indices, valid instructions, the two reasons to skip, and comparison with a whole earlier row. Every call of A or E that can matter has a stage below α. So the guarded and the plain equations agree. The formulas to be coded contain the symbols A and E, but no tags. This is not circular, since the formulas are fixed as syntax first.
9. **The remark on ω.** The three steps are correct. In step 2 the map is defined at γ, since its domain is β + 1 with β = γ. It fixes the padding, since 0 < γ.
10. **The counterexample ω + ℤ.** There are exactly two solutions. Both satisfy the equation. I checked both quantifiers for every assignment: each has a least witness when it has one. The two solutions differ on all of ℤ. The note claims only that (a) and (c) do not force agreement, and this is shown.
11. **The script.** I read it and ran it (Python 3, 120 seconds). Every number in the table of section 10 was reproduced: 37,500 words, 24,876 true, 0 wrong, 18,763 witness tests with 0 wrong; then 5,096 wrong, all below the least tag; then 125 words, length 31, 199 patterns, 0 wrong. The evaluator is a faithful form of the greedy rule on the full dictionary. It uses no knowledge of registers.
12. **My own computations**, with separately written code (not kept). They cover points that the script leaves out.
    - A second compiler with one digit per phase and gate and up to 43 letters, tags at random places. On 40 random programs with two blocks I compared the relations read off from K with the right-hand sides of their own equations. This is (a) itself: 34,627 instances, 0 wrong. For (b): 41,905 root words, 0 wrong. For (c): 5,640 existential states in bodies and questions, with random letters in all registers, 4,190 of them with a witness, 0 wrong.
    - The same with the least tag at the third letter, 15 programs: (a) 13,561 instances and (c) 2,010 states, 0 wrong. For (b), 16,549 root words: 327 wrong, all with z below the least tag. This agrees with section 8 of the note.
    - The recursion for A and E, evaluated directly up to index 120,000 with two instruction formulas. No reserved index was also a valid instruction index. Every active index had a new member set, and all members lay below it. The first active index outside the reserved ones is 21,025, with the single member 2. The other valid instructions were skipped as initial segments (2,768) or as duplicates (1,383). This tests the definition, not the words for it.

## Not checked

- Sections 6 to 8 of V, beyond the points where the note connects to them: which questions are asked, which schemes are used, and the ω of step 1. Section 9 of V, and its proposed version over PA, were not reviewed.
- The theorems, in the strict sense, on an ill-founded order by computation. All tests are on finite orders. For ill-founded orders the evidence is the proof.
- Whether two relations R_z and R_τ can differ in a limit of GW witnesses. The note leaves this undecided, and so do I.
- I made no literature search. The note cites no outside work.

## Findings

All are remarks on wording. The argument holds without them.

1. Place: section 3, proof of Lemma 1, "Two pairs have the same target only in row 12".
   Problem: read literally this is false. In the common part the pairs (PH_e, T_h), (GA_e, T_h) and (T_h, T_h) share the target T_h. They can be satisfied together because w is in the state λ, which the first half of the proof shows in the other direction. In row 12 the two pairs coincide if s and t are the same term.
   Repair: "Outside the common part, two different pairs have the same target only in row 12. The pairs of the common part agree because w is in state λ."
2. Place: section 3, Lemma 1, "In all other rows it exists".
   Problem: this is meant for a pattern that starts at the state of w. The sentence does not say so.
   Repair: add "for a pattern that starts at λ".
3. Place: section 3, after the table, "Rows 2 to 14, 16 and 17 are repeated for every occurrence".
   Problem: row 1 is repeated too, once for each question j. Only row 15 occurs once.
   Repair: "All rows except row 15 are repeated, for every question, symbol or occurrence".
4. Place: section 8, the second repair by cases.
   Problem: with t₀ above τ the constant c₀ no longer names the first letter, but section 6 writes 0 for c₀ in the reserved indices. The sentence "the proofs above go through unchanged" is right for Theorem 1. The program of section 6 would need a small change.
   Repair: say that in this variant 0 is written as the definable first letter. This is a side remark and no theorem uses it.
5. Place: section 7, the remark on ω, step 2.
   Problem: η is used for the bound and for the running ordinal in the pairs (η, η+1).
   Repair: another letter for the pairs, and "for η' + 1 < δ".
6. Place: section 10, test A.
   Problem: the 18,763 witness tests use existential states of the two questions only, and at most 40 words per state. The table says "at existential states".
   Repair: say so. My second compiler tested the bodies as well.

## What the result depends on

- Theorems 1 and 2: the statement of GW only.
- The bound GW_m ⇒ Con(ZFC + at least m−1 Vopěnka cardinals): in addition sections 6 to 8 of V, status draft, and the compactness step at the end of section 5 of V. The [summary of two earlier readings](../2026-12-31-claude-gw-vopenka-bounds-summary.md) named one gap for this bound, the first position of a word, and a minor point about ω. In my reading the note closes both. I read that summary because the note is made from it.
