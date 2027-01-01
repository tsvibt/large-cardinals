# Report: The first letter in the compiler for Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01 (finished at 02:57), from [the note](../../results/unf/copying-jumps/Greedy-words-first-letter.md) and [its script](../../results/unf/copying-jumps/first_letter_check.py), both not yet committed, in a working copy at commit 5e7b98c9faaf. Not peer reviewed.

SHA-256 of the note as read: 03e338571db38b067c363b1ab5e3f6e8cf37af90ee04fb7565203c244888b605. Of the script: c177468d5c00078164a57ac3a0cfa8a96909a0716b68d8f5e6cc53e577ebe612.

writer: Anthropic Claude (claude-opus-5-6)
reader: Claude (claude-opus-5-6), reader a, who took no part in writing the note and has not seen the other reader's report
other vendor: no. The writer and the reader are the same model, so they may share blind spots
claim: Theorem 1 (the compiled words compute a finite program of guarded recursions and a finite list of questions in every greedy structure, also an ill-founded one, with relations that do not depend on z) and Theorem 2 (one row of GW preserves all listed questions, with one parameter z from an earlier stage unmoved). Combined with sections 6 to 8 of the source note V, a draft, this supports that ZFC proves: GW_m implies Con(ZFC + at least m−1 Vopěnka cardinals).
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4, none of which affects a step. The verdict is for Theorem 1, Theorem 2, and the claim that they close the gap in section 5 of V. It is **not** a verdict on sections 6 to 8 of V, so the lower bound itself still rests on a draft.

V is [Greedy words and Vopěnka cardinals](../../results/unf/copying-jumps/Vopenka-greedy-words.md).

## What was read

The note and the script, every line. V, sections 1, 3 and 5 to 9. The [statement of GW](../../principles/gw.md). The last section of [lower](../../results/vopenka/greedy-words-swaps/lower.md). The [summary](../2026-12-31-claude-gw-vopenka-bounds-summary.md) of the two earlier readings of V. No published work was opened, because the note cites none.

## Checked

**Lemma 0.**

- A word over L lies in a standard stage, hence in the dictionary. Its first kept match lies one stage later. A product of two letters of L is in L as soon as it is defined in the ambient structure. So the comparison letter is the same in both places, also when it is missing. This gives (K1) in both directions, and (K2) with the least blocker of the whole dictionary.
- Rows. For t in the interval there is a standard j > i with b_j ≥ t. The source set X_{n−1} ∩ (−∞, b_j] contains all letters of L up to b_j, because n − 1 is nonstandard. Images are products, so they are in L. The chain t < ac ≤ at ≤ ab_j puts at in the interval.
- Item 4 uses i ≥ 1 and z ∈ X_{i−1}, exactly as in requirement 3 of GW. There z may have any position in the order.

**Sections 2 and 3, the table.** I worked out the full target word of each of the 17 rows from the pairs.

- The source state is really tested: the pair (PH_e, T_h) together with (T_h, T_h) forces the digit of the source, since the tags are distinct. So a word in one state can match only the rows of that state, against any target whatever, kept or not.
- Every target position is fixed, except ρ(x) in row 10. Without the pairs for U, V and the padding this would fail. They are all there.
- Lexicographic order. Row 1 falls at position 1, or at the phase when z = τ. Rows 2 to 11 fall at the gate, with equal phase and stage. Rows 12, 13, 14 and 16 fall at the phase. In rows 15 and 17 the stage decides, and at equal stages the gate rises, so the edge is absent. The entry gates lie above all starred gates of the same phase, also for a call from one body to another relation of the block.
- Row 1 is the only place where "τ is the first letter of L" is used. This agrees with section 8.
- Product test: U, V are the last two positions, in the order needed for w_{d+1} = w_{d−1}w_d. The pair into the extra letter asks that the product is defined, as in GW.

**Section 4, signs.** I recomputed the number of negations on each path: W to pre to [Θ], ent to pre to [φ], the atoms, [s<t] to O_0 to O_1, disjunction and existence. All are right. A call whose stage is not smaller gives a word [·]* with no edge. That word is kept, and the call counts as false. This is the guard in the definition of G^α.

**Section 5, the logical skeleton.**

- The relations are defined from K by (1), before anything is proved about them. The claim is an induction on a finite formula, with those relations as fixed predicates. It uses no order induction and no uniqueness. So there is no circular step.
- The stage register keeps α throughout a body, so the guard always compares with the right letter. Bound variables have their own registers, and α cannot be rebound.
- Words in every state with arbitrary registers exist in L^d, and the greedy rule holds for all of them. So (a) and (c) hold for all assignments, and not only for those reached from a root word.
- Order of quantifiers: program, then N and ℓ, then d and the pattern list, then the greedy structure, then the tags. This is the order that GW allows, since the list is given before the alphabet.
- (d) holds by inspection. The entry word contains only R, α, the arguments and the tags.
- Base theory. Theorem 1 is elementary. It is applied inside ZFC to set structures, with induction only on the finite syntax of ZFC's natural numbers. Lemma 0 uses an ultraproduct and a choice of witnesses. Nothing beyond ZFC is used.

**Section 6.**

- The body of P says what V asks for. The three bodies of P, A and E use the symbols only as the definition of a program allows.
- Guards: each same-block call stands beside a condition that puts its stage below α, or inside a quantifier bounded below b with b < α. So φ and φ^α are equivalent for every interpretation of the symbols.
- φ_1, …, φ_q are formulas in the symbols, fixed before the program is compiled. The questions may depend on them, and they do not depend on the questions. So the order of choices is not circular.
- An empty or initial candidate is skipped, and the first letter of L is p(0,0) = o(0), the code of the empty set. So z = τ does occur in section 8 of V, as the note says.
- The queries that V makes for least elements in its sections 6 and 7 each have finitely many parameters, so each can be a question u_1, …, u_e.

**Section 7.** All letters of W_j(z, u) after the first are tags or entries of u, hence ≤ t. The tags are below c, hence fixed. So moving the word gives exactly W_j(z, au) or W_j(az, au). In scheme 2 the critical letter c is chosen from z and the bound only, before t. For the last interval the marks are chosen without reference to z. This is what V needs.

**The remark on ω.** With bound 0 the criterion gives 0 < γ < δ. If γ = η′ + 1, then β = γ gives g(γ) = γ, against g(γ) > β. Padding by 0 or by a repeated entry is fixed by g, so it does no harm. So ω ≤ γ < δ. I also checked that this, with the regularity argument of V, gives "uncountable", and that δ cannot be a successor (take β = δ − 1).

**Section 8.** Both failures are real as described. In the example on ω + ℤ both solutions satisfy the equation, and both quantifiers have least witnesses. The note says correctly that this does not show that two such solutions occur in a limit of witnesses of GW.

**The script.** I read it and reran it: 120 seconds. All counts agree with the table in section 10 (37,500, 24,876, 0 wrong, 18,763 and 0; 37,500 and 5,096, all with z below the least tag; 31, 199, 125 and 0).

**A second implementation.** I wrote another compiler and evaluator from the prose of section 3, with a different numbering of the gates, two or three tags, three blocks with five relation symbols, and orders of three or four letters. It tests parts (a) and (c) directly, which the script of the note does only in part. The relations are read from the entry words. Then each equation is compared with a direct evaluation of its body in which those same relations are used.

| test, 150 random programs | cases | wrong |
|---|---|---|
| (a) equations at all stages and arguments | 12,739 (7,139 true) | 0 |
| (b) root words, all z | 3,694 (2,305 true) | 0 |
| (c) least witness is the first blocker, in bodies and questions, random registers | 5,121 | 0 |

That program is not in the repository. Finite orders are well-founded, so neither program tests the ill-founded case. That case rests on the proof.

## Not checked

- Sections 6, 7 and 8 of V as proofs. I read them to see what they ask of the compiler, and not as a referee of them.
- The pairing P and the recursion for A and E in an ill-founded order. The note checks, and I checked, only that they are allowed programs and that the needed queries can be listed.
- The plan over PA in section 9 of V, and the upper bound.

## Findings

All four are minor. None needs a change for the proof to stand.

1. Place: section 3, proof of Lemma 1, "Two pairs have the same target only in row 12".
   Problem: false as worded. In every row the pairs (PH_e, T_h), (GA_e, T_h) and (T_h, T_h) have the same target T_h. The proof has already used them to read off the source state, and they are compatible when the source is in state λ. So the conclusion is right.
   Repair: write "Outside the tag positions, two pairs have the same target only in row 12", and add that the pairs into the tags agree because w is in state λ.

2. Place: Theorem 1(c), for a formula inside a body.
   Problem: the truth of G^α depends on α also when α is not free in G. The text speaks only of an assignment to the free variables.
   Repair: "For every α and every assignment of letters to its free variables".

3. Place: section 7, "What section 8 of V needs", "By item 1, g preserves R".
   Problem: the model M of section 8 of V lives in the structure given by compactness. The stages X_i and item 1 of Theorem 2 belong to the limit structures L for one finite list. What is used in M is scheme 2, and item 1 is the reason why each finite part of scheme 2 can be satisfied.
   Repair: write "By scheme 2, which item 1 supplies".

4. Place: section 10, row A, "first blockers at existential states compared with least witnesses".
   Problem: the script does this only for existential states of the questions, and for at most 40 words per state. States in the bodies of relations are left out. The table does not say so.
   Repair: say it. The second implementation above covers the bodies and found no error.

## What the result depends on

- Theorems 1 and 2: only the [statement of GW](../../principles/gw.md). Lemma 0 is proved in the note.
- The lower bound in section 9 of the note: sections 6 to 8 of [V](../../results/unf/copying-jumps/Vopenka-greedy-words.md), status **draft**, and the use of compactness in section 5 of V. If the status of the note is raised, its status line should say that only Theorems 1 and 2 are covered, and that the lower bound assumes those sections.

I changed nothing in the note and did not touch its status line.
