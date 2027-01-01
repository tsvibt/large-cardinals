# Report: The fourth mark and a singular limit of measurables

Written by Claude (claude-opus-5-6) on 2026-12-31 from [results/woodin/partial-swaps/singular.md](../results/woodin/partial-swaps/singular.md) at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), second of two separate readers of this claim
other vendor: yes
claim: (1) ZFC with an infinite increasing sequence of measurable cardinals proves the full question A Family of Arrows. (2) PA proves that the variant with the fourth smallest member is equivalent to reflection for halting claims over the theory "ZFC, and for each d = 1, 2, ... there is an increasing sequence of measurable cardinals of order type omega times d".
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 5.

## The claim as I understood it

Write A_3 for the full question and A_4 for the variant. Both ask, for each width k ≥ 4, for a dimension n > k. Rows are strings of 2n bits. Columns are subsets of [n] that meet [k]. A family of diagrams is given, each with k arrows. Every block of 2^n rows must contain |Y|^k pairwise conflicting diagrams. Some diagram of the family must then work at some levels k ≤ a < h ≤ n:

- its ends, cut to level h, are starts in the family, cut to level h;
- each arrow stops inside [a] with the full visible trace, or advances to a column that is no smaller and has more than a visible marks;
- advancing arrows in one row agree, and the third (for A_3) or fourth (for A_4) mark of every advancing end has the parity of the first difference with every other advancing row.

Claim (1) is a theorem of set theory about A_3. Claim (2) has two directions, both over PA. The upper direction goes from reflection to A_4. The lower direction goes from A_4 to reflection.

The two claims need different work. Claim (1) uses section 2 only. The lower direction of claim (2) uses sections 3 to 6.

## What I read

- All of `singular.md`, sections 1 to 6.
- The principle page [arrows.md](../principles/arrows.md).
- [Arrows.md](../results/measurable/arrows/Arrows.md), [Stopping.md](../results/measurable/arrows/Stopping.md), [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md) and [Grid-measurable-reflection.md](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md), in full. I checked only the passages that the argument uses.
- In [Maxima.md](../results/measurable/arrows/Maxima.md), the section on the extremal family and its neighbours.
- In Martin's book draft *Determinacy of Infinitely Long Games*, the definition of the difference hierarchy and the statement of Theorem 5.2.32.
- After I had my verdict, the [summary of the reports on Leftmost Paths](2026-12-31-claude-lp-measurable-bounds-summary.md), which covers the inherited argument. I did not read the other report on the present claim.

## Checked

**The limit set (section 2).** After thinning, the projections of the starts to each finite level are constant from some point on. These projections fit together and define a closed set. A limit column meets [k], because that is a condition on finitely many positions. The lexicographically greatest infinite column in a fiber exists: choose the least next mark that still has an infinite extension.

**The game (section 2).** The possible first four marks, with the first at most k, have order type ω³k. The possible first three marks have order type ω²k. The existence of an infinite column with a given header is analytic in the row. Martin makes a play winning when the index of the first failure, or the length if nothing fails, is odd. One dummy per run puts the wanted parity at odd places, for either side. The even endpoint is a forced failure when the default loses and a vacuous test when it wins. So the payoff and its complement both have length ω³k + 1 = ω²(ωk) + 1. For three marks the length is ω²k + 1.

**Martin's theorem.** Theorem 5.2.32 says: for a countable ordinal α and a game tree T, if the measurable cardinals above |T| have order type at least α, then the game is determined whenever the payoff and its complement are both in the class of length ω²α + 1. Here the tree is countable and the tests use the limit set as a parameter, which the theorem allows. The theorem gives α = ωk for four marks and α = k for three marks. A sequence of type ω contains k measurable cardinals for every k. This gives claim (1) for all k at once.

**The search for a diagram (section 2).** The hypothesis gives exactly enough conflicting diagrams to partition all total assignments. In each pass all unknown starts of one possible diagram are queried. Every survivor conflicts with that diagram at a start that was unknown before the pass, so it gains a known start. After k passes some diagram is realized.

**The answers (section 2).** I checked all cases: no selected column; a limit column above, equal to or below the selected one; finite and infinite limits; equal rows; and different finite rows with the same limit. A limit column above the selection must be finite, so the exact finite answer is legal. The fourth mark of the representative equals that of the selected column at late stages. The levels a and h are chosen before the dimension is fixed, so the finitely many remaining conditions hold at once.

**The upper direction over PA.** The argument is one proof in ZFC with k as a variable. For each k, PA builds a proof, from the axiom for d = k, that the search for n halts. This is what reflection needs.

**From a family to one strategy (section 3).** The union family satisfies the hypothesis on every block. On mixed blocks any successful diagram would contain a row that differs from two other advancing rows at both parities. On homogeneous blocks the added default queries make every used row advance and give it a partner row, so the parity is right. The count 2v + 2 ≤ k holds. The default has an odd fourth mark because e is odd. A block of 2^n rows with all first differences of one parity is the set of plays of one bit strategy. The query {1, 2, H} beats every code and the default, so it stops and forces a ≥ H.

**The codes (section 4).** Lexicographic order of indices is reversed by the order of columns, as needed. The fourth mark has the parity of j. All test headers lie below L.

**The tests before the main game (section 4).** I checked all four cases of "the committed side tests the other side". I also checked the growth argument. The first zero answer at z > 0 would put z − 1 into two disjoint intervals. Two jumps pass the exponential of any large level. Hence the cut is closed under exponentiation.

**Comprehension on the cut (section 4).** I followed the tree of decisions for jumps and the interleaved tree for projections. In both, a missed positive answer gives an earlier branch.

**The change from finitely many blocks to ω·d blocks (section 5).** This is the new part, and I spent most time here.

- Player I no longer announces which block will fail. The least block with a bad function is selected instead. That block depends only on tails and limits of the sequences. So it stays the same when the first terms of one sequence change.
- If I wins, the opening bit b is fixed first, and then the sequences are chosen. Both values of b lead to a loss for I. For b = 1, a strictly increasing map would send θ many points below f(θ) < θ.
- If II wins, one choice of sequences for all blocks is fixed. Any bad function in any block then lets I win. So all blocks are good at the same time. This simultaneity is what the next step needs.
- A limit block has infinitely many blocks before it. The construction starts it above the tagged sum of all earlier constructions, so the earlier orders have one bound strictly below its first point. The program calls only strictly earlier pieces. Totality is an arithmetic statement, and well-foundedness follows by Π¹₁ induction along d × ω and one more point. That order is well-founded also for a nonstandard d in the cut.

**One sequence inside the model (section 6).** The only ordinal ξ with U(q, ξ) is the limit of block q. So q ↦ κ_q is definable in the expanded language, and Replacement gives one sequence of type ω·d in the model. The measures come from Separation. Completeness uses only functions that belong to the model.

**Reflection (section 6).** The number d and the proof code lie below k, hence in the cut. The model satisfies every axiom that the proof uses. The halting computation found in the cut is also one in the ambient model. This is a contradiction.

**Side remarks.** I checked that the small example in section 1 passes the fourth-mark test and fails the third-mark test. I checked that both controls at the end of section 2 are right, and that the two uses of Gödel's second theorem for A_3 and A_4 are right.

**Scripts.** A short script of my own tested the order, parity and size of the codes for d = 1 to 4; the covering and the adjacent switch of the clock; the example in section 1; and the injectivity of the tree codes on small sequences. For n = 2 it listed every homogeneous block: 8 of even parity and 64 of odd parity. These are the numbers of strategies for A and for B. All tests passed. They test single steps and prove nothing general.

## Not checked

- The proof of Martin's Theorem 5.2.32. I compared its statement with its use and took the theorem on trust.
- An explicit formula for the certificate of the last test (finding 1).
- The statement about Hu's equivalence in section 1, the remark on the complement construction, the remarks on prior work, and the suggestion about the m-th mark. The two claims do not use them.
- The sections of the linked files that this argument does not use.
- Nothing here is checked in Lean.

## Findings

1. Place: section 5, the paragraph that begins "The remaining II-win test goes at".
   Problem (minor): the certificate for the last test is described and not written out. It must now cover ω·d blocks and say that every block before the selected one has no bad function. I checked that each listed part is arithmetic in the coded data. A statement "for all earlier blocks" is a number quantifier, so the complexity does not grow.
   Repair: a table with each component of the certificate and its local check.
2. Place: section 4, the tree test, "available by that position".
   Problem (minor): the address of the membership bit of a node is not stated. With an arbitrary coding the bit could arrive too late, and a true branch would be refused.
   Repair: say that the address of u is c(u). Its bit is then read near pair c(u) + 2, before the mark L + 4c(u).
3. Place: section 4, "Before arithmetic comprehension use this only for competitors whose finite initial segments all have codes", and the later sentence "These competitors have coded prefixes".
   Problem (minor): the base theory on the cut is never named, and the bound that gives these codes is not derived here. It does hold. The least witnesses for finitely many inputs have a maximum, that maximum is one of them, and so it lies in the cut.
   Repair: name the base theory and add that line.
4. Place: section 5, the indexing of the blocks.
   Problem (minor): the headers with g = d + 1 or g = d + 2 and r ≥ 1 exist as codes, but the text does not say what they test. The same holds for the unused headers at g = d + 2, r = 0. They must allow only the empty path.
   Repair: one sentence.
5. Place: section 4, "Repeat every request arbitrarily late".
   Problem (minor): a repeated query has the same answer, so in this setting repetition does nothing. The sentence is left over from the game with rounds. The argument needs only that each request is made once.
   Repair: delete the sentence.

## What the result depends on

- Martin's Theorem 5.2.32, published in his book draft. Claim (1) and the upper direction of claim (2) use it.
- [Grid-measurable-reflection.md](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md), sections 3 to 7: draft. The lower direction uses them. I read them as parts of this argument.
- [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md), sections 3 to 6: its bounds are checked by a second reader, under stated conditions.
- [Stopping.md](../results/measurable/arrows/Stopping.md), the reverse direction: draft. Section 3 adapts it and repeats the steps it needs.

## Confidence

About 95 percent for claim (1) and for the upper direction of claim (2). About 83 percent for the lower direction. It is long, and it leans on inherited arguments that are written briefly.

Three things would change my mind: a wrong use of Martin's index at α = ωk; a way in which the selected block or function depends on the first terms of a sequence; or a part of the last certificate that needs a quantifier over reals of the other kind.
