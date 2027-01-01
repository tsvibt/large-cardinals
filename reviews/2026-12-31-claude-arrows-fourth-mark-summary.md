# Summary of two reports: infinitely many measurable cardinals give A Family of Arrows, and the fourth mark

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-arrows-fourth-mark-a.md), [report b](2026-12-31-claude-arrows-fourth-mark-b.md) and the argument they read, [singular.md](../results/woodin/partial-swaps/singular.md), at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and wrote neither
other vendor: yes
claim: (1) ZFC with an infinite increasing sequence of measurable cardinals proves the full question A Family of Arrows, called A_3 in the source. (2) PA proves that the fourth-mark version A_4 is equivalent to R(T_*). Here T_* is ZFC with, for each d ≥ 1, an axiom that gives an increasing sequence of measurable cardinals of order type ω·d, and R(T) says that every halting claim proved by T is true.
verdict: holds as written

No error and no gap stands. Six minor points stand, all about wording or a missing reason. Two findings are mistaken. Claim (1) and the step from R(T_*) to A_4 assume one published theorem of Martin. The step from A_4 to R(T_*) uses sections of an earlier draft, which both readers read as parts of this argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 | about 97 percent for (1) and for R(T_*) implies A_4; about 85 percent for A_4 implies R(T_*) |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 | about 95 percent for (1) and for R(T_*) implies A_4; about 83 percent for A_4 implies R(T_*) |

Both readers and the writer of this summary are the same model. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two findings are in both lists (points 1 and 2 below). Both readers looked at the two steps that the source asks to have audited, and both found that they hold: the construction of good endpoints at a limit block, and satisfaction for all internal formulas.

One difference is in the remarks outside the claim. Report b checked the two uses of Gödel's second theorem in section 1, for A_3 and A_4. Report a does not mention them. Neither checked the comparison with the Laver period statement.

## Points that stand, all minor

The number of each finding in its report is in brackets. All places are in singular.md.

1. **Unused headers: section 5, first paragraph** (a1, b4). The codes contain headers with g = d+1 and r ≥ 1, and more headers with g = d+2 than the one used by the last test. The text does not say what they test.
   Repair: say that they allow only the empty path.
2. **A leftover sentence: section 4, "Repeat every request arbitrarily late"** (a5, b5). An answer is fixed once it is given, so a repeated query adds nothing. Harmless.
   Repair: delete it.
3. **The certificate of the last test: section 5, "The remaining II-win test goes at"** (b1). It is described and not written out. It must also say that no block before the selected one has a bad function. This is a statement about all natural numbers that code blocks, so the test stays analytic.
   Repair: a table with each component and its check.
4. **The address of a tree node: section 4, the tree test** (b2). The text does not say where the membership bit of a node u is read. With an arbitrary coding it could come too late, and a true branch would be refused.
   Repair: say that the address of u is c(u). The code c gives different nodes different numbers, and the bit is then read before the mark L + 4c(u).
5. **The base theory on the cut: section 4, "Before arithmetic comprehension use this only for"** (b3). The text does not name it, and does not say why the prefixes of the competitors have codes in the cut.
   Repair: name it, and add one line. The least witnesses for finitely many inputs have a maximum. That maximum is one of them, so it lies in the cut.
6. **A missing link: section 1, the sentence on A_4 and LT** (a4). "The project's quoted Hu equivalence" has no link. It is the claim of a preprint, described on the page for the [Laver period statement](../principles/lt.md). The two claims do not use it.
   Repair: give the link and the statement used.

## Points judged mistaken

- **The bound across infinitely many earlier blocks** (a2). Report a says that a reader can miss why it exists. But section 5 says it in the same paragraph: each new block starts "above every preceding supremum even at limit indices". The later paragraph on realizing the endpoints says again that all earlier blocks have a common bound strictly below the endpoint. Nothing is missing.
- **Changing the first terms of the selected block** (a3). Report a says that two facts need to be added. Both are in the text. The selection survives because "every predicate, the auxiliary quantifier and badness itself survive" a change of a finite prefix. The other sequences can be realized again because the text shows this for any increasing sequences of good endpoints, whatever the strategy replies.

Both findings were about wording. Report a itself says that the facts are true.

## What I checked again

I worked through these steps by hand. I did not write a third full report and ran no program.

- **Section 2, the game.** The headers have order type ω³k for four marks and ω²k for three. One dummy test per run corrects the parity. With the endpoint the length is ω²(ωk) + 1 or ω²k + 1, for both sides.
- **Section 2, the answers.** A limit column above the selected one is finite, so the exact answer is a legal column. Two different finite rows with the same limit get ends with a fourth mark of the winning parity, which is also the parity of their first difference. The levels a and h are chosen before the dimension.
- **Section 3.** At most 2v + 2 ≤ k starts are used after the refinement. On a mixed block three advancing rows fail the parity condition. The start {1, 2, H} beats every code and the default, so it must stop, and then a ≥ H.
- **Section 4.** The order and the parity of the headers, and that the default comes last. In the clock test a first answer 0 at z would put z − 1 into two disjoint intervals. The committed side cannot test the other side.
- **Section 5.** The least block with a bad function depends only on tails and limits. Suppose I wins. If the opening bit is 0, starting at an adjacent increase defeats I. If it is 1, the selected map would send θ many points in increasing order below f(θ), which is less than θ. Suppose II wins. Then a bad function in any block lets I choose the bit to defeat II. So all blocks are good at once.
- **Section 6.** κ_q is the least ordinal ξ with U(q, ξ). So Replacement for the expanded language gives one sequence of type ω·d inside the model. This is the step that separate measures alone would not give.

I found no error in them.

## Not checked by anyone here

- The proof of Theorem 5.2.32 in [Martin's book draft](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=254). Both readers compared its statement with the use made of it. I did not open the book.
- The certificate of point 3 as an explicit formula.
- The remark on the Laver period statement, the remarks on earlier work, and the suggestion about the m-th mark for larger m.
- No part was checked in Lean.

## What the result depends on

- Martin's Theorem 5.2.32, for claim (1) and for the step from R(T_*) to A_4.
- Sections 3 to 7 of [Grid-measurable-reflection.md](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md), a draft, for the step from A_4 to R(T_*).
- Methods of [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md), sections 3 to 6, and of [Stopping.md](../results/measurable/arrows/Stopping.md). The argument repeats what it needs from them and does not use their theorems.

## Status

The status of claims (1) and (2) goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The conditions are these.

- Claim (1) and the step from R(T_*) to A_4 assume Martin's theorem.
- The step from A_4 to R(T_*) uses sections 3 to 7 of the earlier grid draft. Both readers read them as parts of this argument. The header of that file stays as it is.

By the same proof, ZFC with an increasing sequence of measurable cardinals of order type ω² proves A_4, under the first condition.

What stays draft: the comparison with the Laver period statement and the other remarks in section 1, the suggestion about the m-th mark, and the equivalence of the full question with "L_d for every d".

Where it is recorded: the header of singular.md, the [principle page](../principles/arrows.md), the [list of principles](../principles/README.md), the definition page [measurable](../definitions/measurable.md), the topic pages [woodin](../results/woodin/README.md) and [measurable](../results/measurable/README.md), the [history table](../history/README.md), and dated notes in the [overview of the folder](../results/woodin/partial-swaps/README.md) and in the [history entry](../history/lines/measurable-woodin-and-others.md). In `history/sources.tsv` and `site/data/source-map.json` nothing was changed, because the file holds other remarks too. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits singular.md can take the six points from here.
