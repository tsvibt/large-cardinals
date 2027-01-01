# Summary of two reports: A Family of Arrows is equivalent to Leftmost Paths and has measurable bounds

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-arrows-measurable-bounds-a.md), [report b](2026-12-31-claude-arrows-measurable-bounds-b.md) and the five files they read, at commit 955a9dd2d97b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all five files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: M_d is ZFC with at least d measurable cardinals. R(T) says that every halting claim proved by T is true. (1) For each d ≥ 1, PA proves that the arrow principle A_d is equivalent to the path game principle L_d. (2) For each standard d ≥ 1, PA proves that A_(d+2) implies R(M_d) and that R(M_d) implies A_d, assuming the reviewed bounds for Leftmost Paths.
verdict: holds as written

No error and no gap stands. Seven minor points stand, all about wording or a missing reason. One half of one finding is mistaken.

The files: [Arrows.md](../results/measurable/arrows/Arrows.md) has the statement and the proof of (1). It uses passages of [Stopping.md](../results/measurable/arrows/Stopping.md), [Maxima.md](../results/measurable/arrows/Maxima.md) and [Proofs.md](../results/measurable/arrows/Proofs.md). [Section 4 of the shortlist](../results/program/finite-principles-shortlist/README.md#4-a-family-of-arrows) has (2).

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 | about 93 percent for the equivalence and the index step; lower for the bounds |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 92 percent for the equivalence and the index step; lower for the bounds |

Both readers and the writer of this summary are the same model. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two findings are in both lists (points 1 and 2 below). Both readers looked at the two steps that the source asks to have audited, and both found that they hold: the reply that is fixed once, and the union of families that creates no new start.

One difference is only apparent. Report a justifies the count for live records, and report b the silence of quiet records. Both start from the same short line of Stopping.md. Both are right (points 4 and 5).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **Who owns the default: Arrows.md and Stopping.md, "Reverse", first sentence** (a1, b1). The construction gives L_d with the default owned by the side of parity d+3. For odd d that side is A, and L_d as defined has a B default. The text does not say so there. Maxima.md proves that the two conventions are equivalent, at the cost of one round. Repair: say it and link to "Changing the default side".
2. **Three files for one direction: Arrows.md, "Forward"** (a4, b3). Stopping.md and Maxima.md prove this direction for all subsets of [n] as columns. The reader must check that the answers stay in the smaller set of columns. They do. The fixed version says that only a start at B can get the end B, and gives no reason. The reason is that every other column has a member in [d], so it beats B visibly. Repair: one sentence, or one self-contained proof.
3. **Why N > r: Arrows.md and Stopping.md, "Reverse"** (a2). No reason is given. Repair: n > w ≥ 2v + 2 = 2r(D+1) + 4, so n/D > 2r ≥ r + 1.
4. **The count for live records: Stopping.md, "Recovering the windows"** (a3). More than H_0 visible marks give more than H_0 − 3 tail marks. This is at least p_0, because H_0 ≥ Dp_0, D ≥ 9 and p_0 ≥ 1. The last step is not written. Repair: add it.
5. **The old cut for quiet records: the same place** (b2). The line "Maintain Dp_0 ≤ H_0" is not enough by itself. With D = 9, p_0 = 2 and H_0 = 30, the time 3 is after the old cut, but 27 is below H_0. One needs p_0 = ⌊H_0/D⌋. That holds from the second round on, because q is defined in this way and no query is made between rounds. In the first round there is no older record. Repair: say this.
6. **No link to the proof of the equivalence: shortlist, section 4** (a5, in part). The sentence "The arrow reductions give A_i ↔ L_i" has no link. The width is called k there and w in Arrows.md. Repair: link to the section "Equivalence" and name the change of letter.
7. **An original grid has an entry of each side: shortlist, section 4** (b4). The padding argument uses this without saying why. Repair: N > k ≥ 1, so columns 0 and 1 exist.

## Points judged mistaken

- **"The result is stated in two notations" as a defect of the statement** (a5, second half). Only the letter differs. The two statements of A_d agree in the columns, the size of the families, the bound on n and the three conditions. So this is a matter of reading comfort and is kept only as part of point 6.

## What I checked again

I worked through these steps by hand. I did not write a third full report.

- **Forward.** The board made from the starts is legal. The order and the parity of its entries are right. An earlier path attached to a start on the same row may be submitted, and its visible trace is then final. The end B goes only to a start at B, which is its own witness.
- **Reverse, the union.** Each part of the refined partition has at most 2v + 2 ≤ w entries, and padding gives q^w members on every block, where q is the number of columns. An arrow from B must advance, since h > a. Three advancing rows with both parities fail the parity condition.
- **Reverse, the fixed reply.** Each later good level has a witness that agrees at least up to that level. So the longest agreement is at least as long, and the path cut there is legal on the play and agrees with the fixed end at every such level.
- **Reverse, progress.** The start {1, 2, H} beats the fixed end on its row, so it must stop. This gives a ≥ H and then h > H, for all rows at once.
- **Change of the default's owner.** Shifting by one bit keeps order, delay, legality, live counts and quiet windows.
- **The index step.** L_(d+2) gives L_(d+1)^+ by the padding argument. The assumed bounds are then used exactly in the range in which they were reviewed.

A small script of my own (not kept) tested N > r and w ≥ Dr for d < 30 and r < 50, and the order, parity, range and delay of the headers of the board codes for d < 30 and N ≤ 6. It found no failure. It does not test the principle.

## Not checked by anyone here

- The bounds for Leftmost Paths. They are assumed with their own conditions, given in [their summary](2026-12-31-claude-lp-measurable-bounds-summary.md).
- The claims that Stopping.md, Maxima.md and Proofs.md make about their own principles, and the plus versions.
- The full question (d = k = w, without the column B) as a claim of its own. Both readers followed parts of it and saw no problem, but neither verdict covers it.
- No part was checked in Lean.

## Status

The status of claims (1) and (2) goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The conditions are these.

- Claim (1) uses passages of Stopping.md, Maxima.md and Proofs.md, which are drafts. Both readers checked these passages as parts of this argument. The headers of the three files stay as they are.
- Claim (2) assumes the bounds for L_d and L_(d+1)^+. These are checked by a second reader, assuming parts of an [earlier grid draft](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md) and, for the step from R(M_d) to L_d, a published theorem of Martin.

What stays draft: the full question and its equivalence with "L_d for every d", its upper bound, the other forms without players, the remark that condition 1 is needed, and the other sections of the shortlist.

Where it is recorded: the headers of Arrows.md and of the shortlist, the [principle page](../principles/arrows.md), the [list of principles](../principles/README.md), the definition page [measurable](../definitions/measurable.md), the topic pages [measurable](../results/measurable/README.md) and [program](../results/program/README.md), the [history table](../history/README.md), and a dated note in the [history entry](../history/lines/measurable-woodin-and-others.md). In `history/sources.tsv` the word for each whole file stays "draft", because the files hold other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the seven points from here.
