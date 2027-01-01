# Summary of two reports: RW from infinitely many Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-rw-upper-woodin-a.md), [report b](2026-12-31-claude-rw-upper-woodin-b.md) and the three files they read, at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all three files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC with infinitely many Woodin cardinals proves RW: for every k ≥ 1 there is one N > k such that Keeper wins the k-round contest with k whole-word moves on every board of word length N.
verdict: holds as written

The verdict takes the published theorem of Martin and Steel (projective determinacy from Woodin cardinals) on trust. No error and no gap stands. Six minor points stand. They ask for added sentences, not for a changed argument.

The files:

- **R**: [replay-windows.md](../results/rw/replay-windows/replay-windows.md), section 2, the direct proof
- **Q**: [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md), sections 2 and 5, the same proof for the registration game
- **U**: [UPPER.md](../lean/replay-windows/UPPER.md), the guide to the earlier Lean work

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

Both readers went through the whole direct proof in R. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Report a has one point that b does not list (point 2 below). Report b alone objects to the status line of U (point 6).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The cited theorem is not stated: R, section 2, "By Martin–Steel", and Q, section 5, "Upper bound"** (a1, b2). The usual form asks for n Woodin cardinals with a measurable cardinal above them. Neither place says so, or says where the measurable comes from. It comes from the next Woodin cardinal, by the argument in U, "Inside arbitrary models". I checked that argument and it is right. Q does link to chapter 8 of Martin's book. R gives no reference. Repair: state the form used, and add that sentence.
2. **Why determinacy applies: R, section 2, at display (1)** (a2). R does not say at this place that the payoff is projective in the board and the start. It also does not say how determinacy for games on integers gives determinacy for bit games. Q, section 2, first paragraph, has the second fact. Repair: one sentence for each.
3. **Success persists when N grows: R, section 2, "Success persists as N increases"** (a4, b1). The later steps rest on this, and R gives it two short sentences. The reader has to see three things. A cut-down board is again a board. The longer strategy extends the shorter one, so Challenger's plays cut down to legal plays. Saved positions match by index. Q, section 2, says part of this. Repair: three sentences.
4. **The single sentence, and the step from Q to RW: Q, sections 2 and 5** (a3, b3). The displayed claim is for each standard depth. The sentence with depth equal to k is only a bullet in section 5, and it is about the registration game. This does not touch R, which proves RW directly and states the uniform version at the end of its proof. Repair: state the uniform claim, and link the easy direction in the [audit](../results/rw/replay-windows/replay-windows-audit.md), section 2.1.
5. **U is out of date: "The open target is still" and item 3 of "Next proof obligations"** (a5, b4). U says that the game argument inside a possibly nonstandard universe has not been formalized. The newer [Steel guide](../lean/replay-windows/steel/README.md) reports that it has been (`ReplaySteel.Internal.Finite.diagonal`). The formal derivation of the arithmetic sentence is still open. Repair: a dated pointer at the top of U.
6. **One status for a page with several theorems: U, header** (b4). `W.upper` and `W.ambient_upper` take two representation theorems as hypotheses. U says this in its table, so no reader of the whole page is misled. The header alone does not say it. Repair: give the status for each theorem.

## Points judged mistaken

None.

## What I checked again

I went through the direct proof in R by hand, step by step.

- **The infinite contest.** At each saved position Keeper's moves are the existential ones in the chosen polarity, so returning to any saved position is safe. The cut lies past all 1s of every quiet row, the new one included, and past a further 1 of each older live row. This matches the rule that a new row is not inspected in its own round.
- **Bad positions.** Before a Keeper move, a success at N after the move gives a success at N before it. For a cut, N must be at least the cut. Before a Challenger move, the failing moves at each N form a nonempty clopen set in a compact space. These sets shrink as N grows because of point 3. The same step for boards gives one N for all boards.
- **The order of quantifiers.** Only single moves are cut to length N, never a whole response function. So discontinuous replies of Keeper do no harm.
- **Depth equal to k.** Projective determinacy is one sentence of set theory. The induction is on the number of rounds for a fixed k, so a nonstandard k does no harm.
- **Small cases.** On the second board in section 1 of R, with k = 4 and N = 8, both labels fail for the second row, as R says. At N = 9 the cuts 5, 7, 8, 9 avoid that failure.
- **The count in U.** A short program of mine gives 524,288 + 59,392 = 583,680 winning policies, the number in U and in both reports.

## Not checked by anyone here

- The proof of the Martin–Steel theorem. Both readers found its usual form in secondary sources. I did not look it up again.
- The Lean builds, and the upstream Lean proof of projective determinacy.
- The version of the proof inside second-order arithmetic for each fixed depth.
- The lower bound, the memory bounds and the comparisons in the same files. The lower bound has [its](2026-12-31-claude-rw-lower-one-woodin-a.md) [own](2026-12-31-claude-rw-lower-one-woodin-b.md) reports.

## Status

The status of this one claim goes from draft to **checked by a second reader**, assuming the published Martin–Steel theorem. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The argument in R uses no other result of this repository.

- The header of R now names this claim with its own status. Every other claim in R stays draft.
- The same status is repeated on the [principle page](../principles/rw.md), in the [list of principles](../principles/README.md), on the [topic page](../results/rw/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/rw-unf.md).
- Q, U and the [overview](../results/rw/replay-windows/README.md) keep their status. So do the one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json`, because those files hold other claims too.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits R, Q or U can take the six points from here.
