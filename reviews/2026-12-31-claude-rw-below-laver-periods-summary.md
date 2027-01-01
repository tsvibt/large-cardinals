# Summary of two reports: RW equals its registration form over PA, and lies strictly below LT

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-rw-below-laver-periods-a.md), [report b](2026-12-31-claude-rw-below-laver-periods-b.md) and sections 1, 2 and 5 of the [audit](../results/rw/replay-windows/replay-windows-audit.md) they read, at commit 82e4558c5b5e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: (1) PA proves RW ↔ Q, for each number d of whole-word moves and for the single sentences with d = k. (2) PA proves LT → RW. (3) If ZFC with infinitely many Woodin cardinals is consistent, PA does not prove RW → LT.
verdict: holds as written

Here RW is the Replay Windows sentence. Q is its registration form, in which the opponent brings a new table each round. LT says that the first-row periods of the Laver tables are unbounded. PA is Peano arithmetic.

**What the verdict assumes.** Part (1) assumes nothing. Parts (2) and (3) take two outside theorems on trust: Theorem A of Hu's preprint, and the published Martin–Steel theorem, which enters through the upper bound for RW. "Strictly below" means parts (2) and (3) and no more. It does not say that RW is true or that LT is false.

No error and no gap stands. Five minor points stand. They ask for added sentences, not for a changed argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |

Both readers went through the whole argument for the claim. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step.

- They prove one step of section 5 in two ways: that a supercompact cardinal gives infinitely many Woodin cardinals. Report a goes through superstrong cardinals below κ. Report b shows directly that κ is superstrong and Woodin, and then reflects this below κ. I followed both and found no fault. So the step does not hang on the citation.
- Report a lists two points that b does not (points 2 and 4 below). Report b lists one that a mentions only as harmless (point 5).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The induction inside PA is not stated: section 2.4, last paragraph, "formalizable in PA"** (a1, b2). The claim is about PA, and this is the part that the Lean proof of RW ↔ Q does not cover. Repair: name the induction on the number j of finished blocks. After j blocks the target history is the image of the physical one, its tests have succeeded, the physical cut is at least L_D(b_j), and Keeper still has a winning continuation of K − 12j rounds. Every clause is about finite coded objects.
2. **No needed slot falls outside the word: section 2.4, step 1, "whose address fits"** (a2). Repair: say that every slot of length at most b_j lies at or before the cut at the end of block j, which is at most N.
3. **Two facts left to the reader: section 5, "can use this transitive rank to prove both"** (a3, b3). RW passes from V_λ to the universe because it is arithmetic and V_λ has the same natural numbers. And the upper bound is used as a formal proof of RW, which PA can verify. Repair: one sentence for each.
4. **The citation of Jech, chapter 34: section 5** (a4). Report a says that the cited statement appears to be an exercise there. I did not open the chapter, so the exercise number is unconfirmed. Repair: check the place, or give one of the two short arguments in the reports.
5. **The order of announcements: section 2.1** (b1). RW wants the designation of a new start before the cut of that round is announced. Q asks for it after the cut. The text has the reason why this is harmless: no opposing move lies between, and the cut is already determined. It does not give the order of steps. The [Lean handoff note](../results/rw/replay-windows/lean-handoff.md) does. Repair: say that Keeper first computes the cut, then the designation, and announces them in the order that RW requires.

## Points judged mistaken

None. One remark in report a needs a comment. It notes that the principle page sets the audit against the newer [Steel guide](../lean/replay-windows/steel/README.md), which lists strictness below LT as open. The sentence in the guide is about what its Lean proof leaves open. It does not dispute the paper argument.

## What I checked again

I went through sections 2.1 to 2.4 and the last paragraph of section 5 by hand.

- **The jump, side A.** The live rows for i − 1 and i are both inspected in rounds 4 and 5. Each of the two windows would have to contain i − 1, and the windows are disjoint. Side B fails in round 4, because the two rows are complementary after the mark.
- **The mark is passed in time.** c ≤ T + 1, so p ≤ T + 2, and the cut after two rounds is at least T + 2.
- **Live rows.** The hit in the first round of block j comes after all slots of length up to b_{j−1}, and its own length is at most its time, which is below b_j.
- **Quiet rows.** A target 1 of length n in (b_{j−1}, b_j] sits at a physical time after b_{j−1} and no later than the end of block j. The row was inspected at all those times.
- **Budgets.** D ≤ K ≤ T and T ≥ 8 hold at every jump. With d = k, the board for 12k rounds and 12k whole-word moves gives Q for k. No quantifier changes place.
- **The comparison with LT.** From a huge embedding, V_λ is a transitive model of ZFC with infinitely many Woodin cardinals. So the theory in Hu's theorem proves both RW and the consistency of ZFC with infinitely many Woodin cardinals. RW is a "for all, there exists" statement with a primitive recursive test, so reflection applies. The reverse direction is Gödel's second theorem. The draft lower bound for RW is not used.
- **Small cases.** A short program of mine found no failure of the side A step in 21,014 cases (c = 3, every first zero i > 0, all choices of five cuts up to N = 15). It also confirmed the slot bound in small cases and the inequality in 2.3 for 8 ≤ T < 400. These are local checks. They do not test a full contest.

## Not checked by anyone here

- The proof of Hu's Theorem A. It is a recent preprint. Both readers looked up its statement. I did not look it up again. Report a notes that, by its author's account, AI systems generated the draft and its Lean development.
- The proof of the Martin–Steel theorem.
- Sections 3, 4 and 6 of the audit. The claim does not use them.
- The Lean builds. The equivalence in Lean is about the ordinary natural numbers, not about provability in PA.

## Status

The status of this claim goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The conditions are stated wherever the status is. Part (1) has none. Parts (2) and (3) assume Hu's Theorem A, a preprint not checked here, and the published Martin–Steel theorem.

The one result of this repository that the argument uses is the upper bound for RW in [replay-windows.md](../results/rw/replay-windows/replay-windows.md), section 2. It is itself checked by a second reader ([summary](2026-12-31-claude-rw-upper-woodin-summary.md)), assuming Martin–Steel.

- The header of the [audit](../results/rw/replay-windows/replay-windows-audit.md) now names this claim with its own status. Every other claim in the audit stays draft, including the one-bit comparison in section 3 and the one-game results in section 6.
- The same status is repeated on the [principle page](../principles/rw.md), on the [topic page](../results/rw/README.md), and in a dated note in the [history entry](../history/lines/rw-unf.md).
- The [overview](../results/rw/replay-windows/README.md) and the [assessment](../results/rw/replay-windows/research-status.md) restate the claim and keep their status. So do the one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json`, because the audit holds other claims too.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the audit can take the five points from here.
