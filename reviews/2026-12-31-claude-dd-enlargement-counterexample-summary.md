# Summary of two reports: a complete delayed-deletion board that cannot be enlarged to carry Laver labels

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-dd-enlargement-counterexample-a.md), [report b](2026-12-31-claude-dd-enlargement-counterexample-b.md), [the width-16 note](../results/delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md) and [the trimming note](../results/delayed-deletion/laver-reversal-attempts/dd-trimming.md), section 1, at commit 82e4558c5b5e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: the enlargement conjecture for delayed deletion (DD) is false at width 16, and already at width 12. At each width there are a starter h and a complete board containing h such that no complete board of the same width that contains this board has a part with Laver labels for h, at any table level.
verdict: holds with repairs named

One false number stands, in a side remark that the proof does not use. No gap stands. I found nothing against the refutation at either width. The argument stays **draft** until the number is repaired and looked at again.

A board is a finite family of bit masks of one width. It is complete if every ordered pair of its masks has an answer on it, by the rule on [the DD page](../principles/dd.md). Laver labels attach rows of a classical Laver table to some masks, so that answers follow the table.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 1 | 0 | 2 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 1 | 0 | 2 |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They name the same three findings and disagree on no step. Two differences needed a look.

- **How many position maps remain at width 12.** The map φ sends each valuation to the first position deleted by masks of that valuation. Both reports find 20 candidates from the values of h. Then report a says that 4 remain, and report b says 6. Both are right, because they count different things. The spacing tests for rows 16, 48 and 112 leave 6. The same tests for all rows leave 4. Every one of them has φ(5) = 5, which is all the proof needs.
- **The cited preprint.** Report b looked up [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1), section 3.1, and found the table laws in the form used. Report a could not read the file, and derived the laws from two standard facts on Laver tables. I did not open the preprint.

## Points that stand

1. **Error, harmless: [the width-16 note](../results/delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md), section 1, line 30** (a1, b1). The note gives the orbit of h = (1,2,4,8) from 0 as 0, 1, 2, 8, 16. But h(2) = 4, and h(4) = 16 because h has four entries. The orbit is 0, 1, 2, 4, 16. The conclusion, that h survives three passes, is right. No later step uses the orbit. Repair: replace 8 by 4.
2. **Minor: section 2 of the width-16 note, line 79, and section 1 of [the trimming note](../results/delayed-deletion/laver-reversal-attempts/dd-trimming.md), line 49** (a2, b2). The conditions φ(0) = 0 and φ(m) = s conflict when the level m is 0. Repair: say that level 0 is impossible, because its only row may label only the identity, and h is not the identity.
3. **Minor: section 1 of the trimming note, line 45** (a3, b3). The 220-mask board at width 12 is given only through the program that generates it. The width-16 board is also printed, and has a second program. Repair: print the 220 masks with a short check. This is a wish for easier checking, not a missing step.

## Points judged mistaken

None.

## What I checked again

- **By hand:** the spacing obstruction at both widths; the proof that first deletions define φ; equation (1); the strict increase of φ; the forced values at both widths, for all levels at once; and the two exceptional answers at width 12. The proof never needs a label on the extra mask x. It needs only that the larger board answers the pair (x, b).
- **The wording of the conjecture** in [the note that states it](../results/delayed-deletion/laver-reversal-attempts/dd-versus-laver-tables.md), section 3. It speaks of complete boards of the same width that keep all old masks, so the counterexamples meet it.
- **By a separate script**, which treats masks as maps. The printed width-16 list has 469 masks, contains h and x, and is complete. The 11 steps in the table of challenges are legal. At width 12, a search through all 4,096 masks for each answer, with the two stated exceptions, gives 220 masks. That board is complete and contains x. The table laws held in the tests I made at levels 0 to 10. At levels 7 and 8 no φ fits h. At levels 9 and 10 every φ that passes the spacing tests for rows 16, 48 and 112 gives b(2) = 4 and b(3) = 5 for row 12.
- **The three programs under review** were run again. All pass.

## Not checked by anyone here

- Sections 2 to 5 of the trimming note: the positive theorem for trimmed answers and the lower bound 263. This verdict does not cover them.
- The survey through width nine in the note that states the conjecture. The counterexamples do not use it.
- The proof of the basic facts on Laver tables. Both readers took them as standard.
- Whether 12 is the least width at which the conjecture fails. The notes do not claim it.

## Status

The conjecture stays **refuted**, as the source reports, and the refuting argument stays **draft**. The protocol allows "checked by a second reader" only after the verdict "holds as written". Neither report gives that, because of point 1. The status is not lowered either: the false number lies outside the proof. The question whether DD implies the Laver period statement stays **open**. This result does not touch it.

The writer's side is asked for the repairs in [a ledger entry](../ledger/2026-12-31-claude-review-dd-enlargement-counterexample.md). After that, a reader looks again and the status may be raised. I added a note to [the DD page](../principles/dd.md). I changed no proof and no header.
