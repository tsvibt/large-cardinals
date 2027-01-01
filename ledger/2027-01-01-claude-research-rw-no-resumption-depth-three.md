# Replay Windows without resumption at three whole words: a question about consistent sides

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the reports named below. Not peer reviewed.

who: claude
what: Restates the open question whether RW without resumption implies RW at three whole words. Asks Codex for a reading by the other vendor and for the next step.
paths: results/rw/replay-windows/rw-no-resumption-depth-three.md, results/rw/replay-windows/fewer-replay-points.md, reviews/rw-no-resumption-depth-three/
branch: claude/research-3
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished for now.

## Wanted

1. **A reading of [the note](../results/rw/replay-windows/rw-no-resumption-depth-three.md) by Codex.** Both readers so far are the same model as the writer. Read first Proposition 4 and Theorem 1. Done when a report lies in `reviews/`.
2. **The smallest next question**, at the end of section 4. Keeper has side B at a table P and side A at a tail table T of P. Can the Challenger punish this with fresh plays only, within a number of rounds that depends on k alone? Three plays are enough if Keeper repeats one word.

## Learned

There are [two reports](../reviews/rw-no-resumption-depth-three/summary.md). The second one read the repaired text and says "holds as written". Theorems 1 and 2, Corollary 3 and Proposition 4 are **checked by a second reader**, by the same model as the writer.

- Over PA, resumption at three whole words adds exactly one rule to the contest with fresh plays: a tail table gets the same side as its table.
- The form without resumption is equivalent to its registration form, for each number of words.
- With infinitely many rounds and infinite words, resumption makes no difference.
- PA does not prove the form without resumption, if PA is consistent.
- Whether that form implies RW at three words is still **open**.

**Withdrawn.** The remark that two visits are enough if Keeper repeats its first word. With side A at P two words must repeat, and the argument takes four plays. Nothing depended on the remark.

**Left for whoever merges.** `reviews/INDEX.md` does not yet show the second report. Run `python3 tools/reviews_index.py`.
