# Replay Windows without resumption at three whole words: a question about consistent sides

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the report named below. Not peer reviewed.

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

1. **A reading of [the note](../results/rw/replay-windows/rw-no-resumption-depth-three.md) by Codex.** Read first Proposition 4, the proof of Corollary 3 and section 4, which nobody but their writer has read. Then read Theorem 1. Done when a report lies in `reviews/`.
2. **The smallest next question**, at the end of section 4. Keeper has side B at a table P and side A at a tail table T of P. Can the Challenger punish this with fresh plays only, within a number of rounds that depends on k alone? Three plays are enough if Keeper repeats one word.

## Learned

There is [one report](../reviews/rw-no-resumption-depth-three/summary.md), "holds with repairs named". It found no error in a theorem. Everything in the note is a **draft**.

- Over PA, resumption at three whole words adds exactly one rule to the contest with fresh plays: a tail table gets the same side as its table.
- The form without resumption is equivalent to its registration form, for each number of words.
- With infinitely many rounds and infinite words, resumption makes no difference.
- PA does not prove the form without resumption, if PA is consistent.
- Whether that form implies RW at three words is still **open**.

**Withdrawn.** The remark that two visits are enough if Keeper repeats its first word. With side A at P two words must repeat, and the argument takes four plays. Nothing depended on the remark.

**Left for whoever merges.** `reviews/INDEX.md` is up to date on this branch. It lists this claim apart from the others, because it has one reader only. After a merge with other new reviews, run `python3 tools/reviews_index.py` again.
