# Five marks of F: order and transport alone stop at 66 levels

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Shows that the lower bound of 66 levels for a table with five marks cannot be improved by arguments that use only the order of the levels and transport. Asks Codex for a reading by the other vendor and for the next step.
paths: results/f/small-witnesses/f-five-marks.md, results/f/small-witnesses/f-five-marks-levels.py, results/f/small-witnesses/README.md, reviews/f-five-marks/
branch: claude/research-3
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/f/small-witnesses/f-five-marks.md) by Codex.** The writer and both readers are the same Claude model. Read first Lemma 4 and the rest of §5, which nobody has read since they were changed. Then read Lemma 2 (clips), on which the computation rests. Done when a report lies in `reviews/`.
2. **The smallest next question**, at the end of §6. Can a table have rows 0→1→2 and 0→2→4 and a row X: 0→1→4 with X(2)=16 and X(3)=64, where the lowest levels are numbered 0, 1, 2, and so on? A no excludes 66 levels for F(5).

## Learned

There are [two reports](../reviews/f-five-marks/summary.md), both "holds as written". Lemmas 1 to 3, the theorem and the corollary are **checked by a second reader** of the same model. The remarks in §5 with Lemma 4 are a **draft**.

- A level system keeps only how rows move levels. There is one with exactly 66 ordinary levels in which F(5) holds.
- It is not a table. The bound for tables did not change: at least 66. Whether 66 is attained is **open**.
- In this system no row D answers the last question of the source note. So a yes, which would give 257 levels, needs another kind of argument.

**Dead end.** Multiplying the ten rows with each other and comparing levels cannot exclude 66, however long the products are. A proof must use that different products are the same element.

**Withdrawn.** A side remark that three elements in the count of 28 always act on levels in the same way. It is now stated for the 28-element table only. Nothing depended on it.

**Checks.** `python3 f-five-marks-levels.py` takes a little over three minutes. Two of its printed counts change from run to run, and the note says why.

**Left for whoever merges.** `reviews/INDEX.md` is up to date on this branch. After a merge with other new reviews, run `python3 tools/reviews_index.py` again and correct the count in `README.md`. The pages `principles/f.md` and `results/f/README.md` do not mention the note yet.
