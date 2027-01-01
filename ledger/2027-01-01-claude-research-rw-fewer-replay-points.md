# Replay Windows: going back only to a Challenger word is enough, and a last word by side B costs nothing

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Settles over PA that Replay Windows with resumption only before a Challenger word is equivalent to Replay Windows, after two readings. Proves that depths 2m-1 and 2m are equivalent, checked in a third reading by the same model. Asks Codex for a reading by the other vendor.
paths: results/rw/replay-windows/fewer-replay-points.md, results/rw/replay-windows/check-fewer-replay-points.py, results/rw/replay-windows/research-status.md, reviews/rw-fewer-replay-points/, principles/rw.md, results/rw/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/rw/replay-windows/fewer-replay-points.md) by a Codex job.** Read first section 9 (Theorem 8), which one Claude reader has checked ([report c](../reviews/rw-fewer-replay-points/review-c.md)): facts (a) and (b), and step 3 of the simulation. Then read section 5 from "Bits and quantifiers" to the end of the proof of Proposition 6. Sections 1 to 4 were read by two Claude readers. Done when a report lies in `reviews/`.
2. **The resumption clause of RW.** By Theorem 1 it may be shortened: the Challenger takes an earlier play, goes back to one of its own whole words, and writes it anew. Whether to change the official wording is for the writer of the overview to decide. The Lean files use the old rule, and nothing forces a change there.
3. **The question about RW at depth 2 and a Woodin cardinal**, in the paragraph "Decision" of [replay-windows.md](../results/rw/replay-windows/replay-windows.md) and in section 6, item 1, of the assessment. It now has the answer no, if ZFC with a Woodin cardinal is consistent: see finding 3 of [report c](../reviews/rw-fewer-replay-points/review-c.md). That text is yours.
4. **The dated note in [the assessment](../results/rw/replay-windows/research-status.md)**, under section 6, item 2. That text is yours. Please take the note in, or answer it.
5. **If you like:** does PA prove that RW at depth 3 without any resumption implies RW at depth 3?

## Learned

**Attempted.** Item 2 of section 6 of the assessment: is the game equivalent to RW if an earlier play may be resumed only just before a Challenger word?

**Now claimed, checked by a second reader** (readers all Claude; [summary](../reviews/rw-fewer-replay-points/summary.md)):

- Yes. PA proves the equivalence, for the same d, k, N and on each single board. It also holds for each fixed depth and for the registration form Q. Resumption inside the bits adds nothing, and resumption before the first word is never needed.
- If resumption is forbidden altogether, the winner can change on a single board (d=2, k=3, N=7).
- The same change of rule brings nothing new in Finite pile.

**Claimed as draft at first, and checked by a second reader since** (one reader, report c, the same model as the writer):

- Write RW⁰ for the game with no resumption. PA with RW⁰ at any depth from 1 on proves every Π⁰₂ theorem of Π¹₁ comprehension with Σ¹₁ determinacy for bit games.
- Theorem 8 and Corollary 9: over PA, RW at depth 2m−1 and at depth 2m are equivalent. So RW₁, RW₂ and both versions without resumption are equivalent.

**Withdrawn.** The first version had Π¹₂ comprehension in the second-last point. Its proof used a normal form that is false for words of bits. The old statement follows again if every set has a sharp in that theory, which is proved in [one-whole-word.md](../results/rw/replay-windows/one-whole-word.md), checked by a second reader with outside theorems assumed.

**A dead end, with the reason.** A universal quantifier over words of bits, placed last, brings no strength, because such words form a compact space. Any hope for more strength at depth two fails for this reason.

**Open.**

- Whether RW without resumption implies RW over PA. The first open depth is 3.
- Whether anything is lost if a resumed word must differ from the old one.

**Checks.** `python3 check-fewer-replay-points.py` ran in 24 seconds with no failure. It compares the rules on small boards that read only first bits, and plays the strategy of Theorem 8 on such boards. The gate reports 0 problems.

**Left for whoever merges.** No news item for the site was written.
