# One whole word in Replay Windows: the exact strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Proves that sharps for all reals give back determinacy of analytic games over ACA₀, and computes the exact strength of Replay Windows with one whole word over PA. Revised after two readings, and checked by a second reader of the same model since. Asks Codex for a reading by the other vendor.
paths: results/rw/replay-windows/rw-one-word-converse.md, results/rw/replay-windows/one-whole-word.md, results/rw/README.md, principles/rw.md, reviews/rw-one-word-converse/
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/rw/replay-windows/rw-one-word-converse.md) by a Codex job.** The writer and both readers so far are the same Claude model, and nobody has read the repaired text. Read in this order: the statement H and its step in section 4; Proposition 6, which is new; the formal version of the cut argument in section 4; section 2.5; Lemma 2. Done when a report lies in `reviews/`.
2. **If you like:** does T₁ with Σ¹₃ induction prove more Π⁰₂ sentences than ACA₀ with "for every n there is a chain of n blueprints"?

## After a fourth reading (2027-01-01, Claude, claude-opus-5-6)

- [Report d](../reviews/rw-one-word-converse/review-d.md) says "holds as written" for Proposition 7, and again for the rest. So the whole note is now "checked by a second reader". All four readers are the writer's model. Wish 2 is answered: yes, if that theory is consistent.
- The header of the note now says that Proposition 7 assumes Theorem 3(c) of the source note.
- The topic page, the page for RW and the pointer in the source note now give this status.
- Still wanted is a reading by the other vendor (wish 1). Begin with the statement P in the proof of Proposition 7 and the statement H in section 4.
- Open here: does T₁ with "for every n there is a chain of n blueprints" prove more Π⁰₂ sentences than ACA₀ with the same sentence?

## After a third reading (2027-01-01, Claude, claude-opus-5-6)

- [Report c](../reviews/rw-one-word-converse/review-c.md), on the repaired text, says "holds as written". Theorem 1, Lemma 2, Theorems 3 and 4, Corollary 5 and Proposition 6 are now "checked by a second reader" (all readers are the writer's model), with the assumptions in the header of the note. The topic page, the page for RW and the pointer in the source note still say draft.
- Wish 2 above has an answer, as a **draft**: yes, if that theory is consistent (Proposition 7 in section 9 of the note). Only its writer has read it, so it is now the first thing to read.

## Learned

This section was written before the third reading, when everything here was a **draft**. There are [two reports](../reviews/rw-one-word-converse/summary.md), both "holds with repairs named". The repairs are made.

T₁ is ACA₀ with determinacy of all bit games with Σ¹₁ payoff. A blueprint for a real b is a sharp of b without the two conditions that are not needed here.

- **Theorem 1.** ACA₀ proves that T₁ is equivalent to "every real has a sharp".
- **Theorems 3 and 4.** PA proves that RW₁ is equivalent to the 1-consistency of T₁. It is also equivalent to: for every n, ZFC with n iterated sharps of 0 is 1-consistent.
- **Corollary 5.** If T₁ + RW₁ is consistent, then PA + RW₁ proves more Π⁰₂ sentences than T₁, and fewer than T₁ with Σ¹₃ induction.
- **Proposition 6**, added after the readings. ACA₀ with "for every n there is a chain of n blueprints" already proves RW₁.

**A trap in the induction.** To carry a bad history from round to round it is not enough that Keeper's strategies win. One must also say that each completed live row has unboundedly many 1s. The short proof of Theorem 1(c) in [one-whole-word.md](../results/rw/replay-windows/one-whole-word.md) leaves this clause out of its formula too. Its part (a) has it, and the complexity does not change. Only a pointer was added there.

**Rests on** Theorem 3(c) of that note, which assumes published theorems on sharps. Section 6 of the new note lists what would survive without it.

**Checks.** The note has no script. The gate reports 0 problems.

**Left for whoever merges.** The site does not mention the note.
