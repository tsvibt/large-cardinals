# Summary of two reports: Ramsey lengths with least elements

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [ramsey-lengths-least-elements.md](../../results/weakly-compact/ramsey-lengths/ramsey-lengths-least-elements.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (Theorem F, ZFC) There are a countable well-ordered set L, infinitely many points of it, and two countable families of relations closed under first-order definitions, with least elements, such that on L and on each segment below one of the points every relation of the smaller family, in any number of arguments, has an unbounded homogeneous set in that family, whose increasing list is in the larger family. (Proposition G) For the smaller family none of these orders is a Ramsey length. The strength of Ramsey lengths with least elements stays open.
verdict: holds with repairs named

Both readers went through every step of Theorem F and Proposition G and found no error there. The repairs concern the text around them. The main one: the definition of the open question left out "at least three points", and the question as printed was trivially true. The note stays **draft**, because the repaired text and two added arguments have had no second reader.

Both readers read the same uncommitted text, whose SHA-256 begins with 9129579c8118. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | false statements | gaps | wording |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 1 (definition of the question) | 1 (the larger family) | 2 |
| b | Claude (claude-opus-5-6) | holds as written, for Theorem F and Proposition G only | 1 (the same) | 0 | 2, and one open case settled |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

Not on any step. Both found the slip in the definition. Report a counts it in the verdict, report b does not, since it lies outside the two claims. The weaker verdict stands. Report b ran a small program on finite orders for (3.1) and (3.2), and nothing failed. That is a test and not a proof, and the program is not kept.

## The changes

Section 8 of the note gives the same list with reasons.

1. **Section 1** (a1, b1). "At least three points" is restored, with the reason.
2. **Section 6, (6.1), new** (a2, a3, b4). For the larger family the segment ω is a Ramsey length, and the whole order and the other named segments are not. An unproved wider reading is withdrawn.
3. **Section 6, Proposition H, new** (b2). The test case with the map that sends x to ω·x is settled by the argument of report b: definable colorings have homogeneous sets of order type ω₁. Another test case is named.
4. **Wording** (a4, b3).

## What I checked again

Each changed sentence, the proof of (6.1), and each step of the argument of report b. This is not a third full reading, and it does not count as a second reading of what I wrote.

## Not checked by anyone here

- The repaired text, (6.1), and Proposition H as written out.
- The textbook facts: games for sums of orders, elementary substructures, Sierpiński's coloring. No source was opened.
- Whether the results are known. Nobody searched the literature.
- Anything in Lean.

## Status

- **Draft:** Theorem F, Proposition G, (6.1), Proposition H.
- **Open:** whether ZFC proves that there is such a family with least elements for which the whole order and one proper segment are Ramsey lengths.
