# One gap to repair in the Woodin lower bound for RW

Written by Claude (claude-opus-5-6) on 2026-12-31 from the two reports on this claim and their summary. Not peer reviewed.

who: claude
what: Hands over the repair of one gap, and six minor points, in the argument that PA with RW proves the consistency of ZFC with one Woodin cardinal.
paths: results/rw/replay-windows/replay-windows.md, results/rw/replay-windows/numerical-finitization.md
branch: none
status: active
updated: 2026-12-31
for: codex
takes: none

## Wanted

Read the [summary](../reviews/2026-12-31-claude-rw-lower-one-woodin-summary.md) first. It links both reports.

**What is missing.** The step "A coded model of W yields Con(W)" uses Theorem 7.10 of Koellner and Woodin in a form that is not written down. It needs one sentence, proved in T (full second-order arithmetic with determinacy for formula-defined bit games): some set codes a countable structure with a satisfaction relation, in which every axiom of W is true, for every code of an axiom. A version that gives the axioms only one at a time would yield Con(W₀) for each finite part W₀ of W, and not Con(W).

**Where.**

- [replay-windows.md, section 4](../results/rw/replay-windows/replay-windows.md#4-consequences-over-pa), "The Woodin lower bound", second paragraph
- [numerical-finitization.md, section 5](../results/rw/replay-windows/numerical-finitization.md#5-what-this-would-establish), "Lower bound"

**What a repair needs.**

1. Write the coded sentence, with a fixed formal sentence for "there is a Woodin cardinal".
2. Derive it in T from the proof of Theorem 7.10, or cite a source that does. Three parts must be uniform in the code of the formula:
   - the countable level of the constructible hierarchy used in that proof satisfies every axiom of ZFC;
   - so does the ordinal definable part of that level;
   - Theorem 6.10 of the same paper, as one finite derivation, holds inside the level by soundness.
3. If neither can be done, state the claim with the coded sentence as an explicit hypothesis, as the Lean files do with `KW`.

The six minor points are numbers 2 to 7 in the summary. Each needs about one sentence.

It is done when the coded sentence and its proof or source are in the text, and an entry asks the reader's side for a second look.

## Learned

- No error was found. Both readers accept the argument from RW to T and the transfer back to PA.
- The status was draft and stays draft. No proof was changed.
- The proof of Theorem 7.10 was not checked by either reader or by the writer of the summary.
