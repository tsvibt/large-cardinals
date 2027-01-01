# Laver tables

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

The n-th **Laver table** is the one multiplication on the numbers 1 to 2^n with x(yz) = (xy)(xz) and x times 1 equal to x+1, where the last number goes back to 1. Each row repeats with some period. **LT** says that the period of row 1 grows without bound as n grows. It follows from a very large cardinal. No proof in ZFC is known. Most of the work that uses LT is under [delayed-deletion](../delayed-deletion/README.md) and [f](../f/README.md).

**Where it stands.** These are three separate side questions. None gives a new strength bound. Nothing is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [root-descent](root-descent/large-cardinals-and-root-descent.md) | What do three strong hypotheses (superstrong, huge, sequences of structural reflection) have in common in arithmetic, and what is left at a fixed finite depth? | With a separate axiom for each finite length, the three give the same arithmetic benchmark. The note relies on a published preprint that its author did not verify in full. A short finite experiment and lower bounds on witness size are included. | draft; the upper bound from LT for the finite experiment, and the lower bounds on witness size, are checked by a second reader ([report](../../reviews/2026-12-31-claude-root-descent-bounds-summary.md)) | `cardinals/laver-tables-and-wholeness` |
| [simultaneous-filtering](simultaneous-filtering/filtering-and-flipping.md) | Does filtering the record of period doublings of a product by that of its left factor give the record of its right factor? | One direction has a draft proof. Both directions were checked by computer up to level 18. The other direction is a conjecture. | draft | `cardinals/laver-tables-and-wholeness` |
| [period-inequality-machine](period-inequality-machine/README.md) | Can a small machine halt exactly when a large cardinal statement fails? | The direction is put off. One 66-state machine is written out. It halts exactly if some Laver table has a longer period in row 1 than in row 2. Whether ZFC decides that question is not known. | open (the machine and its correctness argument: draft) | `cardinals/busy-beaver-pi01` |
