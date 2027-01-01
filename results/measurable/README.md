# Measurable cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A cardinal is **measurable** if its subsets can be split into large and small ones in a very complete and consistent way. Such a split is a **measure**. Measures on one cardinal can be ranked by the **Mitchell order**, which says when one measure is visible in the model built from another.

**Arithmetic reflection** for a theory T means: every halting claim about a computer program that T proves is true. It is the usual yardstick in this project.

**Where it stands.** Several finite principles are claimed to match ZFC with one or with finitely many measurable cardinals. The bounds for the one-board game Leftmost Paths are checked by a second reader (Claude), assuming parts of an earlier draft and published theorems of Martin ([report](../../reviews/2026-12-31-claude-lp-measurable-bounds-summary.md)). The same holds for the equivalence of the arrows with a fixed level and this game, and for the bounds that follow ([report](../../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md)). The upper bound for the full arrow question, and the variant with the fourth mark, are in [another folder](../woodin/partial-swaps/singular.md) and are checked by a second reader under stated conditions ([report](../../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md)). All other claims are drafts. The newest line is arrows, which rests on grid-and-path-windows. Nothing is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

### Newer line, 26 to 30 December

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [sampling-orders](sampling-orders/README.md) | Sample n increasing points with a chain of measures. In how many orders can the points be exposed without changing any yes or no answer? | A full description and a count. Finite orders alone reproduce the calculation, so its author expects no independence. | draft | `cardinals/measurable-candidates` |
| [grid-and-path-windows](grid-and-path-windows/README.md) | In a finite game whose bids sit in a square grid, does one extra entry after the grid add strength? | Claimed: the version with the extra entry gives arithmetic reflection for ZFC with a measurable cardinal, and that gives the version without it. A one-board game does the same step by step for d measurables. Two other ideas (superstrong, Vopěnka cubes) are kept as dead ends. | draft; the bounds for the one-board game are checked by a second reader | `cardinals/measurable-grid-and-path-windows` |
| [arrows](arrows/README.md) | Can the one-board principle be stated without a game? | Yes, as a question on large families of small conflicting arrow diagrams. The strength is taken over from the previous folder. Choosing all arrows from one row fails. Start with Arrows.md. | draft; the equivalence for each fixed level is checked by a second reader ([report](../../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md)) | `cardinals/measurable-prefixes` |
| [overlapping-covers](overlapping-covers/notes/2026-12-30-arrows.md) | Can the largest family in the arrows principle be replaced by a cover in which diagrams may overlap? | Yes, if each assignment extends at most m diagrams. It fails if the overlap is not bounded, or if the family may be one diagram short. | draft; the two failures are checked by a second reader | local working notes |
| [jonsson-subalgebras](jonsson-subalgebras/README.md) | A Jónsson cardinal gives closed parts that omit a value and are as large as the whole. Is there a finite question that keeps this? | Added 2027-01-01. Two short statements about a scored board with a shifted copy inside follow from a Jónsson cardinal. They need much less: finite subtlety is enough, and both imply the statement of Friedman's Lemma 5.3. So they say nothing near Jónsson or Rowbottom cardinals. | checked by a second reader (Claude, the same model as the writer) for the theorems; that the statements imply the consistency of finite subtlety is a draft ([summary](../../reviews/jonsson-subalgebras/summary.md)) | none, written in this repository |

### First attempts, 23 and 24 December

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [delay-tests](delay-tests/) | How long must a sampled point go on agreeing with later questions? | Claimed: agreement through its own round matches ZFC. One more round matches ZFC with a measurable cardinal. Five notes give successively simpler tests. | draft | `cardinals/laver-wholeness-thread` |
| [copying](copying/) | Can a row copied from a column serve as the limit for the next copy? | Claimed: allowing more parameters moves the strength from ZFC, to one measurable, to a separate axiom for each finite Mitchell order. | draft | `cardinals/laver-wholeness-thread` |
| [first-matches](first-matches/) | Can the copying rule be replaced by taking the first vertex that matches? | Claimed: this matches ZFC with a separate axiom for each finite Mitchell order. One step, its uniform proof inside arithmetic, is named as the main thing to verify. Without the demand that full matches exist, ZFC alone suffices. | draft | `cardinals/laver-wholeness-thread` |
| [commuting-matrices](commuting-matrices/commuting-matrices.md) | When must two sampling operations give the same bit in either order? | For each fixed graph of demands, the claimed strength is one less measurable cardinal than the number of colors the graph needs. | draft | `cardinals/laver-wholeness-thread` |
| [interacting-measures](interacting-measures/) | What can a finite test see of several measures acting on each other? | Too little. Predecessor tests have small witnesses. The countdowns reach known ordinals far below large cardinals. | draft | `cardinals/laver-wholeness-thread` |

"Local working notes" are notes of the Codex sessions that were on no branch.

### Notes in folders without an index page

- **copying**: [Copying a row and reusing its copy](copying/measure-copying.md); [Two positions on a path](copying/unique-path-copying.md).
- **delay-tests**: [How late may a test arrive?](delay-tests/finite-ultrafilter-tests.md); [First witnesses in an ordered graph](delay-tests/first-witness.md); [A graph test without named tables](delay-tests/graph-colors.md); [One more round of questions](delay-tests/one-round-reflection-proof.md); [Pair colors and one extra round](delay-tests/pair-refinement.md).
- **first-matches**: [First matches](first-matches/first-matches.md); [First matches and finite Mitchell order](first-matches/mitchell-order-research.md).
- **interacting-measures**: [What a finite test of interacting normal measures can see](interacting-measures/measure-branching.md); [Coherent measures, collapsing functions and a forest countdown](interacting-measures/measure-collapse-forests.md); [From coherent measures to a finite forest countdown](interacting-measures/measure-forest-countdown.md); [A parameter that survives descent through normal measures](interacting-measures/measure-selector-equality.md).
