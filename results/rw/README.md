# Replay Windows

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

**Woodin cardinals** are the large cardinals that match the strength of determinacy: the claim that in certain infinite games one of the two players has a winning strategy. **Projective determinacy**, PD, is this claim for all games whose winning sets are definable over the real numbers.

**Replay Windows**, RW, is a finite game. For each k, is there a length at which one player can win, when the opponent may replay earlier decisions and every output is inspected on one shared schedule?

**Where it stands.** Two bounds. ZFC with infinitely many Woodin cardinals proves RW: this is checked by a second reader (Claude), assuming the published Martin–Steel theorem ([report](../../reviews/2026-12-31-claude-rw-upper-woodin-summary.md)). RW gives the consistency of ZFC with one Woodin cardinal: this is a draft. Two comparisons are also checked by a second reader (Claude) ([report](../../reviews/2026-12-31-claude-rw-below-laver-periods-summary.md)). Over Peano arithmetic, RW is equivalent to its form with registered questions. And RW lies strictly below the Laver period principle [LT](../../principles/lt.md), assuming a preprint of Hu that is not checked here, the Martin–Steel theorem, and the consistency of ZFC with infinitely many Woodin cardinals. A third comparison is about all fixed depths together, one axiom RW_d for each number d of whole-word moves. Over Peano arithmetic they prove the same statements of the form "for all, there exists" as second-order arithmetic with projective determinacy. This is checked by a second reader (Claude) too ([report](../../reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md)). The later folders restate RW in simpler ways. Three of these forms, Three Questions, Extremal Trees and Finite Pile, are equivalent to RW over Peano arithmetic: this is checked by a second reader (Claude) ([report](../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md)). So they too follow from infinitely many Woodin cardinals. This is checked by a second reader (Claude), assuming the Martin–Steel theorem ([report](../../reviews/2026-12-31-claude-three-questions-upper-woodin-summary.md)). Most of the others are claimed to be equivalent too (drafts). For common-squares only one direction is claimed.

**In Lean.** These theorems are Lean-checked as the source reports. They were not rebuilt at import.

- `ReplaySteel.RW_of_infinitely_many_Woodins`, in [ReplaySteel.lean](../../lean/replay-windows/steel/ReplaySteel.lean): RW from infinitely many Woodin cardinals, for the sets of Lean's mathematical library.
- `RW_of_PD`, in [Upper.lean](../../lean/replay-windows/Replay/Upper.lean): RW from PD.
- `replay_equiv`, in [Simulation.lean](../../lean/replay-windows/Replay/Simulation.lean): RW is equivalent to a game with registered questions.

The lower bound from RW to one Woodin cardinal is Lean-checked only with a theorem of Koellner and Woodin taken as an assumption. The [Lean guide](../../lean/replay-windows/README.md) says what is missing. The restatements below are not Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [replay-windows](replay-windows/README.md) | What is RW, and how strong is it? | The two bounds above, with an audit, a growth note and nine earlier attempts. Versions with one game, one answer bit or bounded memory are provable in ZFC. | draft; the upper bound, the registration form, the comparison with LT and the comparison of all fixed depths with projective determinacy are checked by a second reader, on the conditions above; the ZFC proof for one game is checked by a second reader, assuming Martin's Borel determinacy theorem ([report](../../reviews/2026-12-31-claude-s-zfc-proof-summary.md)) (one question in precursors: open) | `cardinals/lean-rw-binary-20261230-results` |
| [three-questions](three-questions/README.md) | Can RW be stated with fewer colors and simpler questions? | Yes: three colors and three levels, a coloring of binary matrices, or three yes or no questions. Hiding the published strategies did not work. Start with STATEMENTS.md. | draft; the equivalence of the three-questions form, and its direct proof from infinitely many Woodin cardinals, are checked by a second reader, the second assuming the Martin–Steel theorem | `cardinals/rw-three-colors` |
| [choose-scale-last](choose-scale-last/README.md) | Can the inspection scale be chosen at the end, for computable colorings of number tuples? | Yes, and it stays equivalent to RW. Scoring every tuple in the pile makes the statement false. | draft; the equivalence, and the refutation of the version that scores every tuple, are checked by a second reader ([report](../../reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md)) | `cardinals/rw-choose-scale-last` |
| [finite-pile](finite-pile/README.md) | Can the word "computable" be dropped? | Yes. One finite board size works for all colorings. Equivalent to RW. | draft; the equivalence is checked by a second reader | `cardinals/rw-finite-pile` |
| [conflicting-trees](conflicting-trees/README.md) | Can the game be removed altogether? | Yes: RW is equivalent to a statement on largest families of pairwise conflicting finite trees. With no bound on overlap the cover version fails. | draft; the equivalence of the main statement and the failure with no bound on overlap are checked by a second reader | `cardinals/rw-extremal-trees` |
| [common-squares](common-squares/notes/2026-12-31-squares.md) | Can one force binary squares with a common cut that the colors and the squares all agree on? | Several forms with two or three colors are compared. The main ones imply RW. Whether RW implies them is open. | draft | local working notes |

"Local working notes" are notes of the Codex sessions that were on no branch.
