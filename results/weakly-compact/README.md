# Weakly compact cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

An uncountable cardinal is **weakly compact** if every coloring of its pairs with two colors has a set of full size in which all pairs get the same color. Ramsey's theorem is the finite relative of this property.

**Where it stands.** Two exploratory notes of 30 December. One finite version is provable in Peano arithmetic. In the other, a new freedom turns out to buy almost nothing. Nothing is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [prefix-agreement](prefix-agreement/notes/2026-12-30-weakcompact.md) | How many binary words of growing length force k of them in which each selected word fixes how the later ones begin? | The infinite version matches weak compactness. The finite one is provable in Peano arithmetic, with very fast growing thresholds: 1, 2, 4, 22 for k = 1 to 4. | draft | local working notes |
| [pair-tests](pair-tests/notes/2026-12-30-pair-tests.md) | Does it help if a pair of points chooses how many points to color at a time? | Hardly: for even sizes this freedom gains at most two points. | draft | local working notes |

"Local working notes" are notes of the Codex sessions that were on no branch.
