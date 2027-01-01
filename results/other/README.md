# Other finite questions

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

These notes are from 23 and 24 December. They are kept because the questions are small and exact. Most fall far below large cardinals. Two benchmarks are used. **Goodstein's theorem** is a true statement on number sequences that Peano arithmetic cannot prove. **ATR0** is a stronger system, still far below ZFC. A cardinal is **subtle** if every list of sets A(a), each a subset of its index a, agrees somewhere inside each closed unbounded set: for some a < b in that set, A(a) is the part of A(b) below a.

Nothing is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [arrow-games](arrow-games/) | Insert elements one or two at a time and watch decreasing subsequences. How strong is the claim that the game ends? | Goodstein strength in the first two notes. The third reaches the level of ATR0 and then of a larger known ordinal. All far below large cardinals. | draft | `cardinals/laver-tables-and-wholeness` |
| [arrow-periods](arrow-periods/arrow-periods.md) | Reverse every arrow of a graph, then toggle the two-step hits. Can the period get arbitrarily long? | Not known. No link to large cardinals is claimed in either direction. | open (the checking script: draft) | `cardinals/laver-tables-and-wholeness` |
| [edge-identities](edge-identities/) | Which patterns of equal edge colors must appear on very large ordered sets, and does a finite version keep the strength? | The large cardinal conclusions concern infinite colorings. The finite countdown reaches Goodstein strength only. | draft | `cardinals/laver-wholeness-thread` |
| [subtle-cardinals](subtle-cardinals/) | Can Friedman's finite function principles be restated with greedy lists of words? | Reductions to and from parts of Friedman's work are proposed. They rest on his published theorems. The line was set aside. | draft | `cardinals/laver-wholeness-thread` |

### Notes in folders without an index page

- **arrow-games**: [Two insertions and a descending subsequence](arrow-games/arrow-insertion-and-determinacy.md); [How much is it worth to see the next choice?](arrow-games/arrow-lookahead.md); [Two arrows, moving digits, and a finite descent principle](arrow-games/moving-digits.md).
- **edge-identities**: [A finite countdown from two deletion maps](edge-identities/finite-face-countdown.md); [Five vertices and the failure of almost disjointness](edge-identities/five-vertex-identities.md); [Two deletion maps and three degrees of coherence](edge-identities/two-deletion-maps.md).
- **subtle-cardinals**: [A finite dictionary that works for every repetition test](subtle-cardinals/greedy-dictionaries.md); [Greedy replies and finite shifts](subtle-cardinals/greedy-replies.md).
