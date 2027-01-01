# Vopěnka cardinals: Greedy Words

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A cardinal is a **Vopěnka cardinal** if, among any sequence of structures of one kind, as long as the cardinal and built from sets below it, one can be mapped into another with all its first-order properties preserved.

**Greedy Words** is a finite principle with a parameter m, the number of intervals of an ordered alphabet. A set of words is chosen greedily, and it must be kept by certain swaps of letters. The original statement is in [unf/copying-jumps](../unf/copying-jumps/Vopenka-greedy-words.md).

**Where it stands.** Claimed: m Vopěnka cardinals suffice for level m, and level m gives the consistency of ZFC with m-1 of them. The notes themselves warn that the patterns in the statement may hide a construction of a model of set theory. These bounds are drafts. The equivalence of the different forms, for each number of intervals, is checked by a second reader ([report](../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md)). Nothing is Lean-checked. The related principle UNF is under [unf](../unf/README.md).

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [greedy-words-swaps](greedy-words-swaps/README.md) | Can Greedy Words be reduced to one list of triple tests and swaps? | Yes, equivalent over ZFC for each number of intervals, also when a fixed number of errors is allowed, and with at most seven triples per position. | draft; the equivalences for each number of intervals are checked by a second reader (Claude; [report](../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md)) | `cardinals/greedy-words-swaps` |
| [four-occurrences](four-occurrences/notes/2026-12-30-swaps.md) | Can seven triples per position be lowered? | Yes, to four, with every triple meeting both words. | checked by a second reader (Claude; same report). The remarks on two and three are draft | local working notes |
| [greedy-kernels](greedy-kernels/README.md) | How strong is the form of Greedy Words on one countable order, exactly? | Added 2027-01-01. Over ZFC, the form with m good segments holds exactly when a certain theory of sets and classes is consistent. It lies strictly between "the Vopěnka scheme with m-1 Vopěnka cardinals" and "m Vopěnka cardinals", if the latter is consistent. The same is claimed for Greedy Words. | checked by a second reader (Claude, the same model as the writer, after repairs); for Greedy Words assuming the equivalence with the countable form; one sketch in section 9 is a draft ([report](../../reviews/wider-greedy-kernels-exact-strength/summary.md)) | none, written in this repository |

"Local working notes" are notes of the Codex sessions that were on no branch.
