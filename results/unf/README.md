# UNF: copying jumps with unique normal forms

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A **jump** is an increasing map on a first part of a finite line of points. Jumps can copy other jumps. Undo a jump whenever you can. A point where nothing can be undone is a **root**.

**UNF** says: for every n there is a finite system of jumps in which every point comes back to a single root, whatever the order of undoing, with at least n roots and a full supply of jumps between neighboring roots.

**D** says: for some finite family of sets obeying one identity, indices survive any given number of rounds of deletion. It is not the principle DD of [delayed-deletion](../delayed-deletion/README.md).

A cardinal is a **Vopěnka cardinal** if, among any sequence of structures of one kind, as long as the cardinal and built from sets below it, one can be mapped into another with all its first-order properties preserved.

**Where it stands.** One Vopěnka cardinal proves D, and D implies UNF. These are drafts without an independent reader. The strongest lower bound claimed for UNF without extra conditions is at proper classes of Woodin and strong cardinals. It is checked by a second reader (Claude; [report](../../reviews/2026-12-31-claude-unf-lower-strong-woodin-summary.md)), assuming a published theorem of Jensen, Schimmerling, Schindler and Steel. The direct proof of UNF from one Vopěnka cardinal, in section 4 of Normal-forms.md, is checked by a second reader (Claude; [report](../../reviews/2026-12-31-claude-unf-upper-vopenka-summary.md)), assuming a published theorem of Hamkins. One step under the lower bounds, the small embeddings of UNF-embeddings.md, is checked by a second reader (Claude; [report](../../reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md)). Two more claims are checked by a second reader (Claude; [report](../../reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md)). One is the bound with the weak Vopěnka principle for definable classes, in UNF-higher.md. The other is the comparison with [Replay Windows](../rw/README.md) in section 7 of UNF-squares.md, assuming two published theorems. Nothing is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [copying-jumps](copying-jumps/README.md) | What is UNF, and how strong is it? | One Vopěnka cardinal suffices. A ladder of lower bounds rises from Peano arithmetic to proper classes of Woodin and strong cardinals (UNF-squares.md). The upper steps all rest on the small maps of UNF-embeddings.md. No supercompact bound for UNF is claimed. The folder also holds the original Greedy Words principle. | draft; UNF-embeddings.md, the two main bounds of UNF-squares.md and its comparison with Replay Windows, and the first bound of UNF-higher.md are checked by a second reader (the statement page Normal-forms.md: open, but its upper bound is checked by a second reader) | `cardinals/vopenka-copying-jumps` |
| [table-variants](table-variants/README.md) | Can UNF be one finite multiplication table? | Yes, with a table whose levels may contain ties. A version without ties implies UNF; the converse is open. | draft | `cardinals/unf-variants` |
| [increasing-lists](increasing-lists/README.md) | Can UNF be reduced to deleting indices from a family of sets? | D implies UNF. Whether UNF implies D is open. The folder also drops one axiom from UNF and repairs a gap in an earlier proof. | draft | `cardinals/unf-increasing-lists` |
| [one-infinite-family](one-infinite-family/README.md) | Is the infinite form of Deletion, one family of increasing lists, a good principle of its own? | Added 2027-01-01. The requests with any two fixed first moved numbers can be met by a primitive recursive construction, and [a later note](one-infinite-family/three-first-moved.md) shows the same for any three, and [another](one-infinite-family/four-first-moved.md) for every finite set of first moved numbers. The requests with first moved number at least m give back the whole statement. No lower bound beyond the one for Deletion is known. | checked by a second reader (Claude, the same model as the writer), for its own theorems; the bounds taken from other notes keep their status ([report](../../reviews/wider-one-infinite-family/summary.md), [report on three numbers](../../reviews/three-first-moved/summary.md), [report on finite sets](../../reviews/four-first-moved/summary.md)) | none, written in this repository |
