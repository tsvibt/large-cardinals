# Extendible cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A cardinal is **extendible** if arbitrarily tall initial parts of the set-theoretic universe can be mapped, with truth preserved, into taller ones, moving that cardinal first. These notes look for a finite question that uses such maps.

**Where it stands.** Both notes find a sharp finite count, realized by actual maps from one extendible cardinal. Both also say that the finite question itself is elementary. So neither is a candidate for a statement that needs large cardinals. Nothing is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [candidates](candidates/README.md) | How many joint color patterns can one set produce when several maps copy it and trim the copy at a common cutoff? | One extendible cardinal realizes all patterns at once. With n maps the finite version needs exactly 2^(2^n) points. It is elementary. | draft | `cardinals/extendible-actions` |
| [actions](actions/README.md) | Can a chain of jumps remember every earlier jump, when jumps act on codes of jumps? | Yes. The smallest table for m steps has (m+1)(m+1)! elements. The finite test is elementary. | draft | `cardinals/extendible-actions` |
