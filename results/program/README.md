# Overviews and comparisons

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

These texts look across the whole project: what was tried, which principles looked best, and how large cardinal notions compare. They restate claims from other folders and do not check them. Newer texts override older ones. For a first look, read three-finite-principles.

Nothing in this topic is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

### Overviews of the principles

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [three-finite-principles](three-finite-principles/README.md) | Which three principles are most worth showing? | D (deletion from increasing lists), F (full-domain triples) and Conflicting Trees, each with its definition, claimed bounds and earlier work. The author read the linked reports and did not audit the longer proofs. | draft | `cardinals/three-finite-principles` |
| [finite-principles-shortlist](finite-principles-shortlist/README.md) | How do five candidates compare, by target cardinal? | A ranking: Conflicting Trees, F, UNF, the arrow family and Greedy Words. Written shortly before three-finite-principles, which changes the first choices. | draft; the fixed-level bounds in section 4 are checked by a second reader ([report](../../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md)) | `cardinals/finite-principles-shortlist` |
| [quantifier-tradeoffs](quantifier-tradeoffs/README.md) | What does a statement gain in simplicity if more quantifiers are allowed? | Equivalent forms of F and of Replay Windows, looser forms of Exact and Cover, and an infinite jump system. Fixing all offers of Replay Windows in advance fails. A gap in Jumps.md is repaired in [unf/increasing-lists](../unf/increasing-lists/upper.md). The upper argument for JI is written out again with that repair in [a later note](quantifier-tradeoffs/Jumps-short-domains.md), checked by a second reader, assuming a published theorem of Hamkins. | draft; the form of F with one row per quadruple is checked by a second reader ([report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)); so is the equivalence of the form of Replay Windows ([report](../../reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md)) | `cardinals/quantifiers-and-simple-matrices` |
| [questions-by-cardinal](questions-by-cardinal/README.md) | For eleven cardinal notions, is there a finite statement of matching strength? | A list of questions and experiments. It claims no complete literature search. | open | `cardinals/program-questions` |
| [wider-scope-candidates.md](wider-scope-candidates.md) | Which ideas that were put aside does the wider scope of 1 January 2027 let in? | 22 candidates with their class, kind and old reason: ten admitted, seven possible, five not. Written by Claude on 2027-01-01; not an imported file. | draft | none |
| [early-guides](early-guides/) | What was the state of the work on 24 and 25 December? | Three guides and a log of script runs. The log records one script that fails on its own example. cardinals-summary.md is the fullest map of the early work. | draft | `cardinals/laver-tables-and-wholeness`, `cardinals/laver-wholeness-thread`, `cardinals/research-guide-and-manifest` |

### Comparing large cardinal notions

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [consistency-strength-gaps](consistency-strength-gaps/RESEARCH.md) | What does a gap in consistency strength prove? | Proof sketches: how one theory can sit strictly above another, and a chain of axioms from one inaccessible cardinal to a Mahlo cardinal. | draft | `cardinals/consistency-strength-gaps` |
| [implications](implications/) | Which large cardinal notions imply which, and where are the witnesses found? | A table of implications, and a note that one extendible cardinal gives a proper class of Woodin cardinals. Arguments are on paper, with literature cited. | draft | local working notes |
| [hierarchy](hierarchy/) | How do the notions sit relative to each other? | An early chart, as an image. Its arrows were not rechecked at import. | draft | `cardinals/laver-wholeness-thread` |

"Local working notes" are notes of the Codex sessions that were on no branch.

### Notes in folders without an index page

- **early-guides**: [Reproduction notes](early-guides/CHECKS.md); [Large cardinals and finite principles](early-guides/START-HERE-large-cardinals-and-finite-principles.md); [How much large-cardinal strength survives in a finite operation?](early-guides/cardinals-summary.md); [Laver tables and large cardinals · Research program](early-guides/laver-large-cardinal-research.md).
- **implications**: [What one extendible gives in V](implications/2026-12-30-extendible-arrows.md); [What follows from what in the large cardinal atlas](implications/2026-12-30-implications.md).
