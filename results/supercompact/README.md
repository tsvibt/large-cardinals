# Supercompact cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A cardinal is **supercompact** if, for every length, it is the first ordinal moved by a truth-preserving map of the universe into an inner model that contains all sequences of its own elements of that length. In practice it makes choices on overlapping samples agree.

A cardinal is **subtle** if every list of sets A(a), each a subset of its index a, agrees somewhere inside each closed unbounded set: for some a < b in that set, A(a) is the part of A(b) below a. The n-subtle cardinals extend this to longer tuples. They lie far below supercompact cardinals, and Harvey Friedman's published finite principles sit at their level.

**Where it stands.** The first four folders end with a negative verdict: the finite statements need far less than a supercompact cardinal, or nothing beyond arithmetic. The last folder, of 31 December, claims a lower bound at supercompact strength for the principle D. That claim rests on earlier drafts. Assuming them, it is checked by a second reader (Claude; [report](../../reviews/2026-12-31-claude-deletion-lower-supercompact-summary.md)). Nothing is Lean-checked.

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [finite-operations](finite-operations/README.md) | Is there a finite operation that forces choices on overlapping samples to agree? | None found that is both new and in need of supercompactness. Exact infinite tests and several weaker finite statements are kept. Its README overrides advice in the older notes. | draft (matching-histories.md: open; archive/two-jumps-precursor.md: retracted) | `cardinals/supercompactness` |
| [star-histories](star-histories/README.md) | On a board where words are matched greedily, can all equally large selections of marks have the same history? | Yes in the strict case, by a finite construction within Peano arithmetic. The strict case is retired. The general case is open. | draft | `cardinals/star-histories` |
| [two-history-copying](two-history-copying/README.md) | Do two different measures agree on what a copied graph remembers? | Not always: from one supercompact, a model is built where two words come in the unexpected order. The finite delay problem is elementary. | draft | `cardinals/two-history-copying` |
| [exact-and-cover](exact-and-cover/README.md) | Do two finite principles, Exact and Cover, capture supercompact and strongly compact cardinals? | No for the main family. One (n+1)-subtle cardinal is enough for order n. Start with Strength.md and Weaker-bounds.md; some older upper bounds in the folder are superseded. | draft; the main upper bounds in Strength.md are checked by a second reader (Claude; [report](../../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md)), assuming published theorems; so is the upper bound for the common-source versions ([report](../../reviews/2026-12-31-claude-cs-erdos-upper-summary.md)); so are the upper bounds for Team Prices from finite degrees of compactness ([report](../../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md)); so are the upper bounds for Blocks of copying jumps, the one from a Vopěnka cardinal assuming a published theorem ([report](../../reviews/2026-12-31-claude-bj-upper-vopenka-summary.md)) | `cardinals/rank-exact-cover` |
| [increasing-lists-lower-bound](increasing-lists-lower-bound/README.md) | How strong is D, the finite principle on deleting from increasing lists? | Claimed: D gives the truth of all simple (for all, there is) number statements proved by ZFC with at least d supercompact cardinals, for each fixed d. It rests on two earlier draft folders under [unf](../unf/README.md). | draft; the lower bound is checked by a second reader, assuming earlier drafts | `cardinals/deletion-supercompact` |
