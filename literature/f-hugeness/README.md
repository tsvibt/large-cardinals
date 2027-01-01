> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-hugeness-literature-review, commit 3a5bfc742c2e, path jobs/2026-12-27-f-hugeness-literature-review/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, 2 private links replaced by links to the imported notes, one sentence about access cut. Not peer reviewed.

# Full-domain triples and hugeness

[Read the literature review](F-hugeness-literature-review.md) · [Run the finite checks](verify.cpp) · [Project criteria](../../method/criteria.md)

## Summary

The review records the search as of 27 December 2026. Sections 1–3 give the statement, small example, reformulation using Van Name’s permutative systems and deduction from LT. Section 4 separates triple coverage from the whole initial-segment test in a finite example. Sections 5–6 compare Friedman’s consistency claims with the project’s proposed reflection bounds. The latter comparisons depend on the indicated proof drafts. The search leaves priority open.

The first open comparison in §7 is whether F implies the version requiring the canonical subalgebras of classical Laver tables over PA. Enlarging an algebra can destroy the needed property even when all marked triples survive. Another open question is how F compares with reflection for a single huge cardinal.

Two concurrent project notes cited by name in §6 are [F-almost-2-huge-upper.md](../../results/f/exact-structural-reflection/F-almost-2-huge-upper.md) and [F-almost-huge-with-extendibles.md](../../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md).

## Reproduce §4

The standalone source matches the appendix. Run from this directory with assertions enabled and roughly 1.5 GB of available memory.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o /tmp/f-hugeness-check
/tmp/f-hugeness-check
```

The three counts on each marks line are triple coverage in the ambient table, triple coverage in the bounded subalgebra, and full-domain coverage in the bounded subalgebra. The smaller generated subalgebras are checked separately. The recorded run produced

```text
17 B size 122337
4 marks: 30 30 29
5 marks: 0 0 0
28 labels, F four-sets 1
34 labels, F four-sets 0
23 B size 7829246
4 marks: 69 69 62
5 marks: 0 0 0
```

**Decision — Continue.** The known constructions realize the underlying patterns. The most promising priority question concerns uniform realization with the additional interval condition at a fixed degree of hugeness.
