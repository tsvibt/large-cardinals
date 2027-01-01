# Ord is Woodin, and weak forms of the Vopěnka principle

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: Ord is Woodin. Back to [the index](README.md).

## Definition

This is a statement about classes, in Gödel–Bernays class theory with global choice. **Ord is Woodin** says: for every class A there is a cardinal κ that is strong for A. That is, for every ordinal height there is an elementary embedding with critical point κ whose target contains all sets up to that height and agrees with A there.

**Semi-weak Vopěnka principle for classes.** The project's note takes this from Wilson, whose Theorem 1.6 identifies it with Ord is Woodin. This page does not restate it, because the project's sources do not.

## In terms of embeddings or reflection

It is the statement that the class of all ordinals behaves like a [Woodin](woodin.md) cardinal. If δ is a Woodin cardinal, the sets of rank below δ together with *all* subsets of V_δ form a model.

## Remarks

It implies a [strong](strong.md) cardinal above every bound. It does not give a Woodin cardinal in V. Consistency of this class theory is therefore a weaker claim than consistency of ZFC with one Woodin cardinal, as the note stresses.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **a proper class in V** (arbitrarily large ones): [Strong](strong.md). In the stated class theory test the singleton predicate {α}. A witness κ ≤ α would move α above the requested height, violating agreement. Thus κ > α and forgetting the predicate gives strength. Cited: [Wilson · Weak Vopěnka and Ord is Woodin](https://arxiv.org/pdf/1907.00284).

## Published sources

- Trevor Wilson, [*Weak Vopěnka and Ord is Woodin*](https://arxiv.org/pdf/1907.00284), 2019 (year of the arXiv number).

Project notes cited by the atlas for this entry: [Matrix copies](../results/rw/replay-windows/precursors/woodin-matrix-copies.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Boolean matrix copies](../principles/bm.md)** (BM). Claimed over Peano arithmetic to be *equivalent* to the consistency of this class theory. Status: draft, [How far can a graph copy its own Boolean matrices?](../results/rw/replay-windows/precursors/woodin-matrix-copies.md).
- **[Deletion](../principles/deletion.md)** (D). Its lower bound theory includes the scheme that Ord is Woodin and the weak Vopěnka principle for definable classes (draft, [Deletion, lower bound](../results/supercompact/increasing-lists-lower-bound/README.md)).
- **[Unique Normal Forms](../principles/unf.md)** (UNF). An earlier draft claims Π⁰₂ reflection for ZFC with the weak Vopěnka principle: [core model argument](../results/unf/copying-jumps/UNF-core.md).
