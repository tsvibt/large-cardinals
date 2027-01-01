# All finite degrees of hugeness (a scheme)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: All finite n-huge, ∀ n ≥ 1, ∃ n-huge. Back to [the index](README.md).

## Definition

**The scheme, T_H.** Add to ZFC one axiom H(n) for each standard positive integer n. H(n) says that an [n-huge cardinal](n-huge.md) exists.

**The single sentence.** “For every positive integer n there is an n-huge cardinal” is one axiom. It is stronger in form: its n ranges over the natural numbers of the model, not only over the standard ones.

Neither version asks that one cardinal work for every n.

## In terms of embeddings or reflection

For H(n): an elementary j from V to a transitive class M with critical point κ, such that every sequence of members of M of length κₙ belongs to M. Here κ₀ = κ and κᵢ₊₁ = j(κᵢ).

## Remarks

A proof from the scheme uses only finitely many of its axioms. So consistency or soundness of the scheme is a statement about arbitrarily high finite degrees, one at a time.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From All finite n-huge:**

- **implies** [2-huge](n-huge.md). Includes H(2).
- **implies** [n-huge · fixed n ≥ 4](n-huge.md). Instantiate the scheme at the requested standard finite degree.

**From ∀ n ≥ 1, ∃ n-huge:**

- **implies** All finite n-huge. Instantiate each numeral.

**What gives one of these** (direct steps in the list):

- by plain implication: [I3 · Rank into rank](rank-into-rank.md)

## Published sources

- Boyang Hu, *Classical Laver tables and the Wholeness Axiom*, version 1, 2026, [PDF](https://hexagonmath.org/pdf/2612.03816v1) (preprint).

Project notes cited by the atlas for this entry: [Research guide](../results/program/early-guides/cardinals-summary.md), [F and hugeness](../results/f/f-and-hugeness-explained/README.md), [Finite schemes](../results/laver/root-descent/large-cardinals-and-root-descent.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Delayed deletion](../principles/dd.md)** (DD). Upper bound: uniform arithmetic Σ₁ reflection for T_H implies DD, through the Laver period statement and Hu's theorem. Status: draft. Whether DD gives back T_H is **open**. Source: [statement](../results/delayed-deletion/statement/delayed-deletion.md).
- The [finite schemes note](../results/laver/root-descent/large-cardinals-and-root-descent.md) argues that the schemes of all finite higher superstrongness and of sequential exact structural reflection reach the same benchmark (draft).

From the literature, not from this project, the atlas places here: Laver periods (claim; upper and lower end).
