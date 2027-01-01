# Infinitely many Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Infinitely many Woodins, Every finite Woodin count, n Woodins · fixed n ≥ 2, Woodin limit of Woodins, ω Woodins + measurable. Back to [the index](README.md).

## Definition

ZFC together with: there is an increasing ω-sequence of [Woodin](woodin.md) cardinals. This is one axiom. No Woodin cardinal is required above the sequence.

Nearby theories in the atlas:

- **n Woodin cardinals**, for a fixed n ≥ 2;
- **every finite number**: the scheme with one axiom “at least n Woodin cardinals” for each standard n;
- **infinitely many, with a measurable cardinal above them all**;
- **a Woodin cardinal that is a limit of Woodin cardinals**.

## In terms of embeddings or reflection

For a fixed sequence, the supremum of the sequence is a limit of Woodin cardinals. It is itself not Woodin, being singular (standard; not from the project's sources).

## Remarks

Infinitely many Woodin cardinals imply projective determinacy. The project uses the version at a limit of Woodin cardinals, from a Lean formalization by The-Anh Vu-Le of John Steel's *The derived model theorem*.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Infinitely many Woodins:**

- **implies** Every finite Woodin count. Finite prefixes. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **implies** [Woodin](woodin.md). Take one witness. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).

**From Every finite Woodin count:**

- **implies** n Woodins · fixed n ≥ 2. Fixed instance. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).

**From n Woodins · fixed n ≥ 2:**

- **implies** [Woodin](woodin.md). One witness. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).

**From Woodin limit of Woodins:**

- **the same cardinal** is also [Woodin](woodin.md). Woodinness is the first conjunct. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **implies** Infinitely many Woodins. Choose a sequence. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **implies** ω Woodins + measurable. Choose ω Woodins below the regular limit. A measurable above their supremum is available below the limit. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).
- **unboundedly many below it**, hence a proper class inside its rank: [Woodin](woodin.md). The limit requirement supplies arbitrarily large Woodins below κ. Woodinness there is determined by local extenders. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).

**From ω Woodins + measurable:**

- **implies** Infinitely many Woodins. Forget the measure. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Supercompact](supercompact.md), [Vopěnka](vopenka.md), [Shelah](shelah.md)
- by plain implication: [Supercompact](supercompact.md), [Class-many Woodins](woodin.md)

## Published sources

- Thomas Jech, [*Supercompact Cardinals and the Real Line, §34*](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), chapter of *Set Theory*, third millennium edition, 2003 (standard; not from the project's sources).
- John Steel, *The derived model theorem* in *Logic Colloquium 2006*, 2009, 280–327 (as formalized in [lean4-steel2009](https://github.com/vltanh/lean4-steel2009)).

Project notes cited by the atlas for this entry: [Lean · upper](../lean/replay-windows/steel/README.md), [RW statement](../results/rw/replay-windows/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Replay Windows](../principles/rw.md)** (RW). Upper bound. **Lean-checked**, as the source reports: `RW_of_infinitely_many_Woodins` in [ReplaySteel.lean](../lean/replay-windows/steel/ReplaySteel.lean) proves RW for the ordinary natural numbers if Mathlib's universe of sets has infinitely many Woodin cardinals. `diagonal` in [Boards.lean](../lean/replay-windows/steel/ReplaySteel/Boards.lean) proves a version inside any model of ZFC with such a sequence. That one arithmetic sentence is *derivable* in ZFC + this axiom is a paper claim, checked by a second reader, assuming the published Martin–Steel theorem ([report](../reviews/2026-12-31-claude-rw-upper-woodin-summary.md)). [steel/README.md](../lean/replay-windows/steel/README.md) says what is still missing in Lean.
- **[Finite pile](../principles/fp.md)**, **[Conflicting Trees](../principles/et.md)** (also called Extremal Trees) and **[Three Questions](../principles/3q.md)**. The same upper bound, through equivalences with RW. The equivalences are checked by a second reader ([report](../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md)). The bound for these three forms is checked by a second reader too, assuming the published Martin–Steel theorem ([report](../reviews/2026-12-31-claude-three-questions-upper-woodin-summary.md)). Three Questions also has a [direct argument](../results/rw/three-questions/WOODINS.md#a-direct-compactness-argument) that does not use RW. The write-ups: [finite pile](../results/rw/finite-pile/README.md), [conflicting trees](../results/rw/conflicting-trees/README.md), [three questions](../results/rw/three-questions/README.md). The Lean results do not cover these changes of rules.

## Corrections by the second reader

1. The book, year and pages of Steel's paper were missing. Source: the [publisher's page](https://resolve.cambridge.org/core/books/abs/logic-colloquium-2006/derived-model-theorem/63B1721D044F0A17B68A441E462A32E1) and a bibliography entry, as found by a web search.
