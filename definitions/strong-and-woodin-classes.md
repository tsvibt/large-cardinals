# Proper classes of strong and of Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Strong & Woodin classes. Back to [the index](README.md).

## Definition

ZFC together with: there are arbitrarily large [strong](strong.md) cardinals, and there are arbitrarily large [Woodin](woodin.md) cardinals. The two proper classes need not be the same.

## In terms of embeddings or reflection

See the pages on the two notions. Both parts are statements about V.

## Remarks

One Woodin cardinal that is a limit of Woodin cardinals gives this theory a model, namely its rank. So does one [Vopěnka](vopenka.md) cardinal, through the chain recorded in the atlas.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [Class-many Woodins](woodin.md). Woodin conjunct. Cited: [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **implies** [Class-many strong cardinals](strong.md). Strong conjunct. Cited: [Between strong and superstrong](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).

**What gives this** (direct steps in the list):

- by plain implication: [Class-many supercompacts](supercompact.md)

## Published sources

- Ronald Jensen, Ernest Schimmerling, Ralf Schindler and John Steel, [*Stacking mice*](https://www.math.cmu.edu/~eschimme/papers/54.pdf), Theorem 0.1 (the published input). Journal of Symbolic Logic 74 (2009), 315–335.

Project notes cited by the atlas for this entry: [Two collapses](../results/unf/copying-jumps/UNF-squares.md), [UNF research notes](../results/unf/copying-jumps/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). Lower bound: over Peano arithmetic, UNF implies uniform Π⁰₂ reflection for this theory. In particular it does so for ZFC with infinitely many Woodin cardinals. Status: checked by a second reader, assuming the published theorem of *Stacking mice* ([summary of two reports](../reviews/2026-12-31-claude-unf-lower-strong-woodin-summary.md)). Source: [two successive collapses](../results/unf/copying-jumps/UNF-squares.md). It rests on an earlier [interpretation in ZF](../results/unf/copying-jumps/UNF-embeddings.md), which is also checked by a second reader.
- **[One infinite jump system](../principles/ji.md)** inherits this bound, because over ZFC it is argued to imply UNF (draft).

## Corrections by the second reader

1. The journal and year of *Stacking mice* were missing. Source: the [publisher's record](https://doi.org/10.2178/jsl/1231082314).
