# Iterated and diagonal Mahlo cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Diagonal Mahlo · F, Diagonal D(κ,κ), α-Mahlo. Back to [the index](README.md).

## Definition

**The stages D(κ, α).** D(κ, α) holds if κ is strongly [inaccessible](inaccessible.md) and, for every β < α and every closed unbounded C ⊆ κ, some γ in C above β satisfies D(γ, β).

- D(κ, 0) says that κ is strongly inaccessible.
- D(κ, 1) says that κ is [Mahlo](mahlo.md).
- κ is **α-Mahlo**, in the atlas's indexing, if D(κ, α) holds, for a fixed α with 2 ≤ α < κ. Stages 0 and 1 are the two lines above.
- D(κ, κ) is the **diagonal** stage.

**The diagonal assertion** used for Full-Domain Triples is: there are arbitrarily large κ such that D(κ, κ) holds, and every closed unbounded subset of κ contains unboundedly many γ with D(γ, γ).

## In terms of embeddings or reflection

The definition is a repeated reflection statement: each stage asks that the earlier stages are met inside every closed unbounded set.

## Remarks

A proper class of [weakly compact](weakly-compact.md) cardinals implies the diagonal assertion. The assertion is given in Lean as one first-order formula, `Construct.strongAssertion`, and it quantifies over all closed unbounded sets of the model.

Indexing conventions for “α-Mahlo” differ between authors (standard; not from the project's sources).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Diagonal Mahlo · F:**

- **implies** [Class-many Mahlos](mahlo.md). Arbitrarily large first stages.
- **a proper class in V** (arbitrarily large ones): Diagonal D(κ,κ). The outer unbounded quantifier supplies diagonal witnesses above every bound.

**From Diagonal D(κ,κ):**

- **the same cardinal** is also α-Mahlo. Take any specified earlier stage α below κ, restricting the diagonal quantifiers.

**From α-Mahlo:**

- **the same cardinal** is also [Mahlo](mahlo.md). Stage one. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Weakly compact](weakly-compact.md)
- by plain implication: [Class-many weakly compacts](weakly-compact.md). That every closed unbounded subset of a weakly compact cardinal contains a Mahlo cardinal, and that the Mahlo operation can be iterated there, is recalled in the introduction of [Arai · Proof theory of weak compactness](https://arxiv.org/pdf/1111.0462).

## Published sources

The atlas cites no published source for the definition itself, only project notes. Published sources cited for the relations above:

- Toshiyasu Arai, [*Proof theory of weak compactness*](https://arxiv.org/pdf/1111.0462), on arXiv since 2011, last revised 2013; published version [doi:10.1142/S0219061313500037](https://doi.org/10.1142/S0219061313500037).
- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), first published 2014, revised 2023.

Project notes cited by the atlas for this entry: [Lean · Mahlo](../lean/cardinals/MAHLO.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound, **Lean-checked** as the source reports. `f_implies_diagonalReflection` in [ConstructEnumeration.lean](../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean): Peano arithmetic proves that F implies arithmetic Σ₁ reflection for ZFC with the diagonal assertion. `diagonal_reflection_of_triples` in [ConstructStrong.lean](../lean/cardinals/Cardinals/Triples/ConstructStrong.lean) is the version outside Peano arithmetic. Explained in [MAHLO.md](../lean/cardinals/MAHLO.md).
- The atlas data was written before the last step and still says that the single proof in Peano arithmetic is missing. This page follows the later Lean document.

## Corrections by the second reader

1. The range of α was missing its lower end. With α = 0 the page's statement “an α-Mahlo cardinal is Mahlo” is false, since stage 0 is only inaccessibility. Source: the entry “α-Mahlo” in the atlas data ([`hierarchy.js`](../site/data/hierarchy.js)), which asks for α ≥ 2.
2. The paper arXiv 1111.0462 had a wrong title and no author. It was also cited for the wrong step: it is about weakly compact cardinals, and not about the diagonal assertion, whose implication here is immediate from the definition. Source: the [arXiv record](https://arxiv.org/abs/1111.0462).
3. The dates of the encyclopedia article were missing. Source: [the article](https://plato.stanford.edu/entries/set-theory/).
