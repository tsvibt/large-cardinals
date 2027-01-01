# Extendible cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2026-12-31: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Extendible, Class-many extendibles. Back to [the index](README.md).

## Definition

A cardinal κ is **extendible** if for every λ > κ there is an elementary map j from V_λ to some V_θ with critical point κ and j(κ) > λ.

## In terms of embeddings or reflection

The definition uses only maps between ranks. Each such map is a set.

## Remarks

**What one extendible cardinal gives in V.** It implies a *proper class* of [superstrong](superstrong.md) cardinals, hence of [Shelah](shelah.md), [Woodin](woodin.md), [measurable](measurable.md) and [ineffable](ineffable.md) cardinals. The reason is that a witness to (κ+1)-extendibility is a set, and can be moved above any bound. See [what one extendible gives](../results/program/implications/2026-12-30-extendible-arrows.md) (draft).

**What it is not recorded as giving.** It gives [supercompact](supercompact.md) cardinals unboundedly below κ. The same argument does not produce them above every bound in V.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **the same cardinal** is also [Supercompact](supercompact.md). For any λ ≥ κ use an extendibility map with source high enough for the subsets of Pκ(λ). The seed j″λ derives a fine normal κ-complete measure on Pκ(λ). Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664), [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33).
- **the same cardinal** is also [Strongly uplifting](strongly-uplifting.md). Restrict a tall extendibility map to Vκ. It fixes Vκ pointwise and takes the predicate A to j(A). Choose enough extra ranks so j(κ) is inaccessible in V. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664), [Hamkins & Johnstone · Strongly uplifting cardinals](https://arxiv.org/pdf/1403.2788).
- **unboundedly many below it**, hence a proper class inside its rank: [Supercompact](supercompact.md). Supercompactness is Π₂. For each bound below κ, reflect the Σ₃ assertion that a supercompact exists above it, using κ itself in V. Σ₃ correctness also makes the reflected witnesses supercompact in V. Cited: [Tsaprounis · C⁽ⁿ⁾-extendibles, p. 4](https://myria.math.aegean.gr/~ktsap/cnext.pdf#page=4), [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664).
- **a proper class in V** (arbitrarily large ones): [Superstrong](superstrong.md). Choose a witness e to (κ+1)-extendibility. For any bound take an extendibility map j on a rank containing e and its source and target, with j(κ) above the bound. Then j(e) witnesses (j(κ)+1)-extendibility between actual set ranks. The derived extender gives superstrongness in V. See the end of Bagaria’s proof of Proposition 2.4. Cited: [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [C⁽ⁿ⁾-extendible · n ≥ 2](c-n-extendible.md)
- by plain implication: [Vopěnka scheme](vopenka-scheme.md)
- unboundedly many below: [C⁽ⁿ⁾-extendible · n ≥ 2](c-n-extendible.md)
- a proper class inside the rank of: [Vopěnka](vopenka.md), [Huge](huge.md)
- a proper class in V from: [T⁺ · Unbounded targets](t-plus.md), [Vopěnka scheme](vopenka-scheme.md)

## Published sources

- Joan Bagaria, [*C⁽ⁿ⁾-cardinals*](https://arxiv.org/pdf/1908.09664), Archive for Mathematical Logic 51 (2012), 213–240; on arXiv since 2019.
- Konstantinos Tsaprounis, [*On extendible cardinals and the GCH*](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf), Archive for Mathematical Logic 52 (2013), 593–602.
- Asaf Karagila, [*Large cardinals, §7*](https://karagila.org/files/LC-2025.pdf#page=44), 2025. Extendible cardinals are in Chapter 6, Definition 6.26 ([PDF page 37](https://karagila.org/files/LC-2025.pdf#page=37)). Added detail: lecture notes (standard; not from the project's sources).
- Andrew Brooke-Taylor, [*Proposition 7*](https://arxiv.org/pdf/1003.4707#page=4), 2010 (year of the arXiv number). Added detail: title: Indestructibility of Vopěnka’s Principle (standard; not from the project's sources).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound: Σ₁ reflection for theories with a proper class of extendible cardinals. Status: draft. See [T⁺](t-plus.md).
- Two finite experiments start from one extendible cardinal: [a chain of jumps](../results/extendible/actions/README.md) and [colors under rank jumps](../results/extendible/candidates/README.md). In the first, the finite problem has an elementary solution. In both the cardinal only realizes the finite object.

## Corrections by the second reader

1. Bagaria's paper appeared in 2012; the page gave only the year of the arXiv copy. Source: the [arXiv record](https://arxiv.org/abs/1908.09664).
2. The title of Tsaprounis's paper was wrong and its year missing. Sources: [its title page](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf); year and pages from the reference list of his [later paper](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/on-cnextendible-cardinals/B3C16161B6526301FF4273723A3D5295), as found by a web search.
3. The link to Karagila's notes gave only the section on Vopěnka's principle. The place where extendible cardinals are defined is added. Source: [the notes, Definition 6.26](https://karagila.org/files/LC-2025.pdf#page=37).
