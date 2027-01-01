# Supercompact cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Supercompact, Class-many supercompacts. Back to [the index](README.md).

## Definition

A cardinal κ is **supercompact** if for every λ ≥ κ there is an elementary embedding j from V to a transitive class M with critical point κ, with j(κ) > λ, and with every λ-sequence of members of M in M.

## In terms of embeddings or reflection

**With ultrafilters.** For every λ ≥ κ there is a normal fine κ-complete ultrafilter on P_κ(λ), the set of subsets of λ of size less than κ. *Fine* means that each element of λ belongs to almost every set. *Normal* means that a function choosing an element of almost every set is constant almost everywhere.

**With small embeddings (Magidor).** κ is supercompact exactly when, for every λ > κ, there are smaller κ′ < λ′ < κ and an elementary map from V_{λ′} to V_λ that sends its critical point κ′ to κ. The atlas uses this form without stating it in full; this wording is (standard; not from the project's sources).

## Remarks

Dropping *normal* gives [strongly compact](strongly-compact.md) cardinals. Without Choice the project uses a version of the small-embedding form: see [weakly supercompact](weakly-supercompact.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Supercompact:**

- **the same cardinal** is also [Strongly compact](strongly-compact.md). Drop normality. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33).
- **the same cardinal** is also [Measurable](measurable.md). Same κ. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
- **the same cardinal** is also [Woodin](woodin.md). Also Woodin itself. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **the same cardinal** is also [Woodin limit of Woodins](infinitely-many-woodins.md). Woodin and limit. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **the same cardinal** is also Remarkable. Magidor’s small-embedding characterization already supplies the rank embeddings in V. Allowing a forcing extension weakens the requirement. Cited: [Wilson · Remarkable cardinals](https://arxiv.org/pdf/1807.02207), [Bagaria · C⁽ⁿ⁾-cardinals](https://arxiv.org/pdf/1908.09664).
- **the same cardinal** is also [Strong](strong.md). Take closure at least as large as the cardinality of the requested rank. The target contains that rank. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341), [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33).
- **implies** [Infinitely many Woodins](infinitely-many-woodins.md). Infinitely many below. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Jech · Supercompact Cardinals and the Real Line, §34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2).
- **implies** [Shared · finite degrees](finite-degree-compactness.md). At each finite beth degree take the supercompactness measure. This supplies the separate axioms. Cited: [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33).
- **unboundedly many below it**, hence a proper class inside its rank: [Superstrong](superstrong.md). Martin, Theorem 6.2.6, gives a normal measure concentrating on superstrong cardinals below κ. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341).

**From Class-many supercompacts:**

- **implies** [Strong & Woodin classes](strong-and-woodin-classes.md). Each supercompact is both strong and Woodin, giving both proper classes. Cited: [Martin · Theorems 6.2.6–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341), [Karagila · Higher compactness](https://karagila.org/files/LC-2025.pdf#page=33).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Superhuge](superhuge.md), [Super almost huge](super-almost-huge.md), [Extendible](extendible.md)
- unboundedly many below: [Extendible](extendible.md)
- a proper class in V from: [C⁽ⁿ⁾-extendible · n ≥ 2](c-n-extendible.md)

## Published sources

- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), year not given in the atlas data.
- Thomas Jech, [*Supercompact Cardinals and the Real Line, §34*](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2), year not given in the atlas data. Added detail: chapter of Set Theory, third millennium edition, 2003 (standard; not from the project's sources).
- Asaf Karagila, [*Lecture Notes: Large Cardinals*, Chapter 6, “Higher compactness”](https://karagila.org/files/LC-2025.pdf#page=33), 2025 (year in the file name; the copy read is dated April 13, 2026).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Deletion](../principles/deletion.md)** (D). Lower bound: over Peano arithmetic, D implies uniform Π⁰₂ reflection for ZFC with, for each standard d, at least d supercompact cardinals, together with a scheme of rank embeddings. Status: checked by a second reader, assuming earlier drafts ([summary of two reports](../reviews/2026-12-31-claude-deletion-lower-supercompact-summary.md)). Source: [Deletion, lower bound](../results/supercompact/increasing-lists-lower-bound/README.md). The single statement “there are infinitely many” is not claimed.
- **[Unique Normal Forms](../principles/unf.md)** (UNF). Whether UNF reaches one supercompact cardinal is **open**. Partial results: [from a covering family](../results/unf/copying-jumps/UNF-supercompact.md), and the disjunction on the page [definably Jónsson](definably-jonsson.md).
- **[Exact and Cover](../principles/ec.md)** and **Team Prices** were first proved from a supercompact cardinal. The bounds are now much lower: see [finite subtlety](finite-subtlety-scheme.md) and [finite degrees of compactness](finite-degree-compactness.md).
- **[Blocks of copying jumps](../principles/bj.md)**: whether one supercompact cardinal suffices is **open**. See [Vopěnka](vopenka.md).
- Exact statements about infinite objects, with no finite principle of this strength: [finite operations](../results/supercompact/finite-operations/README.md).

## Corrections by the second reader

1. The title given for Karagila's text was the title of its Chapter 6. Source: the [first page and page 33 of the notes](https://karagila.org/files/LC-2025.pdf#page=33).
