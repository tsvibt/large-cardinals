# Inaccessible cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 3 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: Inaccessible, Class-many inaccessibles, Inaccessible limit, ω inaccessibles, n inaccessibles · n ≥ 2, Weakly inaccessible. Back to [the index](README.md).

## Definition

An uncountable cardinal κ is **(strongly) inaccessible** if it is regular and 2^λ < κ for every cardinal λ < κ. Regular means that κ is not the supremum of fewer than κ smaller ordinals.

κ is **weakly inaccessible** if it is an uncountable regular limit cardinal. In this repository “inaccessible” without a qualifier means strongly inaccessible.

## In terms of embeddings or reflection

If κ is inaccessible, then V_κ is a model of ZFC. This does not characterize inaccessible cardinals. **As reflection**: a cardinal κ is inaccessible exactly when every existential second-order statement that is true in (V_κ, ∈, A), for A ⊆ V_κ, is true in (V_α, ∈, A ∩ V_α) for some α < κ.

## Remarks

**How the small steps compare.** With two inaccessible cardinals κ < λ, V_λ is a model with one. So two are stronger in consistency strength than one, if the theories are consistent. The note on [gaps in consistency strength](../results/program/consistency-strength-gaps/RESEARCH.md) lists the steps in order: one, n for each fixed n, infinitely many, one above infinitely many, a proper class, a limit of inaccessible cardinals that is inaccessible, a [Mahlo](mahlo.md) cardinal.

A weakly inaccessible cardinal is strongly inaccessible in the constructible universe L. So the weak and the strong existence statement have the same consistency strength.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From Inaccessible:**

- **the same cardinal** is also Weakly inaccessible. Same κ. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Lücke · Structural reflection and shrewd cardinals](https://arxiv.org/pdf/2101.04552#page=3).

**From Class-many inaccessibles:**

- **implies** ω inaccessibles. Choose a sequence. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/), [Tsaprounis · Extendible cardinals and GCH](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf).

**From Inaccessible limit:**

- **the same cardinal** is also Inaccessible. By definition. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **implies** ω inaccessibles. Choose a sequence. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).

**From ω inaccessibles:**

- **implies** n inaccessibles · n ≥ 2. Finite prefix. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).

**From n inaccessibles · n ≥ 2:**

- **implies** Inaccessible. Take one. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).

**What gives one of these** (direct steps in the list):

- at the same cardinal: [Ineffable](ineffable.md), [Uplifting](strongly-uplifting.md), [Weakly Mahlo](mahlo.md), [Subtle](subtle.md), [Mahlo](mahlo.md)
- unboundedly many below: [Mahlo](mahlo.md)
- a proper class in V from: [Uplifting](strongly-uplifting.md)

## Published sources

- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), first published 2014, revised 2023.
- Konstantinos Tsaprounis, [*On extendible cardinals and the GCH*](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf), Archive for Mathematical Logic 52 (2013), 593–602.
- Philipp Lücke, [*Structural reflection, shrewd cardinals and the size of the continuum*](https://arxiv.org/pdf/2101.04552#page=3), on arXiv since 2021; accepted by the Journal of Mathematical Logic.

Project notes cited by the atlas for this entry: [Lean · Mahlo](../lean/cardinals/MAHLO.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- Most other notions here include inaccessibility. No project principle has one inaccessible cardinal as the end of a bound.
- Worked example of a gap in strength: [gaps in consistency strength](../results/program/consistency-strength-gaps/RESEARCH.md) (draft).

From the literature, not from this project, the atlas places here: Zero matrix products (published; upper and lower end) (unverified).

## Corrections by the second reader

1. The page put “V_κ is a model of ZFC” beside the reflection form without saying that only the second is equivalent to inaccessibility. If κ is inaccessible, the set of α < κ with V_α an elementary part of V_κ is closed and unbounded, so smaller and singular α also give models of ZFC. Source: this standard argument; the reflection form is the theorem that inaccessible means Σ¹₁-indescribable (Kanamori, *The Higher Infinite*, §6, cited from memory and not looked up).
2. The titles of the papers by Tsaprounis and Lücke were wrong or cut short, and years were missing. Sources: [Tsaprounis](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf), journal data from a web search; the [arXiv record](https://arxiv.org/abs/2101.04552) for Lücke.
3. The dates of the encyclopedia article were missing. Source: [the article](https://plato.stanford.edu/entries/set-theory/).
