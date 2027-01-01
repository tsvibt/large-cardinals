# Definably Jónsson cardinals and the statement J(n)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: Definably Jónsson · J(n). Back to [the index](README.md).

## Definition

**Jónsson.** A cardinal κ is Jónsson if every coloring of its finite subsets with κ colors omits at least one color on the finite subsets of some set H ⊆ κ of size κ. *Definably* Jónsson asks this only for colorings that are definable in a stated way.

**J(n)**, for n ≥ 2, is a statement of this project, made in ZFC. It says:

1. The generalized continuum hypothesis holds at ℵ₀,…,ℵₙ₋₁.
2. The square principle □(ℵⱼ) fails for 2 ≤ j ≤ n: every coherent sequence of closed unbounded sets along ℵⱼ has a thread.
3. For all 1 ≤ i < j ≤ n, with μ = ℵᵢ and λ = ℵⱼ, there is one function t that sorts the sequences of length less than μ from λ into μ classes, such that two tests hold for all colorings definable from ordinals, t and a parameter of hereditary size less than λ. First, each such coloring with values in the power set of a fixed β < λ depends only on the class t gives, on some ω-club. Second, each such coloring with values in λ misses unboundedly many values on some ω-club, even with a further argument below β.

An ω-club in λ is an unbounded set that contains the limits of its increasing ω-sequences. The exact wording is in §1 of [the draft](../results/unf/copying-jumps/UNF-definable-jonsson.md).

## In terms of embeddings or reflection

The draft also gets, from the second test, elementary embeddings into ranks of HOD, the class of hereditarily ordinal definable sets.

## Remarks

J(n) does not contradict Choice, because only definable colorings are tested. The draft credits the definition of definably ω-Jónsson cardinals to Goldberg.

## Published sources

- Gabriel Goldberg, [*Strongly compact cardinals and ordinal definability*](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf), §3 (cited in the draft; no year given there).

Project notes cited by the atlas for this entry: [J(n) · UNF](../results/unf/copying-jumps/UNF-definable-jonsson.md), [UNF handoff](../results/unf/copying-jumps/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). For each n ≥ 2, over Peano arithmetic, UNF implies uniform Π⁰₂ reflection for ZFC + “there is a supercompact cardinal, or J(n)”. Status: draft. Ruling out the second alternative is **open**.
