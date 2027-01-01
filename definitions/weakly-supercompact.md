# Weakly supercompact cardinals in ZF, written W(ρ)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections.

In the atlas: W(ρ) · ZF. Back to [the index](README.md).

## Definition

This notion is set in ZF, without the Axiom of Choice. An uncountable cardinal ρ satisfies **W(ρ)** if for all η < ρ < γ and every a in V_γ there are γ₀ < ρ, a set a₀ in V_{γ₀} and an elementary map i from V_{γ₀+1} to V_{γ+1} such that

- the critical point of i is above η,
- i sends its critical point to ρ, and
- i(a₀) = a.

## In terms of embeddings or reflection

This is a small-embedding form. With Choice, small embeddings of this kind characterize [supercompact](supercompact.md) cardinals (Bagaria, Koellner and Woodin, Definition 1.4 and the remark after it). Without Choice the project keeps the separate name.

## Remarks

The drafts on this line use slightly different wordings. For example, `UNF-embeddings.md` does not name the bound η in its definition. This page follows `UNF-squares.md`. For uncountable ρ the two are equivalent, and the wording without η is the published definition of **weakly supercompact** (Bagaria, Koellner and Woodin, Definition 1.4).

The bound η costs nothing, by this short argument of the second reader (draft). Given η, γ and a, apply the definition without η to a rank a little above γ and to the triple (a, η, γ). Let i be the map, κ̄ its critical point, and η̄ the ordinal that i sends to η. If η̄ were at least κ̄, then η = i(η̄) would be at least i(κ̄) = ρ, which is false. So η̄ < κ̄, hence η = η̄ < κ̄. Now restrict i to the rank just above the ordinal that it sends to γ.

In ZF the same authors keep the word *supercompact* for a stronger form with an extra correctness demand (Definition 1.5). With Choice the two are equivalent.

## Published sources

The atlas cites no published source for this entry, only project notes. The published definition is in:

- Joan Bagaria, Peter Koellner and W. Hugh Woodin, [*Large cardinals beyond choice*](https://par.nsf.gov/servlets/purl/10149501#page=7), Bulletin of Symbolic Logic 25 (2019), 283–318, Definitions 1.4 and 1.5.

Project notes cited by the atlas for this entry: [Two collapses](../results/unf/copying-jumps/UNF-squares.md), [UNF research notes](../results/unf/copying-jumps/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). Lower bound in ZF: over Peano arithmetic, UNF implies uniform Π⁰₂ reflection for ZF with at least k such cardinals, for each standard k. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md)). Source: [small embeddings](../results/unf/copying-jumps/UNF-embeddings.md). The bounds with Choice, such as [strong and Woodin classes](strong-and-woodin-classes.md), start from four of them.

## Corrections by the second reader

- The page said that the published definition may differ and had not been compared. It is the same notion, by the argument now given. Source: Definition 1.4 of the paper.
- The published source is added. [Small embeddings](../results/unf/copying-jumps/UNF-embeddings.md) already cites it.
