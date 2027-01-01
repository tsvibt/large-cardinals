# Weakly supercompact cardinals in ZF, written W(ρ)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: W(ρ) · ZF. Back to [the index](README.md).

## Definition

This notion is set in ZF, without the Axiom of Choice. An uncountable cardinal ρ satisfies **W(ρ)** if for all η < ρ < γ and every a in V_γ there are γ₀ < ρ, a set a₀ in V_{γ₀} and an elementary map i from V_{γ₀+1} to V_{γ+1} such that

- the critical point of i is above η,
- i sends its critical point to ρ, and
- i(a₀) = a.

## In terms of embeddings or reflection

This is a small-embedding form. With Choice, small embeddings of this kind characterize [supercompact](supercompact.md) cardinals (standard; not from the project's sources). Without Choice the project keeps the separate name.

## Remarks

The drafts on this line use slightly different wordings. For example, `UNF-embeddings.md` does not name the bound η in its definition. This page follows `UNF-squares.md`. The definition of “weakly supercompact” in the published literature may differ; the writer has not compared them.

## Published sources

The atlas cites no published source for this entry, only project notes.

Project notes cited by the atlas for this entry: [Two collapses](../results/unf/copying-jumps/UNF-squares.md), [UNF handoff](../results/unf/copying-jumps/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Unique Normal Forms](../principles/unf.md)** (UNF). Lower bound in ZF: over Peano arithmetic, UNF implies uniform Π⁰₂ reflection for ZF with at least k such cardinals, for each standard k. Status: checked by a second reader ([summary of two reports](../reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md)). Source: [small embeddings](../results/unf/copying-jumps/UNF-embeddings.md). The bounds with Choice, such as [strong and Woodin classes](strong-and-woodin-classes.md), start from four of them.
