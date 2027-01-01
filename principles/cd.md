# Bounded descent in Cᵢ terms (CD)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the atlas entry CD and the note `literature/finitary-search.md`. Not peer reviewed.

Checked against its sources by a second reader, Claude (claude-opus-5-6), 2026-12-31: 0 corrections.

**In one sentence.** In one of Taranovsky's systems of names for ordinals, how long can a list of names keep going down if the length of each name is limited by its place in the list?

Everything below is a **draft** by OpenAI Codex (GPT model, version not stated) under the direction of Tsvi Benson-Tilsen. Only an upper bound is known.

## Statement

Quoted from the [literature search](../literature/finitary-search.md):

> Fix a finite alphabet coding the basic $C_i$ terms, charging for digits of indices. For each $m$ seek $L$ such that no strictly descending list of $L$ standard terms has its $j$th code of length at most $m+j$.

The [atlas entry](../site/data/catalog.js) adds these details:

> Use standard terms of the basic Cᵢ system in §8.1 without reflection configurations. Fix a finite alphabet, writing each index in binary and counting every digit and delimiter. For each m find L excluding a strictly decreasing list of L such terms in the given comparison, with the code at position j of length at most m+j, starting at zero.

CD is the assertion that such an $L$ exists for every $m$.

## Definitions

- **Ordinal notation**: a system of finite expressions that name ordinals, with a rule for comparing two expressions.
- **$C_i$ terms, standard terms, the comparison**: defined in [Taranovsky, *Ordinal notation*, §8.1](https://taranovsky.github.io/OrdinalNotation.html). This page does not restate them, because the project's sources only point to them. They are part of the statement, so a reader needs that section to test an example.
- **Well-founded**: there is no infinite descending list.
- **[Measurable cardinal](../definitions/measurable.md)**: an uncountable $\kappa$ that carries a nonprincipal ultrafilter closed under intersections of fewer than $\kappa$ sets.
- **Inner model**: a transitive class that contains all ordinals and satisfies the axioms of set theory.

## Equivalent description

None in the sources.

## Where it came from

From a claim in the literature that uses a measurable cardinal. Taranovsky's §8.3 claims that the $C_i$ system is well-founded, given an inner model with a measurable cardinal. Well-foundedness is a statement about infinite lists. The project made it finite by bounding the size of each term in the list. The atlas records the step as measurable → CD, "Bound the code".

## Status and bounds

| Bound | Kind | Status | Where |
|---|---|---|---|
| **Upper.** An inner model with a measurable cardinal suffices, so a measurable cardinal suffices. The permitted lists form a finitely branching tree, so arbitrarily long ones would give an infinite descent | paper proof, from Taranovsky's claim of well-foundedness | draft. The atlas calls it a "coarse upper bound" | [Literature search](../literature/finitary-search.md), [Taranovsky, §8.3](https://taranovsky.github.io/OrdinalNotation.html) |
| **Lower.** Any strength at all | none. The source found no reversal | open | [Literature search](../literature/finitary-search.md) |
| The upper bound is sharp | not claimed | open | [Atlas entry](../site/data/catalog.js) |
| Anything checked in Lean | none | none | |

## Variants

None in the sources. The atlas offers two entries for comparison: GS (Goodstein termination) and BD (descending positive braids). Both are published questions about how long something finite can keep going down.

## Known problems

- **The input is not checked here.** The bound rests on Taranovsky's claim, which the project read but did not verify. The finite consequence is the project's own and is not in the source.
- **Do not read the upper bound as strength.** That a measurable cardinal suffices does not show that one is needed. The note recommends the statement only as a source of finite tests.
- No refutation or retraction is recorded.
