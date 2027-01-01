# T⁺: one graph with unboundedly many extendible targets (a theory of this project)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections.

In the atlas: T⁺ · Unbounded targets. Back to [the index](README.md).

## Definition

T⁺ is ZFC together with the following statement.

For arbitrarily high p there are arbitrarily high inaccessible q and a single function f on V_q such that, for arbitrarily high [extendible](extendible.md) cardinals d, f is an elementary embedding of V_q into V_d with critical point p and f(p) = q.

The function f may depend on p and q. It is held fixed while d varies.

## In terms of embeddings or reflection

It is stated with maps between ranks. The drafts derive a proper class of [super almost huge](super-almost-huge.md) cardinals from it, by a lemma of Bagaria and Lücke. T⁺ says directly that there is a proper class of extendible cardinals.

## Remarks

The newest drafts strengthen T⁺ to a theory T_s by adding two things. First, every member of V_b is in the range of some elementary map from V_a to V_b that sends its critical point to a. Second, these maps also preserve truth in certain higher ranks. A further version, T_*, also allows a fixed family of predicate parameters on each side. See [truth above the first image](../results/f/columns-and-reflection/F-truth-above-the-image.md). No comparison between T⁺ and a [huge](huge.md) cardinal is claimed as a lower bound.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **a proper class in V** (arbitrarily large ones): [Extendible](extendible.md). The definition explicitly quantifies over arbitrarily high extendible target heights. This uses only the hypothesis itself, independently of the proposed derivation from F.

## Published sources

- Joan Bagaria and Philipp Lücke, [*Huge Reflection*](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf) (corrected version). Published in Annals of Pure and Applied Logic 174 (2023), no. 1, paper 103171; also [arXiv 2106.01462](https://arxiv.org/abs/2106.01462). The lemma meant above is Lemma 8.1.

Project notes cited by the atlas for this entry: [Later lower bounds](../results/f/columns-and-reflection/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound: over Peano arithmetic, F implies uniform arithmetic Σ₁ reflection for T⁺, and then for T_s and T_*. Status: draft. Source: [columns and reflection](../results/f/columns-and-reflection/README.md).

## Corrections by the second reader

- T_s and T_* were described as one thing. Both additions are already in T_s, and T_* adds predicate parameters. Source: [columns and reflection](../results/f/columns-and-reflection/README.md), its description of T_s.
- The reference now gives the journal, the year and the lemma number. Source: the corrected version linked above and its arXiv record.
