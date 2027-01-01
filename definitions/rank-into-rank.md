# Rank-into-rank cardinals (I3, I2, I1, I0)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 2 corrections. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: I3 · Rank into rank, I2, I1, I0. Back to [the index](README.md).

## Definition

Let j be a nontrivial elementary embedding, let κ₀ be its critical point (the first ordinal it moves), let κᵢ₊₁ = j(κᵢ), and let λ be the supremum of the κᵢ.

- **I3**: there is such a j from V_λ to V_λ.
- **I2**: there is such a j from V to a transitive class M with V_λ ⊆ M.
- **I1**: there is such a j from V_{λ+1} to V_{λ+1}.
- **I0**: there is such a j from L(V_{λ+1}) to L(V_{λ+1}) with critical point below λ.

V_α is the set of all sets of rank below α. L(X) is the constructible universe built over X.

## In terms of embeddings or reflection

The definitions are embedding definitions. The atlas adds that restricting an I0 embedding to V_{λ+1} gives I1, and that restricting an I2 embedding to V_λ gives I3. Each finite part of the critical sequence gives access to finite degrees of hugeness.

## Remarks

Laver's first proof that the periods in the finite Laver tables are unbounded used I3. That statement is the project's upper benchmark. A 2026 preprint by Boyang Hu claims that much less is enough. That claim is not checked here. See [the finite hugeness scheme](finite-hugeness-scheme.md) and [the Laver period statement](../principles/lt.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

**From I3 · Rank into rank:**

- **implies** [All finite n-huge](finite-hugeness-scheme.md). Each finite degree. Cited: [Dimonte · I0 and rank-into-rank axioms](https://arxiv.org/pdf/1707.02613).

**From I2:**

- **implies** I3 · Rank into rank. Restrict to Vλ. Cited: [Dimonte · I0 and rank-into-rank axioms](https://arxiv.org/pdf/1707.02613), [Andretta & Dimonte · Iterability above I3](https://arxiv.org/pdf/1712.03877).

**From I1:**

- **implies** I2. Derived embedding. Cited: [Dimonte · I0 and rank-into-rank axioms](https://arxiv.org/pdf/1707.02613), [Andretta & Dimonte · Iterability above I3](https://arxiv.org/pdf/1712.03877).
- **implies** I3 · Rank into rank. Restrict to Vλ. Cited: [Dimonte · I0 and rank-into-rank axioms](https://arxiv.org/pdf/1707.02613), [Andretta & Dimonte · Iterability above I3](https://arxiv.org/pdf/1712.03877).

**From I0:**

- **implies** I1. Restrict to Vλ₊₁. Cited: [Dimonte · I0 and rank-into-rank axioms](https://arxiv.org/pdf/1707.02613), [Andretta & Dimonte · Iterability above I3](https://arxiv.org/pdf/1712.03877).
- **implies** I3 · Rank into rank. Restrict twice. Cited: [Dimonte · I0 and rank-into-rank axioms](https://arxiv.org/pdf/1707.02613), [Andretta & Dimonte · Iterability above I3](https://arxiv.org/pdf/1712.03877).

## Published sources

- Vincenzo Dimonte, [*I0 and rank-into-rank axioms*](https://arxiv.org/pdf/1707.02613), 2017 (year of the arXiv number).
- Alessandro Andretta and Vincenzo Dimonte, [*The iterability hierarchy above I3*](https://arxiv.org/pdf/1712.03877), 2017 (year of the arXiv number).

Project notes cited by the atlas for this entry: [F and hugeness](../results/f/f-and-hugeness-explained/README.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- No principle of this project is proved here to need I3. The literature entry “No vanishing LD word” lists I3 as a sufficient hypothesis.
- The sources also describe applying one embedding to another, the operation behind left distributive tables: [F, hugeness and the Laver tables](../results/f/f-and-hugeness-explained/README.md).

From the literature, not from this project, the atlas places here: No vanishing LD word (published; upper end).

## Corrections by the second reader

1. “Much less is enough” was stated as a fact. It rests on a preprint that the project records as unchecked. Source: the [page on the Laver period statement](../principles/lt.md).
2. The title of the paper by Andretta and Dimonte was incomplete. Source: the [arXiv record](https://arxiv.org/abs/1712.03877).
