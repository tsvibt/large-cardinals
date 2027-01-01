# Peano arithmetic (PA)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 1 correction. This is a check of definitions, stated relations and references. It does not change the status of any project result.

In the atlas: PA. Back to [the index](README.md).

## Definition

**PA** is first-order arithmetic of the natural numbers with addition, multiplication and induction for every formula. It is the usual base theory of this project: “F implies Con(T) over PA” means that PA proves the implication.

**IΣ₁** is the part of PA with induction only for Σ₁ formulas, that is, for statements “there is a number such that …” with a bounded check.

## In terms of embeddings or reflection

None: this is not a large cardinal notion. ZF interprets PA through its own natural numbers.

## Remarks

What it means for a finite principle to have a strength measured over PA is explained in [finitary principle](finitary-principle.md).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** IΣ₁. Restrict the induction scheme to Σ₁ formulas. Cited: [Worm battles · 7–9](https://arxiv.org/pdf/2112.07473#page=10), [Carlucci, Dehornoy & Weiermann · §3](https://arxiv.org/pdf/0711.3785#page=12).

**What gives this** (direct steps in the list):

- by plain implication: [ZF / ZFC](zf-and-zfc.md), ATR₀, ACA · full induction

## Published sources

The atlas cites no published source for the definition itself, only project notes. Published sources cited for the relations above:

- David Fernández-Duque, Joost J. Joosten, Fedor Pakhomov, Konstantinos Papafilippou and Andreas Weiermann, [*Arithmetical and Hyperarithmetical Worm Battles*](https://arxiv.org/pdf/2112.07473#page=10), on arXiv since 2021.
- Lorenzo Carlucci, Patrick Dehornoy and Andreas Weiermann, [*Unprovability results involving braids*, §3](https://arxiv.org/pdf/0711.3785#page=12), on arXiv since 2007; published version [doi:10.1112/plms/pdq016](https://doi.org/10.1112/plms/pdq016).

Project notes cited by the atlas for this entry: [Research guide](../results/program/early-guides/cardinals-summary.md), [Lean · lower](../lean/replay-windows/ONE-WOODIN.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Bare Triples](../principles/p.md)** (P). It has a primitive recursive construction by finite induction ([construction](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md)). Status: checked by a second reader, assuming parts of earlier notes that are drafts ([report](../reviews/2026-12-31-claude-p-elementary-construction-summary.md)). That the proof can be carried out in PA is a draft. No derivation in PA has been checked.
- **Prefix agreement**. PA proves the finite statement (draft). See [weakly compact](weakly-compact.md).
- The step from **[Marked Quadruples](../principles/q.md)** to **[Full-Domain Triples](../principles/f.md)** needs only IΣ₁: `q_implies_f_isigma1`, **Lean-checked** as the source reports ([Statements.lean](../lean/cardinals/Cardinals/Triples/Statements.lean)).

From the literature, not from this project, the atlas places here: Three powers only (announced; upper and lower end) (unverified); Paris–Harrington (published; upper and lower end); Regressive Ramsey (published; upper and lower end); Adjacent Ramsey (published; lower end) (unverified); Goodstein termination (published; upper and lower end); Kirby–Paris hydra (published; upper and lower end); Every worm dies (published; upper and lower end).

## Corrections by the second reader

1. Both papers were listed without their titles, and one without its authors. Sources: the arXiv records [2112.07473](https://arxiv.org/abs/2112.07473) and [0711.3785](https://arxiv.org/abs/0711.3785).
