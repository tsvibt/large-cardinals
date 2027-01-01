# ZF and ZFC

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

Checked by a second reader, Claude (claude-opus-5-6), 2027-01-01: 0 corrections.

In the atlas: ZF / ZFC. Back to [the index](README.md).

## Definition

**ZF** is Zermelo–Fraenkel set theory. **ZFC** adds the Axiom of Choice. They are the base theories for everything else on these pages.

## In terms of embeddings or reflection

None is needed. They have the same consistency strength: if ZF is consistent, so is ZFC.

## Remarks

Some arguments depend on which one is used. The word “ZFC” in a bound is meant literally.

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [PA](peano-arithmetic.md). Interpret arithmetic on ω in either ZF or ZFC. Cited: [Bagaria · Set Theory, §10](https://plato.stanford.edu/entries/set-theory/).
- **implies** ATR₀. In set theory, use recursion along each coded well-order of naturals. Cited: [Beklemishev · pp. 35–36](https://homepage.mi-ras.ru/~bekl/Papers/goedel-en.pdf#page=35), [Friedman · slides 21–23](https://u.osu.edu/friedman.8/files/2014/01/ConIncompAmst051010-yjlo1h.pdf#page=21).
- **implies** ACA · full induction. Interpret the second sort by the power set of ω. Separation gives comprehension and induction holds for every formula. Cited: [Fernández-Duque et al. · Def. 4](https://arxiv.org/pdf/2112.07473#page=4).

## Published sources

- Joan Bagaria, [*Set Theory (Stanford Encyclopedia of Philosophy), §10*](https://plato.stanford.edu/entries/set-theory/), year not given in the atlas data.

Project notes cited by the atlas for this entry: [Lean · reflection](../lean/cardinals/HIGHER-REFLECTION.md), [One game](../results/rw/replay-windows/one-game-investigation.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[One public game](../principles/s.md)** (S). ZFC proves it (draft, [one public game](../results/rw/replay-windows/one-game-investigation.md)). This removed it from the list of candidates.
- **The Woodin row game** and the **linked replies** games: ZFC proves the finite principles (drafts, [multiple reaches](../results/woodin/multiple-reaches/README.md), [linked replies](../results/woodin/linked-replies/README.md)).
- **[Full-Domain Triples](../principles/f.md)** (F). Peano arithmetic proves that F implies uniform Σ₁ reflection for ZF: `f_implies_zf_reflection` in [InnerLower.lean](../lean/cardinals/Cardinals/Triples/InnerLower.lean), **Lean-checked** as the source reports. So if ZFC is consistent, ZFC does not prove F. This last step is the usual use of Gödel's second theorem.

From the literature, not from this project, the atlas places here: Greedy trees · equal depth (claim; upper end); Finite Kruskal (published; upper end); Long finite sequences (published; upper end); Regressive pairs (published; upper end); Adjacent Ramsey (published; upper end); Descending positive braids (published; upper end).
