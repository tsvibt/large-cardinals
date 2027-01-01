# Iterated ineffability

Written by Claude (claude-opus-5-6) on 2026-12-31 from the project's atlas data ([`hierarchy.js`](../site/data/hierarchy.js), [`catalog.js`](../site/data/catalog.js) and [`implications.js`](../site/data/implications.js)) and the write-ups linked below. Not peer reviewed.

In the atlas: Iterated ineffability. Back to [the index](README.md).

## Definition

Baumgartner's **ineffability operator** takes an ideal of small subsets of κ to a larger one. A set X stays *positive* (not small) if every assignment of sets Aα ⊆ α to the points α of X is coherent on some subset of X that was positive before. Coherent means Aα = Aβ ∩ α for α < β in the subset.

Start with the nonstationary ideal and apply the operator again and again, taking unions of ideals at limit stages. The project's scheme has one axiom for each standard r ≥ 1: there are arbitrarily large [inaccessible](inaccessible.md) κ that are still positive after ω·r applications.

## In terms of embeddings or reflection

One application gives exactly the [ineffable](ineffable.md) cardinals. Further applications ask that the answer to one test can serve as the input of the next.

## Remarks

One [measurable](measurable.md) cardinal keeps all its large sets positive at every such stage. The general theory of the operator is in the Lean file [Ineffability.lean](../lean/cardinals/Cardinals/Ineffability.lean).

## Relations to neighbours

From the atlas's list of implications. “Proper class” means: above every ordinal there is one. Some steps are the project's own short arguments and have the status draft.

- **implies** [Class-many ineffables](ineffable.md). First iteration. Cited: [Holy, Lücke & Njegomir · Small embeddings](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).

**What gives this** (direct steps in the list):

- by plain implication: [Class-many measurables](measurable.md)

## Published sources

The atlas cites no published source for the definition itself, only project notes. Published sources cited for the relations above:

- Peter Holy, Philipp Lücke and Ana Njegomir, [*Small embeddings*](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9), year not given in the atlas data. Added detail: title: Small embedding characterizations for large cardinals (standard; not from the project's sources).

Project notes cited by the atlas for this entry: [F statement](../results/f/full-domain-triples/README.md), [Lean · 2-huge](../lean/cardinals/TRIPLES.md).

## Principles and results in this repository

A bound here means one direction only. An upper bound is a sufficient hypothesis. A lower bound is what the principle gives back. See [what these words mean](finitary-principle.md).

- **[Full-Domain Triples](../principles/f.md)** (F). Lower bound: over Peano arithmetic, F implies uniform arithmetic Σ₁ reflection for this scheme. Status: draft, [iterated ineffability](../results/f/full-domain-triples/drafts/F-iterated-ineffability.md). It is **open** in Lean, as [TRIPLES.md](../lean/cardinals/TRIPLES.md) says. Later drafts claim more: see [T⁺](t-plus.md).
