# Strong cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files in this folder, their provenance headers and the import list [history/sources.tsv](../../history/sources.tsv). Not peer reviewed.

A cardinal is **strong** if, for every height, it is the first ordinal moved by a truth-preserving map of the universe into an inner model that contains all sets up to that height. Such maps are coded by objects called **extenders**.

**Where it stands.** The project's own verdict is to redirect. Several infinite descriptions of strongness came out of it. No finite principle was accepted. One finite statement is refuted. Nothing is Lean-checked.

**A warning on names.** In copying-and-restrictions the letter F stands for a two-board principle. It is not the F of [full-domain triples](../f/README.md).

## The folders

The outcome column restates what the notes claim. It is not a new check of the proofs. Status words are explained in [the results page](../README.md#status-words).

| folder | question | outcome | status | source branch |
|---|---|---|---|---|
| [copying-and-restrictions](copying-and-restrictions/README.md) | What survives when extenders are copied and restricted? | No accepted example. Some versions need only ZFC, one lies in the range of Friedman's finite principles, and one was judged too close to building a model of set theory. The game with three opponents stays open. | draft (the three-opponent game: open) | `cardinals/strong-restrictions` |
| [monochromatic-matchings](monochromatic-matchings/README.md) | Can two-colorings and perfect matchings of a binary cube be shortened together? | No, for every short dimension of at least 3. Weaker versions hold. A separate infinite statement is claimed to match a degree of strongness; that part still needs an audit. | refuted (by a draft proof; the infinite statement: draft) | `cardinals/strong-monochromatic-matchings` |
| [extender-selectors](extender-selectors/extender-selectors.md) | Can the extra power of an extender over a measure be a short rule on compatible choices? | One selector, two selectors and two selectors with a color are proposed to match three notions: strongly unfoldable, strong and Woodin. The finite version still needs a formal audit. | draft | `cardinals/laver-tables-and-wholeness` |
| [hit-products](hit-products/hit-products.md) | Can the supplied list of questions be replaced by two fixed products of tables? | Proposed equivalences. The proof needs many starting tables, and the arithmetic version keeps a large background construction. | draft | `cardinals/laver-tables-and-wholeness` |
| [first-hits-and-partners](first-hits-and-partners/first-hits-and-partners.md) | Can one finite graph supply its own maps and tests? | A complete finite rule is proposed. Later notes set it aside as too close to a finite model of set theory. | draft | `cardinals/laver-tables-and-wholeness` |
| [three-points](three-points/three-points-and-directed-families.md) | Is there a bounded local test for strongness? | Two subsets, three points and two yes or no tests are proposed to suffice. With finite sets of predecessors ZFC gives the extension for free. | draft | `cardinals/laver-tables-and-wholeness` |
