# Check of the definition pages against the literature, part 2 of 4

Written by Claude (claude-opus-5-6) on 2027-01-01 from thirteen pages in `definitions/` at commit 5b7e3e5461fa, the project write-ups they cite, and published sources. The job began on 2026-12-31, hence the file name. Not peer reviewed.

This report checks definitions, equivalent forms, stated relations and references. It checks no proof of a project result and raises no status. The pages were written by Claude (claude-opus-5-6), the same model as this reader, in another job. So the two may share blind spots.

The list of pages without `README.md`, sorted by name, has 52 entries. Part 2 is entries 14 to 26.

## Pages checked

| page | corrections |
|---|---|
| [inaccessible](../definitions/inaccessible.md) | 3 |
| [ineffable](../definitions/ineffable.md) | 3 |
| [infinitely-many-woodins](../definitions/infinitely-many-woodins.md) | 1 |
| [iterated-ineffability](../definitions/iterated-ineffability.md) | 3 |
| [mahlo](../definitions/mahlo.md) | 3 |
| [measurable](../definitions/measurable.md) | 4 |
| [mitchell-order](../definitions/mitchell-order.md) | 1 |
| [n-huge](../definitions/n-huge.md) | 3 |
| [n-ineffable-and-n-subtle](../definitions/n-ineffable-and-n-subtle.md) | 1 |
| [omega-erdos](../definitions/omega-erdos.md) | 3 |
| [ord-is-woodin](../definitions/ord-is-woodin.md) | 3 |
| [peano-arithmetic](../definitions/peano-arithmetic.md) | 1 |
| [ramsey](../definitions/ramsey.md) | 2 |

That is 31 corrections. Most concern references, and the same wrong reference is counted once on each page. Each page lists its own at the foot.

## Errors of mathematics

1. **n-ineffable-and-n-subtle, and ineffable.** The pages said that an n-subtle cardinal has unboundedly many ineffable cardinals below it, while allowing n = 1. For n = 1 this is false. An ineffable cardinal is subtle, so the least subtle cardinal has no ineffable cardinal below it. The statement holds for n ≥ 2.
   Source: [Friedman 1998, Theorem 2.2](https://arxiv.org/pdf/math/9811187#page=15). The atlas entry in [`hierarchy.js`](../site/data/hierarchy.js) asks for n ≥ 2.
2. **iterated-ineffability, remark.** The page said that a measurable cardinal keeps all its large sets positive. This needs a normal measure. Another measure can give measure one to a nonstationary set, which is small from the start.
   Source: direct argument. Shift a normal measure by α ↦ α + 1. The result concentrates on successor ordinals.

## Statements that were incomplete or misleading

3. **inaccessible.** “V_κ is a model of ZFC” stood beside the reflection form as if both described inaccessibility. Only the reflection form is equivalent to it.
   Source: below an inaccessible κ there are singular α with V_α an elementary part of V_κ. That the reflection form is equivalent is the theorem on Σ¹₁-indescribability (Kanamori, §6, from memory).
4. **omega-erdos.** The name was given only to the least cardinal with the property. In the source of the definition, every cardinal with the property is ω-Erdős. Each of them is inaccessible, so that is not an added assumption.
   Source: [Wilson, *Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*, page 2](https://arxiv.org/pdf/1807.02207#page=2).
5. **ord-is-woodin.** The semi-weak Vopěnka principle was named without a definition. The theorem was given without the weak principle and without its base theory, which has Choice for sets and not global choice. For an inaccessible δ, being Woodin is equivalent to “Ord is Woodin” in the model with all subsets of V_δ as classes. The page gave one direction.
   Source: [Wilson, *The large cardinal strength of Weak Vopěnka's Principle*](https://arxiv.org/pdf/1907.00284#page=1), Definitions 1.1 and 1.2, Theorem 1.6 and page 4.
6. **ineffable.** The form with small embeddings was mentioned without its statement.
   Source: [Holy, Lücke and Njegomir, Lemma 5.5](https://arxiv.org/pdf/1708.06103#page=10).
7. **n-huge.** The equivalence with the measure form had no source.
   Sources: [Karagila, Exercise 7.20](https://karagila.org/files/LC-2025.pdf#page=43), where the index is off by one, and [Holy, Lücke and Njegomir, §6](https://arxiv.org/pdf/1708.06103#page=18).

## Errors of citation

8. **ramsey.** arXiv 1111.0462 was cited for the step from weakly Ramsey to weakly compact. It is about the proof theory of weakly compact cardinals. Removed there. On **mahlo** it was listed with no author and a wrong title. It is Toshiyasu Arai, *Proof theory of weak compactness*. Source: the [arXiv record](https://arxiv.org/abs/1111.0462).
9. **ord-is-woodin.** The title of Wilson's paper was wrong. Source: the [arXiv record](https://arxiv.org/abs/1907.00284).
10. **measurable, mitchell-order.** arXiv 1609.07645 had no author and a wrong title. It is Carmody, Gitman and Habič, *A Mitchell-like order for Ramsey and Ramsey-like cardinals*, Fundamenta Mathematicae 248 (2020). Source: the [arXiv record](https://arxiv.org/abs/1609.07645).
11. **measurable.** The source called “Real-valued measurability · §5” is Fritz and Lorenzin, *Categories of abstract and noncommutative measurable spaces*. It recalls the definition on page 25 and is not a study of such cardinals. Source: the [arXiv record](https://arxiv.org/abs/2504.13708).
12. **n-huge.** The page said that no published source gives the definition. Karagila's Definition 7.18 does. The links to his notes opened one page late. Source: [the notes, page 43](https://karagila.org/files/LC-2025.pdf#page=43).
13. **peano-arithmetic.** Two papers were listed without their titles, one of them without all its authors. Sources: the arXiv records [2112.07473](https://arxiv.org/abs/2112.07473) and [0711.3785](https://arxiv.org/abs/0711.3785).
14. **inaccessible, mahlo.** The titles of Lücke's and Tsaprounis's papers were cut short. Sources: the [arXiv record](https://arxiv.org/abs/2101.04552) and [Tsaprounis's copy](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf).
15. **omega-erdos.** The MathOverflow question had a wrong title. Source: its address. The page itself could not be opened.
16. **Missing years, books and pages**, now added: Steel's *The derived model theorem*, Baumgartner 1975, the Stanford Encyclopedia article, and the paper by Holy, Lücke and Njegomir.

## Confirmed in the sources

- n-subtle, n-almost ineffable, n-ineffable: the definitions, the partition form and the order of strength. Friedman 1998, §2, Theorems 2.1, 2.2, 2.3 and 2.6.
- Ramsey, weakly, strongly and super Ramsey: [Gitman](https://arxiv.org/pdf/0801.4723#page=3), Definitions 1.2, 1.4 and 1.5, Theorems 1.3 and 1.7. Weakly Ramsey gives almost ineffable: Theorem 3.3. Ineffable cardinals below: Theorem 3.7. The least Ramsey cardinal is not ineffable: the text after Definition 3.2.
- n-huge: Karagila, Definition 7.18. A proper class of the next lower kind inside V_κ: Theorem 7.19 and Exercise 7.21. The measure form on the page agrees with the structure `Witness` in [Huge.lean](../lean/cardinals/Cardinals/Triples/Huge.lean).
- Mitchell order: the introduction of Carmody, Gitman and Habič. T_fin agrees with [the research note](../results/measurable/first-matches/mitchell-order-research.md).
- Ord is Woodin: Wilson, Definitions 1.3 to 1.5.
- Shelah cardinals are Woodin with Woodin cardinals below them: [Martin](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=343), Theorem 6.2.8.
- Iterated ineffability: the definition agrees with the head and §1 of [the draft](../results/f/full-domain-triples/drafts/F-iterated-ineffability.md).
- The order of the small steps above one inaccessible cardinal agrees with [the note](../results/program/consistency-strength-gaps/RESEARCH.md).
- Checked by argument, without a source: the other relations on the thirteen pages, for direction and sense. Among them are “Remarkable gives n-ineffable at the same cardinal” and “Shelah gives o(κ) ≥ κ⁺”.

## Left unverified

- On inaccessible, the placement of “Zero matrix products”. On peano-arithmetic, the placements of “Three powers only” and “Adjacent Ramsey”. They are marked “(unverified)” there.
- Jech's chapter 34 and the MathOverflow question could not be opened. The steps cited to them were checked by argument.
- Kanamori's and Jech's books and Baumgartner's 1975 paper were not open to this reader. The theorem numbers from Kanamori are from memory, or from papers that cite him.
- The journal data for Steel, Tsaprounis and Baumgartner come from web search results, not from the originals.
- The bounds and statuses in the sections “Principles and results” were not compared with the reviews.

## Same errors elsewhere

These places are outside this reader's part and were not changed.

- The short or wrong labels for arXiv 1907.00284, 1609.07645, 2504.13708, 2101.04552 and 1111.0462, and for the MathOverflow question, come from [`hierarchy.js`](../site/data/hierarchy.js). They may recur on [the index](../definitions/README.md) and on other definition pages. The link labels inside the relation lists of the thirteen pages were left as the atlas has them.
- The citation of Arai's paper for the step from weakly Ramsey to weakly compact comes from the atlas data.
