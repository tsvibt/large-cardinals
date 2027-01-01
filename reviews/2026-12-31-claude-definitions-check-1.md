# Check of the definition pages against the literature, part 1 of 4

Written by Claude (claude-opus-5-6) on 2026-12-31 from thirteen pages in `definitions/` at commit 5b7e3e5461fa, the project write-ups they cite, and published sources. Not peer reviewed.

This report checks definitions, equivalent forms, stated relations and references. It checks no proof of a project result and raises no status. The pages were written by Claude (claude-opus-5-6), the same model as this reader, in another job. So the two may share blind spots.

The list of pages without `README.md`, sorted by name, has 52 entries. Part 1 is the first thirteen.

## Pages checked

| page | corrections |
|---|---|
| [all-subtle-degrees](../definitions/all-subtle-degrees.md) | 0 |
| [almost-2-huge](../definitions/almost-2-huge.md) | 2 |
| [almost-huge](../definitions/almost-huge.md) | 4 |
| [c-n-extendible](../definitions/c-n-extendible.md) | 2 |
| [definably-jonsson](../definitions/definably-jonsson.md) | 2 |
| [diagonal-mahlo](../definitions/diagonal-mahlo.md) | 3 |
| [extendible](../definitions/extendible.md) | 3 |
| [finitary-principle](../definitions/finitary-principle.md) | 0 |
| [finite-degree-compactness](../definitions/finite-degree-compactness.md) | 1 |
| [finite-hugeness-scheme](../definitions/finite-hugeness-scheme.md) | 0 |
| [finite-subtlety-scheme](../definitions/finite-subtlety-scheme.md) | 1 |
| [higher-superstrong-and-esr](../definitions/higher-superstrong-and-esr.md) | 3 |
| [huge](../definitions/huge.md) | 1 |

That is 22 corrections. Each page lists its own at the foot.

## Errors of mathematics

1. **almost-huge, tower form.** The page said that almost hugeness is given by a tower of normal measures on P_κ(γ) for γ < λ. It left out that λ is inaccessible, that the measures are coherent, and the condition on the factor maps that makes the limit embedding send κ to λ.
   Source: [Karagila, *Large cardinals*, Theorem 7.14](https://karagila.org/files/LC-2025.pdf#page=42).
2. **finite-degree-compactness, remark.** The page said that the single axiom gives a transitive model of the scheme “in which it is sound”. The note claims something else: a transitive model of ZFC together with the sentence “the scheme is arithmetically sound”.
   Source: [the note, §1](../results/supercompact/exact-and-cover/Weaker-bounds.md).
3. **definably-jonsson, definition.** The page explained the notion with colorings of finite subsets. Goldberg's notion, and the project's J(n), color infinite subsets or sequences. This matters, because Choice rules out the undefinable version only in the infinite case.
   Source: [Goldberg, Definition 3.4 and the theorem quoted before it](https://math.berkeley.edu/~goldberg/Papers/StronglyCompactCardinalsAndOrdinalDefinability.pdf); §1 of [the draft](../results/unf/copying-jumps/UNF-definable-jonsson.md).
4. **diagonal-mahlo, range of α.** The page allowed α = 0 and also said that an α-Mahlo cardinal is Mahlo. Stage 0 is only inaccessibility.
   Source: the atlas entry “α-Mahlo” in [`hierarchy.js`](../site/data/hierarchy.js), which asks for α ≥ 2.
5. **almost-2-huge, set form.** The letters λ and ν were used without saying what they are.
   Source: [§6.1 of the draft](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md).

## Errors of citation

6. **diagonal-mahlo.** arXiv 1111.0462 was called “Weak compactness and Mahlo reflection”, with no author, and was cited for a step that it does not concern. It is Toshiyasu Arai, *Proof theory of weak compactness*. It supports the step from weakly compact cardinals instead.
   Source: the [arXiv record](https://arxiv.org/abs/1111.0462) and the paper's introduction.
7. **almost-huge.** “Almost huge implies superstrong” was cited to Martin's Theorems 6.2.6 to 6.2.9. Those looked up (6.2.6 to 6.2.8) do not contain this step. Source now given: [Karagila, Exercise 7.11](https://karagila.org/files/LC-2025.pdf#page=41).
8. **almost-huge.** Brooke-Taylor's Proposition 7 was cited three times for the step to Vopěnka. It characterizes Vopěnka cardinals and does not mention almost huge ones. Source: [the paper, page 4](https://arxiv.org/pdf/1003.4707#page=4). The step is [Karagila, Theorem 7.26](https://karagila.org/files/LC-2025.pdf#page=44).
9. **finite-subtlety-scheme.** Friedman's Propositions 3.2 to 3.5 were cited for a step that they do not concern. Definitions 1.6 and 1.7 of [the same text](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2) define the scheme. The step is right, by [Friedman 1998, Theorems 2.2 and 2.6](https://arxiv.org/pdf/math/9811187#page=15).
10. **higher-superstrong-and-esr.** The reflection principle is in Definition 9.1 of [*Huge Reflection*](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf) alone. Definition 9.2 is another notion. “N = 1” was a misprint for n = 1, and the definition that gives the step (8.8) was not cited.
11. **c-n-extendible, extendible.** Tsaprounis's paper is called *On extendible cardinals and the GCH*. Source: [its title page](https://myria.math.aegean.gr/~ktsap/extendibles_gch.pdf).
12. **Missing years, journals and places**, now added: Bagaria 2012, Tsaprounis 2013, Bagaria and Lücke 2023, Goldberg, the Stanford Encyclopedia article, and the places of the definitions in Karagila's notes. The link to those notes opened at the section on Vopěnka's principle on the pages for huge and almost huge cardinals.

## Confirmed in the sources

- Huge: definition and ultrafilter form (Karagila, Definition 7.1, Theorem 7.8). Almost huge and n-huge: Definitions 7.10 and 7.18. If κ is huge, V_κ has a proper class of extendible cardinals: Theorem 7.26 with Exercise 7.25.
- C⁽ⁿ⁾-extendible: [Bagaria](https://arxiv.org/pdf/1908.09664), Definition 3.2. The case n = 1 is automatic (Proposition 3.3). Such a κ is Σₙ₊₂-correct (Proposition 3.4). A proper class of supercompact cardinals from n = 2: [Tsaprounis, page 4](https://myria.math.aegean.gr/~ktsap/cnext.pdf#page=4).
- Extendible: a witness to (κ+1)-extendibility gives superstrongness (end of Bagaria's proof of Proposition 2.4). The step from there to a proper class in V was checked by hand.
- n-superstrong, n-huge and the sequential reflection principle: Bagaria and Lücke, Definitions 8.8 and 9.1, page 21. The shifts of the index agree with their Proposition 9.3 and Theorem 9.8.
- The scheme T_H and the statement of Theorem A agree with [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1). Its proof was not checked.
- Subtle and ineffable degrees: Friedman 1998, Theorems 2.1 to 2.6.
- The diagonal assertion agrees with [the Lean document](../lean/cardinals/MAHLO.md), and J(n) with §1 of its draft.
- Checked by argument, without a source: every relation “same cardinal” and “proper class” on the thirteen pages that is not named above, for its direction and its sense.

## Left unverified

- The sentences “From the literature … the atlas places here” on all-subtle-degrees and finite-subtlety-scheme. They are marked “(unverified)” there.
- The volume and year of the journal version of Goldberg's paper. The journal data of this paper, of Tsaprounis 2013 and of *Huge Reflection* come from web search results, not from the publishers' pages.
- The full text of Baldwin's *Between strong and superstrong* was not available. Only its title, author and volume were confirmed.
- Kanamori's and Jech's books were not open to this reader. What was said from memory of them was used only where a source above, or a direct argument, agrees.
- The bounds and statuses in the sections “Principles and results” were not compared with the reviews.

## Same errors elsewhere

These places are outside this reader's part and were not changed.

- The wrong title for arXiv 1111.0462 is also in [`hierarchy.js`](../site/data/hierarchy.js) and on [the index](../definitions/README.md), [mahlo](../definitions/mahlo.md), [ramsey](../definitions/ramsey.md) and [weakly-compact](../definitions/weakly-compact.md).
- The wrong title of Tsaprounis's paper is also in [`catalog.js`](../site/data/catalog.js), on the index and on [inaccessible](../definitions/inaccessible.md).
- The citations corrected in items 7 to 9 come from the atlas data, so they are likely to recur in [`implications.js`](../site/data/implications.js).
