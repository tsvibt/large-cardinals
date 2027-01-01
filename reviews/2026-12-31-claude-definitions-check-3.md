# Report: definition pages, part 3 of 4

Written by Claude (claude-opus-5-6) on 2027-01-01 (work begun on 2026-12-31) from pages 27 to 39 of `definitions/` in order of file name, the project write-ups they cite, and the published sources named below. Not peer reviewed.

writer: Claude (claude-opus-5-6), from atlas data by OpenAI Codex (GPT model)
reader: Claude (claude-opus-5-6), a separate job
other vendor: no, the writer and the reader are the same model

This report checks definitions, relations and references. It does not check the project's bounds and changes no status.

## Pages checked

| page | corrections |
|---|---|
| [rank-condition-b](../definitions/rank-condition-b.md) | 0 |
| [rank-into-rank](../definitions/rank-into-rank.md) | 2 |
| [shelah](../definitions/shelah.md) | 1 (reference) |
| [stationary-partitions](../definitions/stationary-partitions.md) | 2 (references) |
| [stationary-ramsey-scheme](../definitions/stationary-ramsey-scheme.md) | 2 (references) |
| [strong-and-woodin-classes](../definitions/strong-and-woodin-classes.md) | 1 (reference) |
| [strong](../definitions/strong.md) | 1 (reference) |
| [strongly-compact](../definitions/strongly-compact.md) | 2 (references) |
| [strongly-unfoldable](../definitions/strongly-unfoldable.md) | 3 (1 of wording, 2 references) |
| [strongly-uplifting](../definitions/strongly-uplifting.md) | 1 (reference) |
| [subtle](../definitions/subtle.md) | 3 (1 missing definition, 2 references) |
| [super-almost-huge](../definitions/super-almost-huge.md) | 3 (references) |
| [supercompact](../definitions/supercompact.md) | 1 (reference) |

No definition was found to be false, and no stated relation was found to be false or to point the wrong way. The errors are in references, in one overstated remark, and in two places where a definition was incomplete.

## Errors found

1. **Rank into rank, strength of a claim.** The page said as a fact that much less than I3 gives the Laver period statement. This rests on a 2026 preprint by Hu, which the project records as unchecked. It is now called a claim. Source: [the page on that statement](../principles/lt.md).
2. **Subtle, credit.** The equivalence of “Ord is essentially subtle” with proper classes of C⁽ⁿ⁾-strongly unfoldable cardinals was credited to Lücke. His paper credits it to Bagaria and Lücke. Source: [Lücke, Theorem 2.4](https://www.math.uni-hamburg.de/personen/luecke/publications/wcompact.pdf#page=7).
3. **Subtle, missing definition.** C⁽ⁿ⁾-strongly unfoldable was not defined. Added from Definition 2.1 of the same paper.
4. **Strongly unfoldable, quantifiers.** The reflection form did not say “for every ordinal α”. Source: [Lücke, Definition 1.4](https://arxiv.org/pdf/2101.04552#page=3). The equivalence is [Theorem 1.3 of his later paper](https://arxiv.org/pdf/2107.12722#page=2).
5. **Super almost huge, source of the definition.** *Huge Reflection* was listed, but it never uses the name. A source that defines it is [Eskew, page 6](https://arxiv.org/pdf/1901.01160#page=6). The step to almost huge was cited to the wrong pages of Karagila's notes. The right one is [Definition 7.10](https://karagila.org/files/LC-2025.pdf#page=41).
6. **Stationary Ramsey scheme, place in the source.** Friedman's text was cited at Propositions 3.2 to 3.5, which are about finite graphs. The scheme is in [Definitions 1.6 and 1.7](https://u.osu.edu/friedman.8/files/2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=2).
7. **Stationary partitions, strongly compact: slides cited for what they do not say.** The link called a paper by Holy, Lücke and Njegomir opens [slides of a talk by Holy](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf) (April 11, 2017). They define ineffability but do not state its partition form in arity two, and they do not mention strongly compact cardinals. The partition form is [Friedman 1998, Theorem 2.6](https://arxiv.org/pdf/math/9811187#page=15).
8. **Titles, authors and years.** Wrong, cut short or missing for: Lücke, Motto Ros and Schlicht ([arXiv 1506.03364](https://arxiv.org/abs/1506.03364)); Andretta and Dimonte ([1712.03877](https://arxiv.org/abs/1712.03877)); Hamkins and Johnstone ([1403.2788](https://arxiv.org/abs/1403.2788)); three papers by Lücke; Friedman's text of 2014; Baldwin; *Stacking mice*; Karagila's notes. Sources: first pages, arXiv records and publishers' records.

## Confirmed in a source

- I3, I2 and I0 as defined; λ is the supremum of the critical sequence; I1 implies I2 implies I3; I3 gives n-huge for every n: Dimonte, [*I0 and rank-into-rank axioms*](https://arxiv.org/pdf/1707.02613), §§4 to 6.
- Shelah as defined; superstrong gives Shelah, and Shelahs below; Shelah gives Woodin, and Woodins below; supercompact gives strong, and superstrongs below: Martin, *Determinacy of Infinitely Long Games*, Theorems 6.2.6 to 6.2.8 and the remark after 6.2.6.
- A (κ+2)-strong κ has Mitchell order (2^κ)⁺: [Golshani and Poveda, Proposition 3.2](https://arxiv.org/pdf/1808.06390#page=10). They quote it as standard.
- Strongly uplifting as defined, with A ⊆ κ enough; it gives strongly unfoldable; a subtle δ has stationarily many strongly uplifting cardinals in the sense of V_δ: Hamkins and Johnstone, Definition 1, Theorems 6 and 7.
- k-ineffable is the same as regular with the stationary partition property in arity k+1; subtle cardinals are inaccessible: Friedman 1998, Theorems 2.3 and 2.6, credited there to Baumgartner.
- “Ord is essentially subtle” as defined: Lücke, Definition 1.3.
- Strongly compact by filters and by fine ultrafilters: Karagila, Theorems 6.2 and 6.5.
- *Stacking mice* has the conclusion that the project uses, an inner model with proper classes of strong and of Woodin cardinals. Seen in the publisher's abstract only.
- Remarkable cardinals, the weakening of Magidor's form: Wilson, [Definition 1.1](https://arxiv.org/pdf/1807.02207).
- Rank condition B and E(κ,λ,ν) agree with (2), (12) and (13) of [the write-up](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md). Tₚ agrees with §1 of [its draft](../results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md).

## Left unverified

- No sentence on a page was marked “(unverified)”.
- Could not be opened: the chapter of Jech and the author's copy of *Stacking mice*. So the theorem number 0.1 was not seen.
- Not opened: §10 of the Stanford Encyclopedia article, the paper of Baldwin beyond its record, and Villaveces' paper of 1998. None of the sources read defines plain *unfoldable* cardinals. The definition on the page is the usual one, from general knowledge.
- From general knowledge or a short argument of this reader, not looked up: extendible cardinals are supercompact and limits of supercompact cardinals; C⁽ⁿ⁾-extendible for n ≥ 2 gives a proper class of supercompact cardinals; a strongly uplifting cardinal at each extendible cardinal; the forms of supercompactness by normal fine ultrafilters and by small embeddings.
- The lists “From the literature … the atlas places here” were not checked.
- Statuses and bounds in the last section of each page were compared with the files they name, not checked again.

## For others

- [ineffable](../definitions/ineffable.md), in part 2, still calls the slides of item 7 the paper by Holy, Lücke and Njegomir.
- The short labels come from the atlas data under `site/data/`, which this job may not edit. The wrong labels and places of items 6 to 8 need to be corrected there too.
