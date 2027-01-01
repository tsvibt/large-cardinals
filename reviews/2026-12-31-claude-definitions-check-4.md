# Report: definition pages, part 4 of 4, and the index

Written by Claude (claude-opus-5-6) on 2027-01-01 (work begun on 2026-12-31) from the last 13 pages of `definitions/` in order of file name, the index table in `definitions/README.md`, the project write-ups they cite, and the published sources named below. Not peer reviewed.

writer: Claude (claude-opus-5-6), from atlas data by OpenAI Codex (GPT model)
reader: Claude (claude-opus-5-6), a separate job
other vendor: no, the writer and the reader are the same model

This report checks definitions, relations and references. It does not check the project's bounds and changes no status.

## Pages checked

| page | corrections |
|---|---|
| [superhuge](../definitions/superhuge.md) | 0 |
| [superstrong](../definitions/superstrong.md) | 1 (reference) |
| [t-plus](../definitions/t-plus.md) | 2 |
| [two-measurables-and-a-ramsey](../definitions/two-measurables-and-a-ramsey.md) | 0 |
| [virtually-woodin](../definitions/virtually-woodin.md) | 2 |
| [vopenka-scheme](../definitions/vopenka-scheme.md) | 0 |
| [vopenka](../definitions/vopenka.md) | 0 |
| [weakly-compact](../definitions/weakly-compact.md) | 1 (reference) |
| [weakly-supercompact](../definitions/weakly-supercompact.md) | 2 |
| [wholeness-axiom](../definitions/wholeness-axiom.md) | 0 |
| [woodin](../definitions/woodin.md) | 0 |
| [zero-sharp](../definitions/zero-sharp.md) | 0 |
| [zf-and-zfc](../definitions/zf-and-zfc.md) | 0 |
| [index](../definitions/README.md), 113 rows | 5 |

## Errors found in the index

1. **Class-many Ramseys** stood above super Ramsey and strongly Ramsey. This is the wrong way round. A strongly Ramsey κ is a limit of Ramsey cardinals, so V_κ has a proper class of them. Source: Gitman, [*Ramsey-like cardinals*](https://arxiv.org/pdf/0801.4723), Theorem 3.11. Row moved.
2. **Class-many weakly compacts** stood above strongly unfoldable, totally indescribable and Πᵐₙ-indescribable. Wrong way round again, except for the case m = n = 1. That κ is weakly compact is a Π¹₂ statement over V_κ, so it reflects at any Π¹₂-indescribable κ. This is a standard argument, made here and not looked up. Row moved.
3. **Stationary partitions Tₚ** stood above all subtle degrees. The single axiom proves the consistency of the scheme Tₚ: an (n+1)-subtle κ has κ many n-ineffable cardinals below it, and n-ineffability is the stationary partition property for (n+1)-tuples. Source: Friedman, [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187#page=15), Theorems 2.2 and 2.6. Rows exchanged.
4. Four rows said “such an M” with nothing to refer to (super, strongly and weakly Ramsey, strongly unfoldable). They now name κ-models or weak κ-models. Source: Gitman, Definitions 1.2, 1.4 and 1.5; Lücke, Motto Ros and Schlicht, [§4](https://arxiv.org/pdf/1506.03364#page=20).
5. Five references had no author, and four of them had a label in place of a title. The papers are by Baldwin; by Carmody, Gitman and Habič; by Fritz and Lorenzin; by Lücke, Motto Ros and Schlicht; and by Arai. Source: first pages of the papers, and the journal page for Baldwin. Each does contain what it is cited for, as far as read.

The same three rows are out of order in the atlas data, [`hierarchy.js`](../site/data/hierarchy.js). Nothing under `site/` was changed here, so they still need to be corrected there.

## Errors found on the pages

1. **Virtually Woodin.** No definition was given, only a consequence. Added from Dimopoulos, Gitman and Nielsen, [Definitions 4.1 to 4.3](https://arxiv.org/pdf/2109.06079), with Theorem 4.5 for the equivalence and Proposition 4.4 for inaccessibility. Title and journal added.
2. **Weakly supercompact.** The page said that the published notion may differ. It is the same: Bagaria, Koellner and Woodin, [Definition 1.4](https://par.nsf.gov/servlets/purl/10149501#page=7). The project adds a lower bound η on the critical point. A short argument, now on the page as a draft, shows that this costs nothing. The project's own file on small embeddings already cited this definition.
3. **T⁺.** T_s and T_* were described as one thing. Source: [columns and reflection](../results/f/columns-and-reflection/README.md). The definition of T⁺ itself agrees with formula (13) of [the full-rank note](../results/f/columns-and-reflection/F-full-rank.md). Lemma number, year and journal of *Huge Reflection* added from [its arXiv record](https://arxiv.org/abs/2106.01462).
4. **Superstrong, weakly compact.** References without author or title, as above.

## Confirmed in a source

- Superhuge is supercompact and huge: Karagila's [notes](https://karagila.org/files/LC-2025.pdf), Definition 7.16 and the line after it.
- 2^κ-supercompact gives superstrongs below. Superstrong gives Shelah, and Shelahs below. Shelah gives Woodin, and Woodins below. Woodin gives strongs in V_κ. Source: Martin, *Determinacy of Infinitely Long Games*, Theorems 6.2.6 to 6.2.9, which the pages cite with the right numbers.
- Vopěnka cardinals by extendibility for A below κ: Brooke-Taylor, Proposition 7. Almost huge gives Vopěnka: Karagila, Theorem 7.26.
- The Vopěnka scheme and C⁽ⁿ⁾-extendibles: Bagaria, Theorem 4.12 and Corollary 4.15.
- Woodin cardinals from determinacy: Koellner and Woodin, Theorem 7.10.
- The Laver period statement and WA₀: Hu, Theorem A. This confirms what the preprint claims, not that the claim is right.

## Left unverified

- No sentence was marked “(unverified)”.
- Taken from general knowledge, without opening the cited page: the two chapters of Jech, §10 of the Stanford Encyclopedia article, the Cantor's Attic page, the slides of Friedman and the paper of Beklemishev.
- In the index, rows marked *by topic* claim no comparison, so their place was not judged. One remark: superhuge is stronger than class-many huge, which the atlas lists above it. Take a huge embedding j whose target exceeds some other huge target of κ. The target class M then sees that κ is huge, so the huge cardinals are unbounded below κ. This is an argument of this reader, not looked up.
- The index rows for the project's own notions outside part 4 (rank condition B, J(n), finite degrees of compactness, D(κ,α), iterated ineffability) were read but not compared with their write-ups.
- Statuses and bounds in the last section of each page were not checked again, except where they restate a definition.
