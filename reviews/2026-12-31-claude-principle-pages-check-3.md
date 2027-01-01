# Check of the principle pages against their sources, part 3 of 4

Written by Claude (claude-opus-5-6) on 2027-01-01 from eight pages in `principles/` and the sources they link. The file name keeps the date on which the job began. Not peer reviewed.

This report compares pages with their sources. It does not check any proof, and it raises no status. The pages were written by Claude (claude-opus-5-6), the same model as this reader, in other jobs. So the two may share blind spots. The mathematics in the sources was written by OpenAI Codex (GPT model, version not stated), except for the published work on Laver tables.

The list of pages without `README.md`, sorted by name, has 31 entries. Part 3 is entries 17 to 24.

## Pages checked

| page | corrections |
|---|---|
| [l2](../principles/l2.md) | 0 |
| [laver-filtering](../principles/laver-filtering.md) | 1 |
| [lp-plus](../principles/lp-plus.md) | 2 |
| [lt](../principles/lt.md) | 1 |
| [p](../principles/p.md) | 0 |
| [partial-swaps](../principles/partial-swaps.md) | 2 |
| [pf](../principles/pf.md) | 2 |
| [pv](../principles/pv.md) | 1 |

## Errors, with the source that settles each

1. **partial-swaps, "An equivalent description".** The quotation of Moving words stopped before the last paragraph of the definition. So the page did not say which choices are made once for all patterns, when the deadline for an extension starts, or what happens when a replacement does not exist.
   Source: [Moving words](../results/woodin/partial-swaps/words.md#the-question), the paragraph after the two rules: "The chain, dates and $E$ are chosen once for all patterns. In this version $K$ and the intervals $J$ may depend on the pattern."
2. **laver-filtering, "Equivalent description", ranges.** The function $f_a$ was defined by "the $i$th 1" without saying that the count starts at zero. Read from one, the displayed law is false. With the source's own example, $a=b=1$ in $A_6$, it would give 0 on one side and 1 on the other at the first input.
   Source: [Filtering and flipping, §3](../results/laver/simultaneous-filtering/filtering-and-flipping.md): "Let $f_a(i)$ be the position of the $i$th 1, counting from zero, with value $N$ for a missing position. Extend by $f_a(N)=N$."
3. **partial-swaps, "Words used", virtually Woodin.** The definition left out that the map sends $\kappa$ above $\theta$, and that one $\kappa$ works for every $\theta$.
   Source: [Partial swaps](../results/woodin/partial-swaps/virtual.md), end of section 5: "the critical point is $\kappa$ with image above $\theta$" and "The same $\kappa$ works for every required $\theta$." The [review summary](2026-12-31-claude-ps-virtually-woodin-summary.md), point 3, had asked for this.
4. **lt, "Status and bounds".** The page said that the scheme $T_H$ does not simply imply LT. It left out that the single axiom for all $n$ does.
   Source: [Root descent, §1](../results/laver/root-descent/large-cardinals-and-root-descent.md): "The single assertion $\forall n\,H_n$ inside ZFC already proves LT. See Hu §17 for this distinction."
5. **pf, "Status and bounds", review reports.** The page did not mention two reports in this repository that concern its table. The status words in the table were right, and they stay.
   Sources: [the summary on the upper bound](2026-12-31-claude-f-upper-almost-2-huge-summary.md), "Status", which raises the bound for F and leaves PF as it was. [The summary on FC and PF](2026-12-31-claude-f-expression-and-partial-forms-summary.md), "Status": "I did not add these reports as a confirmation."
6. **pf, "Status and bounds", other bounds.** The page gave two bounds and did not say that F has more, which PF inherits.
   Source: [Partial functions](../results/f/partial-functions/README.md), last paragraph before the links: "It inherits the bounds and their audit status."
7. **pv, "Variants".** The version in which offers may read earlier successes but not failures was missing. One measurable cardinal suffices there too.
   Source: [Team prices](../results/supercompact/exact-and-cover/team-prices.md), last paragraph: "the same proof allows earlier *successful* choices to be read".
8. **lp-plus, "An equivalent description".** The form by arrows had no status, in a section that calls the equivalent form a draft. Its equivalence with $L_d$ is checked by a second reader.
   Source: the header of [A Family of Arrows](../results/measurable/arrows/Arrows.md), and [the summary](2026-12-31-claude-arrows-measurable-bounds-summary.md), claim (1).
9. **lp-plus, "Variants".** The step from $L_{d+2}$ to $L_{d+1}^+$ had no status.
   Source: the same summary, "What I checked again", "The index step".

Errors 1 to 3 concern statements and definitions. The others are omissions. No row of a table claimed more than its source.

## What was checked, and how

- **Statements.** A small script compared every quoted paragraph on the eight pages with the files under `results/` and `site/data/`, ignoring line breaks, emphasis and spacing. All agree except the one on the page for LT, which the atlas builds from two strings. I compared that one by eye with `site/data/literature.js`, and it agrees. I then read each quotation beside its source for omitted conditions. One was missing: error 1.
- **Definitions, origins, bounds, variants.** Read against the linked write-ups, their headers, the topic pages under `results/`, the atlas entries and the review summaries.
- **Lean.** None of the eight pages names a Lean theorem, so there was no name to look up. The pages for L2, filtering, P, PF and PV have a row that says "none". The pages for LP+ and Partial Swaps say that nothing is checked in Lean. The page for LT says that this repository has no Lean theorem about LT.
- **Links.** Every link to a file in the repository, and every heading it points to, exists. Links to outside sites were not opened.

## Doubts

- **pf, the equivalence with F.** The source reports it as checked. Two readers here found nothing against it, but their common verdict covers FC too. A short report on PF alone would settle its status.
- **lp-plus, $L_{d+2}$ implies $L_{d+1}^+$.** The reports checked this step as part of the bounds for the arrows, and it is not a claim of its own there. The page says it that way.
- **lt, claims about outside papers.** What the page says about Hu, Biane, Van Name, and Aguilera and Iannella was compared with the atlas and the project's notes only, not with the papers.
- **lt, Van Name's second conjecture.** The page describes both conjectures as being about which letters are copied. The second one asks whether certain such positions are powers of two. I left the short description.
- **p, the two refuted bounds.** I compared the page with the openings of the notes and the displayed counterexample, and did not recompute the examples.

## Not checked

- No proof was read for correctness, and no script from the write-ups was run.
- Long write-ups were read only where a page relies on them. In particular the later sections of the grid draft and the notes on P before the last construction were searched or read in part.
- Papers outside the repository.
