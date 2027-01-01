# Check of the principle pages against their sources, part 1 of 4

Written by Claude (claude-opus-5-6) on 2026-12-31 from eight pages in `principles/` at commit 5b7e3e5461fa and the sources they link. Not peer reviewed.

This report compares pages with their sources. It does not check any proof, and it raises no status. The pages were written by Claude (claude-opus-5-6), the same model as this reader, in other jobs. So the two may share blind spots. The mathematics in the sources was written by OpenAI Codex (GPT model, version not stated).

The list of pages without `README.md`, sorted by name, has 31 entries. Part 1 is the first eight.

## Pages checked

| page | corrections |
|---|---|
| [3q](../principles/3q.md) | 2 |
| [arrows](../principles/arrows.md) | 0 |
| [bj](../principles/bj.md) | 0 |
| [bm](../principles/bm.md) | 1 |
| [cd](../principles/cd.md) | 0 |
| [cs](../principles/cs.md) | 2 |
| [dd](../principles/dd.md) | 3 |
| [deletion](../principles/deletion.md) | 0 |

## Errors, with the source that settles each

1. **cs, "Variants", the entry for EC.** The page said that the open question is whether EC leads back to CS. The sources leave a different question open: whether the original return-map principles lead back to EC.
   Source: [the README of exact-and-cover](../results/supercompact/exact-and-cover/README.md), "What the proofs claim": "The reverse implications from the originals to the rank versions and a separation of the two versions remain open." The atlas says of CS: "Reversal to Rank remains open."
2. **dd, "Status and bounds", the row on strongly uplifting cardinals.** The row did not mention that two readers have read this bound, or that it rests on Hu's preprint. The status stays draft.
   Source: [the summary for that bound](2026-12-31-claude-dd-lower-strongly-uplifting-summary.md), "Status", which asks for this link.
3. **dd, "Refutations and dead ends", left-distributive choice of answers.** The page gave no status beyond "refuted", so its opening made it a draft. It is checked by a second reader.
   Source: the header of [Delayed deletion](../results/delayed-deletion/statement/delayed-deletion.md), which names the 26-mask board of section 3 as part of the checked claim.
4. **dd, opening.** The page said that only the table of bounds and the list of refutations have claims that are not drafts. Three equivalent forms and one variant are checked as well.
   Source: [the summary on equivalent forms](2026-12-31-claude-dd-equivalent-forms-summary.md), "Status".
5. **3q, "Known problems".** The page takes over the lower bound of RW but did not mention the gap in it. The status was already draft, which is right.
   Source: [the summary on equivalent forms of RW](2026-12-31-claude-rw-equivalent-forms-summary.md), point 4, and [the summary on the lower bound](2026-12-31-claude-rw-lower-one-woodin-summary.md), gap 1.
6. **bm, "Variants", the proposed experiment.** The page kept repeated rows only for the point maps.
   Source: [Boolean matrix copies](../results/rw/replay-windows/precursors/woodin-matrix-copies.md), section 9, "Next experiment": "only for the rows of the point maps and their Boolean combinations".
7. **cs, "Known problems", sources that differ by date.** The page said that the upper proof "needs" more than one supercompact cardinal.
   Source: [Every subset is a copy](../results/supercompact/exact-and-cover/common-source.md), opening: "The upper proof uses more than one supercompact".
8. **3q, "Variants".** The page called the two-level version the longest. The note on three levels is longer: 28,270 bytes against 24,648.
   Source: the two files, [README](../results/rw/three-questions/README.md) and [UNIFORM](../results/rw/three-questions/UNIFORM.md).

## What was checked, and how

- **Statements.** A small script compared every quoted paragraph on the eight pages with the linked files, ignoring line breaks, emphasis and heading marks. All agree except one display on the page for Deletion, which the script could not match because it starts a line with a mark. I compared that one by eye, and it agrees. I then read each quotation beside its source for omitted conditions. None is missing.
- **Definitions, origins, bounds, variants.** Read against the linked write-ups, the topic pages under `results/`, the atlas entries and the review summaries.
- **Lean.** None of the eight pages names a Lean theorem. The page for 3Q says that the Lean results on RW do not cover it, and links the Lean guide for RW. The pages for BJ, CD and CS have a row that says "none".
- **Links.** Every link to a file in the repository, and every heading it points to, exists. Links to outside sites were not opened.

## Doubts

- **3q, the upper bound.** Equivalence with RW over PA is checked, and so is the upper bound for RW from infinitely many Woodin cardinals. Together they give the upper bound for 3Q. The summary on equivalent forms leaves that row at draft, because no report judged it. I left it so. A short second look could raise it.
- **3q, the changing referee.** The page says that all forms listed are argued to be equivalent over PA. The note on the referee says only "an equivalent finite question" and does not name PA. The translation is finite and short, so I left the sentence.
- **cd.** The comparison of terms is not stated on the page, which says so. A reader needs Taranovsky's section 8.1. I did not open it.
- **deletion.** The chain from a Vopěnka cardinal to D is accepted as written by both readers, but the verdict also covers JI. The page keeps it at draft, as the summary asks.
- **dd, the enlargement conjecture.** It is called refuted by an argument that is itself a draft. The page says both.

## Not checked

- No proof was read for correctness, and no script from the write-ups was run.
- Long write-ups were read only where a page relies on them. In particular the route guide for DD, the notes on hugeness and the notes on the shape of four-pass orbits were searched or read in part.
- Papers outside the repository.
