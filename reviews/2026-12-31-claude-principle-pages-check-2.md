# Check of the principle pages against their sources, part 2 of 4

Written by Claude (claude-opus-5-6) on 2026-12-31 from eight pages in `principles/` at commit 5b7e3e5461fa and the sources they link. Not peer reviewed.

This report compares pages with their sources. It does not check any proof, and it raises no status. The pages were written by Claude (claude-opus-5-6), the same model as this reader, in other jobs. So the two may share blind spots. The mathematics in the sources was written by OpenAI Codex (GPT model, version not stated).

The list of pages without `README.md`, sorted by name, has 31 entries. Part 2 is entries 9 to 16.

## Pages checked

| page | corrections |
|---|---|
| [ds](../principles/ds.md) | 0 |
| [ec](../principles/ec.md) | 1 |
| [et](../principles/et.md) | 4 |
| [f](../principles/f.md) | 6 |
| [fc](../principles/fc.md) | 0 |
| [fp](../principles/fp.md) | 1 |
| [gw](../principles/gw.md) | 0 |
| [ji](../principles/ji.md) | 4 |

Most corrections add something that was missing. The wrong statements were on the page for JI.

## Errors, with the source that settles each

1. **ji, "Known problems", first item.** The page said that neither the upper argument nor its repair has an independent check. Two readers have read both. They found that one sentence of the argument is false as written, and that the later note proves the lemma correctly.
   Source: [the summary on Deletion and JI](2026-12-31-claude-deletion-ji-upper-vopenka-summary.md), opening and point 1. The false sentence is in [Jumps](../results/program/quantifier-tradeoffs/Jumps.md), paragraph "Short domains": "If $A_h\le M$, then $f(A_g)=A_g$ since any moved image exceeds $A_f>B_g$."
2. **ji, table, "Finite UNF implies it".** The page gave the kind "conjectured". The source makes no conjecture.
   Source: [Jumps](../results/program/quantifier-tradeoffs/Jumps.md), opening: "The reverse implication from finite UNF is open here."
3. **ji, table, first row.** The page named a repaired step, but not that readers had found an error.
   Source: the same summary, opening.
4. **ji, table, "It implies finite UNF".** The base theory was missing. It is ZFC.
   Source: [Jumps](../results/program/quantifier-tradeoffs/Jumps.md), opening: "Paper argument in ZFC."
5. **f, "Status and bounds", opening.** "No proof of F in ZFC alone is known" can be read as leaving such a proof possible. If ZFC is consistent there is none.
   Source: `f_implies_con_zf` in [InnerConsistency.lean](../lean/cardinals/Cardinals/Triples/InnerConsistency.lean).
6. **f, "What suffices for F".** The order of the sufficient hypotheses was missing. It is checked by a second reader.
   Source: [the summary on that order](2026-12-31-claude-f-upper-strength-order-summary.md), claim and "Status".
7. **f, "What suffices for F".** The page gave LT ⇒ F but not that the converse fails over PA, under a consistency assumption.
   Source: [upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), "LT comparison and limits": "This excludes the reverse implication assuming Con(S) and the imported LT theorem."
8. **f, "What F implies: paper".** The either-or result was missing.
   Source: [HOD and hugeness](../results/f/hod-and-hugeness/README.md), "Main conclusion", display (2).
9. **f, "Variants".** The walk versions were missing.
   Source: [compatible rows](../results/f/compatible-rows/README.md), section 4: "on taking universal closures $W_1$ is equivalent to $S_{\rm mix}$ and $W_*$ to F".
10. **f, "Review notes" and "Known problems".** Four reviews were not mentioned. All say "holds as written" under assumptions and keep the status draft.
    Sources: the summaries on [an extendible above an almost huge cardinal](2026-12-31-claude-f-lower-extendible-above-almost-huge-summary.md), [exact structural reflection](2026-12-31-claude-f-lower-exact-structural-reflection-summary.md), [T_\*](2026-12-31-claude-f-lower-t-star-summary.md) and [the canonical model and its converse](2026-12-31-claude-f-canonical-model-converse-summary.md).
11. **et, "An equivalent description".** The three items had no status. They are drafts.
    Source: the header of [the conflicting trees note](../results/rw/conflicting-trees/README.md), which makes everything a draft except the claims it names.
12. **et, "Words used".** The quoted one-level version uses $T_{\rm int}$, which the page did not define.
    Source: the same note, "The principle".
13. **et and fp, tables, lower bound.** Both pages take over the lower bound of RW but did not mention the gap in it. The status was already draft, which is right. This counts as one correction on each page.
    Source: [the summary on equivalent forms of RW](2026-12-31-claude-rw-equivalent-forms-summary.md), point 4, and [the summary on the lower bound](2026-12-31-claude-rw-lower-one-woodin-summary.md).
14. **et, "Where it came from".** The step from Finite pile was missing.
    Source: [the atlas data](../site/data/catalog.js), the origin from FP to ET, called "Remove play".
15. **ec, "Variants".** Two entries of the topic's README were missing: overlapping groups and blocks of copying jumps.
    Source: [the README of exact-and-cover](../results/supercompact/exact-and-cover/README.md) and [Strength](../results/supercompact/exact-and-cover/Strength.md), section 7, "Other comparisons".

## How the pages were checked

- Every quoted statement was compared with its source by a script that ignores only line breaks and spacing, and then by eye. All eight are word for word. What is left out is commentary, not a condition.
- Every row of every table was compared with the linked write-up, the header of that write-up and the review summaries. No status on the eight pages was too high.
- Every Lean theorem named on the page for F was found under that name, and its statement was compared with the row.
- Links and anchors inside the repository were resolved by script.

## Not checked

- No proof was refereed. No Lean build was run.
- No web page was opened. Links to published papers were not followed.

## Doubts

1. [The page of results on F](../results/f/README.md) describes `f_implies_diagonalReflection` as reflection for ZF with one added sentence. [MAHLO.md](../lean/cardinals/MAHLO.md) and the Lean source give ZFC with one added sentence. The principle page follows the Lean source. The topic page was not changed.
2. Proposition 7 of Brooke-Taylor's paper is linked at page 4 of the PDF on the page for GW, and at page 3 in [the source note](../results/unf/copying-jumps/Vopenka-greedy-words.md). Which is right was not checked.
3. The page for GW leaves out one remark of its source, in section 10: GW for all m does not imply LT over PA, if ZFC with the finite huge scheme is consistent. This is a draft and uses Hu's Theorem A. It was not counted as an error.
4. The upper bounds of ET and FP stay draft, as the summary on equivalent forms says, although each of the two steps behind them has been read separately.
