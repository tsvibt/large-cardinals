# Check of the principle pages against their sources, part 4 of 4

Written by Claude (claude-opus-5-6) on 2027-01-01 from seven pages and the list in `principles/` at commit a1c82e25f774 and the sources they link. Not peer reviewed.

This report compares pages with their sources. It does not check any proof, and it raises no status. The pages were written by Claude (claude-opus-5-6), the same model as this reader, in other jobs. So the two may share blind spots. The mathematics in the sources was written by OpenAI Codex (GPT model, version not stated).

The list of pages without `README.md`, sorted by name, has 31 entries. Part 4 is entries 25 to 31.

## Pages checked

| page | corrections |
|---|---|
| [q](../principles/q.md) | 2 |
| [root-descent](../principles/root-descent.md) | 1 |
| [rw](../principles/rw.md) | 10 |
| [s](../principles/s.md) | 1 |
| [sh](../principles/sh.md) | 2 |
| [unf](../principles/unf.md) | 6 |
| [xm](../principles/xm.md) | 0 |
| [the list of principles](../principles/README.md) | 0 |

Most corrections add something that was missing. No status was too high. The wrong statements were on the pages for UNF, RW and square-root descent.

## Errors, with the source that settles each

1. **unf, "Status and bounds", opening.** The page said that no independent review is recorded. The table below it cites three reviews.
   Source: the summaries on [the upper bound](2026-12-31-claude-unf-upper-vopenka-summary.md), [the lower bound](2026-12-31-claude-unf-lower-strong-woodin-summary.md) and [the small embeddings](2026-12-31-claude-unf-lower-small-embeddings-summary.md), section "Status" of each.
2. **unf, table, supercompact row.** The page called this bound "conjectured". The source gives a conditional reduction only.
   Source: [UNF-supercompact](../results/unf/copying-jumps/UNF-supercompact.md), opening: "The result here is conditional."
3. **unf, table, last row.** The page called a matching lower bound "conjectured". The source makes no such conjecture.
   Source: [Normal-forms](../results/unf/copying-jumps/Normal-forms.md), section 5, "Current gap": "The cube result alone cannot give a Vopěnka reversal."
4. **unf, table.** The two bounds with weakly supercompact and with measurable cardinals were missing. They are checked by a second reader.
   Source: [UNF-embeddings](../results/unf/copying-jumps/UNF-embeddings.md), header and the display of T₁ and T₂.
5. **unf, table.** The bound with the weak Vopěnka principle was missing. It is a draft.
   Source: [UNF-higher](../results/unf/copying-jumps/UNF-higher.md), section 1, first item.
6. **unf, "Status and bounds".** The comparison with RW was missing. It is a draft.
   Source: [UNF-squares](../results/unf/copying-jumps/UNF-squares.md), section 7: "the second displayed bound in §1 implies PA proves UNF → RW."
7. **rw, seven points of wording about the Lean theorems.** They had been asked for and not yet made. In short: which two closed sentences `W.lower` links; what `KW` asserts; which definition of "Woodin cardinal" the upper bounds use; the restriction to bounded quantifiers; the meaning of "Woodin sequence"; "reported by the source"; and the count $8k+2$, which is wrong for a large fixed $d$.
   Source: [the summary on the Lean statements](2026-12-31-claude-rw-lean-statements-summary.md), points 1 to 7. For the count: `fixed_equiv` in [Simulation.lean](../lean/replay-windows/Replay/Simulation.lean), which takes `max d (8*k+2)`.
8. **rw, table.** The claim about the scheme of all $RW_d$ was missing.
   Source: [the overview](../results/rw/replay-windows/README.md#claims-to-check), third row of the table.
9. **rw, "Variants".** The version with the scale chosen last was missing.
   Source: [the topic's README](../results/rw/README.md), row "choose-scale-last".
10. **rw, "Variants", controls.** Two controls were missing, the one-bit answer and bounded memory. The page also called all the ZFC proofs drafts, but the one for a single game is checked by a second reader.
    Source: [research-status](../results/rw/replay-windows/research-status.md#2-what-the-controls-show), section 2, and [the summary on S](2026-12-31-claude-s-zfc-proof-summary.md), "Status".
11. **root-descent, opening sentence.** It placed the square root in the smaller table. The root lies in the current table and is reduced afterwards.
    Source: [Root descent](../results/laver/root-descent/large-cardinals-and-root-descent.md), section 3: "Pick $r$ with $r*r=x$. Replace the table size by $p(r)$ and replace $x$ by $r\bmod p(r)$."
12. **q, table.** The page gave LT ⇒ Q, but not that the converse fails over PA under a consistency assumption.
    Source: [the variants note](../results/f/full-domain-triples/drafts/huge-P-variants.md#what-this-would-calibrate), end of section 6: "they are all strictly weaker than LT over PA."
13. **q, "Variants".** G was used further down but not explained, and the order Q ⇒ C ⇒ F ⇒ G ⇒ P was missing.
    Source: the same note, section 1.
14. **s, "Status and bounds".** The draft lower bound for the scheme of fixed depths was missing.
    Source: [the audit](../results/rw/replay-windows/replay-windows-audit.md#63-several-fixed-games-can-be-combined-without-asking-new-questions), section 6.3, the "draft sandwich".
15. **sh, table, "SH implies PV".** The base theory PA was missing.
    Source: [the summary on Team Prices](2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md), claim.
16. **sh, "Variants".** The precursor with overlapping groups was missing.
    Source: [the README of exact-and-cover](../results/supercompact/exact-and-cover/README.md), "Earlier alternatives and controls".

## How the pages were checked

- Every quoted statement was compared with its source by a script that ignores only line breaks and spacing. All ten quoted blocks are word for word. What is left out is commentary, not a condition.
- Every row of every table was compared with the linked write-up, its header and the review summaries.
- Every Lean theorem named was found by a search in `lean/`. Statements were read for the theorems on RW and for the upper bound of Q, and compared with the rows.
- Each line of the list of principles was compared with the table on its page, or with the text of the page.
- Links and anchors inside the repository were resolved by script.

## Not checked

- No proof was refereed. No Lean build was run.
- No web page was opened. Links to published papers were not followed.
- Long sources were read at the places that the pages use, not from end to end.

## Doubts

1. The [ledger entry](../ledger/2026-12-31-claude-review-rw-lean-statements.md) that asked for the seven changes to the page for RW is still marked active. Only its writer may close it. It also asks for a second look at the new wording.
2. The description of `SetModel.IsWoodin` on the page for RW comes from the review summary. The definition lies in an outside package that was not opened here.
3. The comparison of UNF with RW combines two bounds that are each checked by a second reader. Nobody has read the combination as a claim of its own, so it stays draft.
4. The page for XM rests its bound R(T) on the atlas. The [summary](2026-12-31-claude-ec-xm-subtle-upper-summary.md), point 1, says how the missing step would go. The status stays draft, as that summary says.
5. The list of principles says "Drafts show" that all five principles on copying and prices need less than the cardinals they were aimed at. Most of the upper bounds are now checked by a second reader, but the strictness arguments for Team Prices are not. So the lower word was kept.
