# Summary of two reports: the one-column principle C does not give F back

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-f-one-column-separation-a.md), [report b](2026-12-31-claude-f-one-column-separation-b.md) and the three files they read, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all three files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA proves that for every r the finite principle C_(r+4) implies uniform arithmetic Σ⁰₁ reflection for PA with C_r, and that F implies every C_r. So PA proves that F implies reflection for PA with the one-column principle C. If PA with C is consistent, PA with C does not prove F.
verdict: holds as written

No error and no gap stands. Eleven minor points stand, some only in part. They ask for a clause or a sentence each, not for a changed argument. One point is mostly mistaken.

The files:

- **the separation note**: [F-C-separation.md](../results/f/columns-and-reflection/F-C-separation.md), whole
- **the finite construction**: [F-internal-C.md](../results/f/columns-and-reflection/F-internal-C.md), sections 1 to 6
- **the linear construction**: [F-linear-columns.md](../results/f/columns-and-reflection/F-linear-columns.md), sections 1 to 3

C asks for one list of levels and a number of moves on it. C_r is C with some extra marked levels. Both are defined in section 1 of the finite construction. This C is not the variant of F that is also called C on the [page of F](../principles/f.md).

## The two verdicts

| report | reader | verdict | errors | gaps | minor | confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | about 93 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | about 93 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step.

- **Findings.** The two lists do not overlap. Findings a5 and b5 concern the same passage, but different sentences of it.
- **Coverage.** Both read the same sections of the three files line by line. Neither counts sections 7 and 8 of the finite construction, or sections 4 and 5 of the linear construction, in the verdict. The claim uses none of them.
- **Computations.** Each reader ran a program on classical Laver tables. Both tested only the size argument in section 6 of the finite construction. Report b adds that those tables contain too few columns to test sections 3 to 5. So sections 2 to 5 of the finite construction and the whole separation note were checked by hand only.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **A missing condition on the height: separation note, section 1, item 4** (a1). The finite claim is proved for columns of height h ≥ 7, the condition of section 2 of the finite construction. The item does not repeat it. Nothing is lost, because open conditions have realizations of every height.
2. **The numeral of the program: separation note, section 5, end of the part on proof codes** (a2). Only names for 0 to r are introduced at the outset. The program in the halting assertion may have a larger number. The successor requests name it, and its chain of names is a finite list that can be realized together with the rest.
3. **Values of subterms: separation note, section 5, bounded formulas** (a3). One line of induction on the term should say that every subterm value has a name.
4. **Common realizations: separation note, section 3** (a4). The reason is given only in section 5: the stages at which the requirements were selected have a maximum, by induction in PA. The condition at that stage is open.
5. **Two cuts: finite construction, section 6, "Bounding k"** (a5). The first cut is at level t and keeps t levels. The second, two sentences later, keeps the levels through t. They should have different names.
6. **Spare data: finite construction, sections 2 and 3** (a6), in part. Two of the r+4 low marks are never used, and the text does not say so. It does say that spare columns are ignored.
7. **Words and maps: separation note, section 1, item 1, and section 5** (b1), in part. The finite construction says that an action is a word. Section 5 of the separation note speaks of a finite monoid, which is a monoid of maps. The link is in section 1 of the [two-copies draft](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md): keep one word for each map. A pointer is enough.
8. **The length of the chain: separation note, section 1** (b2). From C_(r+4)(n) one gets height n and n − 3 edges after T⁰. I recounted this: n − 2 moves give n − 2 edges from U, and the first of these leads to T⁰ after the last two moves.
9. **The rank of the third test: separation note, section 4, display (3)** (b3), in part. The rank is k + 1, and the bound h ≥ k + 2 rests on it. The text should say so. The other half of the finding is mistaken: the text does say that all numbers up to N are present throughout, and so i + 1 is admitted.
10. **The recursion for k: finite construction, section 6** (b5). It uses that the bound f grows in both arguments, because the cut table may have fewer generators and shorter families. One sentence is missing.
11. **A more exact pointer: separation note, section 5** (b6). The coding templates are in the [lower referee report](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), section "L3 continued", items 1, 2, 3 and 6.

## Points judged mistaken

- **A value for g: separation note, section 5** (b4), for the most part. Report b says that the structure must first give g(r,p,x) a value. The text treats the whole search in (2), with its bound, as one primitive recursive test. It says that PA proves the decider correct. PA also proves it total, and PA was verified for the structure just before. Only the word "total" is missing.

## What I checked again

I went through these steps by hand. I did not write a third full report, and I ran no program.

- **F gives C_r.** The count 5n + 3 + r + nr. The first two outputs of a move are b_j and M_j. The row for the next mark gives the bound (2).
- **Preparation, display (6).** Each use of (2) has an admitted input below the third mark of the triple. The equations survive actions that fix through B_h.
- **The new list, display (7),** with i = 1 separately. The reverse order of the columns D_i is needed.
- **The moves, displays (8) and (9).** The values PS_0 and PS_i, the competing rows, the bound for P², and the order of the intervals from one move to the next.
- **The charge to numerical support, display (11).** Every generator has its companion row. The one action J sends all intervals between T¹₀ and T¹₁. The row R fixes B and carries O between the two image points.
- **The size bound.** The erasing identity, the length of surviving words, and the recursion.
- **The decision lemma.** The action JQ keeps the first m edges visible, and its first k coordinates agree with the failing prefix.
- **Induction.** One action serves the three facts in the step from i + 1 to i. The image of coordinate k + 1 stays below Y_k.
- **The last step.** C_4 and C_0 suffice for the separation. The hierarchy at spacing four follows from (1) in the same way.

I found no error in them.

## Not checked by anyone here

- A formal proof in PA. The uniform coding was checked as text, against the templates in the lower referee report.
- Hu's preprint. Both readers found no step that needs it beyond what is proved in the files.
- The Lean proof of "F implies C". The paper proof of this step was read.
- Gödel's second incompleteness theorem was taken as known.
- Sections 7 and 8 of the finite construction, which give a stronger bound with set theory.

## Status

The status of this claim goes from draft to **checked by a second reader, assuming the coding templates in the lower referee report, which is a draft**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The separation itself also assumes that PA with C is consistent. That is part of the claim.

- The argument uses sections of two other drafts, and the table laws in section 1 of the two-copies draft. Both readers read those passages as parts of this argument and found that they hold.
- The header of the separation note is the reference. The headers of the finite and the linear construction name the sections that were read. Their other sections stay draft.
- The status is repeated on the page for [F](../principles/f.md), on the [topic page](../results/f/README.md), in the [list of investigations](../history/README.md), and in a dated note in [the history of F](../history/lines/f.md#cardinalsf-columns-and-reflection).
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` are unchanged. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.
- The [Lean note on C](../lean/cardinals/ONE-COLUMN.md) says that it is open whether PA proves that C implies F. If PA with C is consistent, this argument answers no. That note was not changed.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the points from here.
