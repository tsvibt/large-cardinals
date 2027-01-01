# Summary of two reports: the order of the variants of F, the growth of their tables, and the comparison with the Laver period statement

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-f-variants-and-growth-a.md), [report b](2026-12-31-claude-f-variants-and-growth-b.md) and the two files they read, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: (1) For the statements about every number of marks, Q ⇒ C ⇒ F ⇒ G ⇒ P. (2) No primitive recursive function bounds the size of the tables for Q, C, F or G. (3) Assuming Theorem A of Hu's preprint, PA proves that the Laver period statement LT implies Q and F, and PA proves neither converse if ZFC with one 2-huge cardinal is consistent. (4) A table with 28 elements satisfies F but not C on the same four marks.
verdict: holds as written

No error and no gap stands. Four minor points stand. They ask for a sentence each, not for a changed argument. Two further points are mistaken, or mostly so.

The files:

- **the variants note**: [huge-P-variants.md](../results/f/full-domain-triples/drafts/huge-P-variants.md), sections 1 to 5 and the end of section 6
- **the audit**: [F-upper-bound-audit.md](../results/f/full-domain-triples/reports/F-upper-bound-audit.md#lt-comparison-and-limits), section "LT comparison and limits"

## The two verdicts

| report | reader | verdict | errors | gaps | minor | confidence, implications | growth | LT, given its inputs | 28 elements |
|---|---|---|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 98 percent | about 96 percent | about 98 percent | about 99 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 | about 97 percent | about 96 percent | about 96 percent | over 99 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step.

- **Findings.** Four subjects are in both lists: the loss of marks for Q, the base theory of the chain, the comparison with LT for statements other than F, and the remark on strictness. Only a asks which theory is assumed consistent. Only b asks why the copied steps stay below the top level.
- **The number of maps.** Report a says that exactly one endomorphism moves 0 to 1 to 2 to 4. Report b says that four move 0 to 1 to 2. Both are right, and both agree with the table in the note.
- **Examples.** Both checked the small examples of section 2 with programs of their own. Neither checked the last bullet there, on tables with 2,226 and 6,859 labels. The claim does not use it.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **Marks lost on the way from Q: the variants note, section 5, end of "Why this dominates every primitive recursive function"** (a1, b1). The text describes only the thinning from F to G, and then concludes for all four statements. Repair: a table for Q with k marks gives one for G with ⌊(k − 1)/2⌋ marks that is no larger. The majorant "through 2k + 2" in the text already covers this.
2. **No base theory for the chain: the variants note, sections 1 and 4** (b2, first half of a4). Repair: say that the steps are finite checks and inductions on finite lists, so PA proves them. The audit says this only for the direct step from Q to F.
3. **LT and the statements other than F** (a2, b3). The variants note, end of section 6, draws the conclusion for every candidate without the step from one proof of "for every k" to each single number. The audit writes that step out, but only for F. Repair: a pointer, and the remark that the argument uses only two things. The statement has the form "for every k there is a checked table", and the set theory proves it.
4. **Strictness on the principle page: [F](../principles/f.md), section "Variants"** (b5, second half of a4). "No arrow is known to be strict except where P is concerned" names no base theory. What is shown separates P from G over primitive recursive arithmetic, if that theory proves P. That this theory proves P is still a draft; see the [page on P](../principles/p.md). Nothing shows that PA fails to prove P ⇒ G. Repair: name the theory. This is a point about the page, not about the argument.

## Points judged mistaken

- **Which theory is assumed consistent: the variants note, end of section 6** (a3), for the most part. The sentence just before says that T_H "would prove its own consistency", so the assumption meant is the consistency of T_H. T_H is ZFC with one axiom for each finite order of hugeness. Report a is right that the audit needs less: the consistency of ZFC with one 2-huge cardinal. The note is correct without that.
- **Copied steps below the top level: the variants note, section 5** (b4), for the most part. Copying rule 1 says that the row takes the current end "at most to the next bound", and a bound in a chain is a level below the top. Rule 2 says "append the same way". So the reason is there, though not as a separate remark.

## What I checked again

I went through these steps by hand.

- **Q implies C.** A cut label p at level d kills level d, so p∗v = e, and L_p L_v = L_p follows from distributivity. On the set B, the third and fourth iterates agree. The equation U_d L_y = L_y U_(d₀) = U_(d₀) gives the same row for every later mark. Two spare marks are enough.
- **F implies G.** The row u = t∗x keeps a and b, and u(c) < u(q) = t(x(p)) < t(q) = d.
- **The nested induction.** The lists for the next lower index satisfy all three hypotheses. The crossing row carries the new chain to the base z_j, beyond the old end. The descent starts with the right number of marks, and gives 5 levels for four marks and 257 for five.
- **Domination.** D_j(2t) ≥ 2H_(j−1)(t) for t ≥ 4, by the induction stated, and the input at any fixed j passes 2k.
- **No converse.** If PA proved F ⇒ LT, then ZFC with one 2-huge cardinal would prove LT, hence the consistency of T_H, hence its own. The same argument works for Q.

I also wrote a short program of my own for the 28-element table. It confirms the omitted labels 1, 5, 9 and 17, all distributive laws, the comparison, the four unique witnesses, the test of F for row 25, and the 32 endomorphisms that fix e. Four of these move 0 to 1 to 2. Only the one with 25 ↦ 2 and 2 ↦ 12 moves 2 to 4, and its cut equals no row. The values 18 and 26 are right.

I found no error.

## Not checked by anyone here

- The proof of Theorem A in Hu's preprint. Both readers compared its statement with the use made of it.
- The witnessing theorem for primitive recursive arithmetic, and other standard facts on the fast-growing functions H_i, beyond the sketch in the note.
- The last bullet of section 2, and the remarks on priority in section 7.
- Any Lean file.

That ZFC with one 2-huge cardinal proves Q was not checked again in these reports. It has [its own summary](2026-12-31-claude-f-tree-algebra-summary.md) and is checked by a second reader.

## Status

The status of claims (1), (2) and (4) goes from draft to **checked by a second reader**. Claim (3) goes from draft to **checked by a second reader, assuming Theorem A of Hu's preprint**, which is not checked here. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The argument rests on no draft of this repository.

- The headers of both files name these claims with their own status. For the variants note the older status was reported by the source for the whole note. The other claims of the audit keep their status.
- The status is repeated on the pages for [F](../principles/f.md) and [Q](../principles/q.md), in the [list of principles](../principles/README.md), on the [topic page](../results/f/README.md), and in a dated note in the history of [the program](../history/lines/measurable-woodin-and-others.md#cardinalsfull-domain-triples-program).
- Other write-ups repeat the comparison with LT in their own words, for example [F and hugeness explained](../results/f/f-and-hugeness-explained/README.md). They were not read here and keep the status draft.
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` are unchanged, because the files hold other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the points from here.
