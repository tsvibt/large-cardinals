# Summary of two reports: P, the huge triple principle, has an elementary construction

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-p-elementary-construction-a.md), [report b](2026-12-31-claude-p-elementary-construction-b.md) and the files they read, at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: (1) P is provable by finite induction, with a primitive recursive construction of the tables. (2) The least number w(k) of ordinary levels for k marks satisfies w(2) = 2 and w(k+1) = 1 + 2^(w(k)-1).
verdict: holds as written

No error and no gap stands. Seven minor points stand, all about wording. Three parts of findings are mistaken. The verdict does not cover section 5 of the construction, which makes smaller tables and is optional.

The files:

- **C**: [the construction](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md)
- **E**: [endpoints](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/endpoints.md)
- **L**: [lift](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/lift.md)
- **G**: [the generator argument](../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/generators.md), an earlier note that the proof uses

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 | about 96 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 97 percent |

Both are a little less sure of the statement about primitive recursive arithmetic: 94 and 95 percent. Both readers and the writer of this summary are the same model. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two findings occur in both lists: the missing table of correspondences (a2, b1) and the outline in section 6 (a5, b2). The others occur in one list only.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **Which equation replaces which program check: L, against G, sections 4 and 5** (a2, b1). G speaks of checks made by a program on a finite list. L proves them for every k, and mostly says so in passing. No single list exists. Repair: a short table. The prefix check is (5) of L. The three exceptional tags are in section 4 of L. Equations (6) of G are (9) and (10) of L. Equation (7) of G is section 7 of L. The first-image test is tightness, in sections 2 and 7 of L.
2. **Coinciding tags: E, section 3, the paragraph on X_p and Y** (a3). The argument is right but compressed. Repair: say directly that u∘p and K_v∘p are never the bottom jump, so equal labels give equal tags.
3. **Ordinary tags: E, section 5, last paragraph** (a4). The text shows that the value is well defined at the exceptional tags. It does not say why it is at the others. There the label determines its virtual index and its tag, by section 1 of E. Repair: one sentence.
4. **The formalization is an outline: C, section 6** (a5, b2). It is sound as an outline, but no derivation in primitive recursive arithmetic is written out. The size bound F must be increasing for the iteration. It clearly is, and the text does not say so. Repair: call it an outline, and add that remark.
5. **The order of the two inductions: C, section 3, and E, section 1** (a6). L uses the endpoint properties of the input table B. E proves them for the stages that L builds. There is no circle, but the order is spread over two files. Repair: state it once.
6. **Smaller tables: C, section 5** (b3). The claim that the endpoint proof carries over to them is made in a few sentences, without a list of the labels it needs. No reader verified it. Repair: give the list, or call the section a sketch.
7. **Older notes that call P open** (b4): [note 5](../results/huge/overlapping-triples/2026-12-26-huge-elementary-5/README.md), opening and section 7; [note 7](../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/README.md), opening; G, section 8. They were true when written. C supersedes them. Repair: a dated pointer at the top of each.

## Points judged mistaken

- **The top cut tag: L, section 4, first bullet** (a1). Report a says that the reason covers only the case where the endpoint is kept. But the same bullet says that the tag maps to the last cut "or to e", and section 1 of L sets K_∞ = e. So transport of the top cut includes the case where it dies. An added remark would be a courtesy.
- **The multiplier m** (part of a2). Report a says that it is not identified with the label R_j(P_j x). Section 3 of L does this: it writes h in the record notation of G, with that label as the left factor.
- **The predicate of the outer induction** (part of b2). Report b says that it is not written down. The last item of section 6 of C states it in words: the computed table passes the finite tests, with its computed marks and endpoint data. A formula would be clearer, but nothing is missing.

## What I checked again

I worked through these steps by hand. I did not write a third full report and ran no program.

- **E, section 3.** The tags u∘p and K_v∘p are never the bottom jump: a clipped row never sends 0 to the last level, and v > 0.
- **E, section 5.** An output can reach the last level only if 2^j = s. This gives the stated form of k and p. If v = 0, then p is the bottom jump by uniqueness. The factorization (3) holds when the endpoint is kept and when it is clipped.
- **L, sections 4 to 6.** Equations (7), (8), (13) and (14), with their flags. The smaller triangle in the proof of (12) has target m < i, so the induction ends.
- **C, section 4.** The chain count gives at least 1 + T_(k-2) levels for k ≥ 3. This agrees with the recursion and with the width that is built.
- **C, section 6.** The label count (s+n+4)m and the bound F.

I found no error in them. I read the parts of the older notes that the proof uses, and did not work through them again line by line.

## Not checked by anyone here

- Section 5 of C, and the tables in section 7 that are made with it.
- The source's own scripts and the six-mark certificate. Each reader wrote a separate program and ran it up to five marks. The largest table there has 6,859 labels. At that size distributivity was tested on random triples only.
- A formal derivation in primitive recursive arithmetic or in Peano arithmetic (PA). No part was checked in Lean.

## Status

The status of claims (1) and (2) goes from draft to **checked by a second reader**, assuming the parts of four earlier notes that the proof uses, which are drafts. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The four notes are [the first note on P, section 3](../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md), [note 4, section 4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-4/README.md), [note 5, sections 2 to 4](../results/huge/overlapping-triples/2026-12-26-huge-elementary-5/README.md) and G, sections 1 to 6. Both readers read these sections and found them correct. The notes have no report of their own, so their headers stay as they are.
- **The statement that the proof can be carried out in primitive recursive arithmetic, and so in PA, stays draft.** So does its consequence about Con(PA). Both reports find the outline sound. I did not raise it, because both also say that it is an outline. Section 5 of C stays draft too.
- The headers of C, E and L are changed. The status is repeated on the [principle page](../principles/p.md), in the [list of principles](../principles/README.md), in the [front page](../README.md), on the definition pages [huge](../definitions/huge.md) and [Peano arithmetic](../definitions/peano-arithmetic.md), on the [topic page](../results/huge/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/huge-extendible-supercompact-strong-vopenka.md).
- In `history/sources.tsv` the rows of E and L are changed. The row of C keeps its word, because C holds other claims too. So does its entry in `site/data/source-map.json`.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the seven points from here.
