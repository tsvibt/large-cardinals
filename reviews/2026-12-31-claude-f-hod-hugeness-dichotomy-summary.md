# Summary of two reports: F gives soundness for superhuge cardinals, or for a theory in which the HOD Hypothesis fails

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-f-hod-hugeness-dichotomy-a.md), [report b](2026-12-31-claude-f-hod-hugeness-dichotomy-b.md) and the file they read, [hod-and-hugeness](../results/f/hod-and-hugeness/README.md), at commit f06dc310cabe. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: (1) T_\* with the HOD Hypothesis proves that there is a transitive set model of S, where S is ZFC with a proper class of superhuge cardinals. (2) PA proves: R(T_\*) implies R(S) or R(T_\* + the HOD Hypothesis fails). (3) PA + F proves R(S) or R(T_\* + the HOD Hypothesis fails), without saying which. R(T) says that every Σ⁰₁ sentence proved by T is true.
verdict: holds as written

Parts 1 and 2 use only the definition of T_\* and published theorems. Part 3 is conditional. It assumes that PA + F proves R(T_\*), which rests on a chain of drafts and on lemmas of a preprint by Hu. No error and no gap stands. Five minor points stand. They ask for a sentence or a citation each.

In the file, part 1 is display (1), part 2 is the display in section 4 before (7), and part 3 is display (2). The argument is in sections 1 to 4. Sections 5 and 6 hold a second, separate approach, which these reports do not cover. Line numbers below are those of the commit named above. The new status header has since moved the lines down by two.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | confidence, parts 1 and 2 |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 95 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 95 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

Neither reader gives a figure for part 3.

## Where the reports differ

They contradict each other on no step. Three minor points are common to both. Report b alone objects to the words "arithmetic soundness". Report a alone asks for a reason in step 2 of section 3.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **V_a sees many extendible cardinals: section 1, line 64** (a1, b1). The text goes from "extendible is Π₃" and "V_a is Σ₃-correct" to "V_a sees a proper class of extendibles". This does not follow from those two facts alone, because "there is an extendible above α" is Σ₄. The facts already in the paragraph repair it. Take extendible d < d′ from clause 1, with d > α. V_{d′} is Σ₃-correct, so it sees d as extendible. V_a ≺ V_{d′} gives an extendible above α in V_a. Σ₃-correctness of V_a makes it extendible in V. I checked this repair.
2. **"Unconditional disjunction": line 23** (a2, b3). The word means only that the HOD Hypothesis is not assumed. Display (2) still depends on the earlier drafts, as the paragraph "Status" in line 35 says. Repair: say so in line 23.
3. **"Arithmetic soundness": line 31** (b2). Only the truth of provable Σ⁰₁ sentences is meant and proved. Line 9 defines R this way, so nothing false is claimed. Repair: write "Σ⁰₁ soundness".
4. **The name of the hypothesis: section 1, line 66** (a3, and the first half of b4). Both readers report that the cited paper of Woodin, Davis and Rodríguez calls this statement the "HOD Conjecture" (Definition 11). Repair: one clause. Both also report that the web address given in line 274 did not answer, and that the [arXiv version](https://arxiv.org/abs/1605.00613) has the same theorem numbers. I did not open the paper.
5. **The ultrafilter criterion for huge cardinals: section 3, line 155** (half of a4, and the second half of b4). The text calls the conditions "usual" and gives no source. The criterion is standard. Repair: one citation.

## Point judged mistaken

- **That j is the identity on all of V_{ā+1} of N is an unstated fact** (the other half of a4). Line 139 states it for every x in V_{ā+1} of N, and gives the reason that this rank is below the critical point r. That an elementary map between ranks fixes every set of rank below its critical point is standard. No repair is needed.

## What I checked again

I went through these steps by hand. I did not read the whole proof again as a third reader.

- **Section 2, agreement lemma (5).** The preimage X̄ has rank at most ā, which is below τ̄, so (4) applies to it. Its image is bounded below a because a is regular and the set has size below δ. The bounded piece of X lies in N₀ by agreement below a. No agreement of the two ranks above V_{a+1} is used.
- **Section 3, step 1.** The first missing set is defined from t and B_t alone, so clause 2 puts it in B_t. I compared clause 2 with the definition of T_\* in [the source](../results/f/columns-and-reflection/F-truth-above-the-image.md), section 4. It is there.
- **Section 3, step 2.** C is a subset of V_a of N, so j(C) is defined and lies in N by (6). The fiber of j(C) at x is π_t(j̄(x)). The step does not assume that j is in N.
- **Section 3, step 3.** The critical point r stays fixed while the bound β varies, so r is superhuge in N_\* and not only huge.
- **Section 4.** Two false Σ⁰₁ sentences, one from each theory, give one false Σ⁰₁ theorem of T_\*.
- **A possible conflict.** The families B_t have size t, so HOD has at most a subsets of a, and its successor of a is below the true one. Report b asks whether this conflicts with the HOD Hypothesis. I agree that it does not do so through the test used here, which concerns only singular cardinals.
- **The example in section 1.** I computed the table of size 32. Row 17 sends level 0 to 1 and level 1 to 2, and the rows 17, 13, 3, 2 serve the four triples.

## Not checked by anyone here

- That PA + F proves R(T_\*). The [summary for T_\*](2026-12-31-claude-f-lower-t-star-summary.md) says "holds as written" under the assumption of the earlier chain. For [part 1 of that chain](2026-12-31-claude-f-lower-two-copies-columns-summary.md) the verdict is "holds with repairs named".
- The published theorems themselves. Both readers compared Theorems 19 and 21 of Woodin, Davis and Rodríguez with their use.
- Sections 5 and 6 of the file, and what section 7 says about them.

## Status

Parts 1 and 2 go from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". These two parts rest on no proof that is a draft here. They take only the definition of T_\* from one.

Part 3 stays **draft**, and so does display (7). Both need R(T_\*) from F. The repairs in the two-copies draft are not yet made and read again. The other lower bounds of this chain were kept at draft for the same reason. The rest of the file also stays draft.

- The header of the file names the two parts with their own status.
- The status is repeated on the page for [F](../principles/f.md), on the [topic page](../results/f/README.md), and in a dated note in the [history of the line](../history/lines/f.md#cardinalsf-hod-and-hugeness).
- The one-word entries for the whole file in `history/sources.tsv` and `site/data/source-map.json` are unchanged, because the file holds other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the file can take the five points from here.
