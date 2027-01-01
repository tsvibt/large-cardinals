# Summary of two reports: Silver indiscernibles do not repair the upper bound for Delayed Deletion

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-dd-silver-repair-refuted-a.md), [report b](2026-12-31-claude-dd-silver-repair-refuted-b.md) and [the note they read](../results/delayed-deletion/upper-bound-attempts/DD-factor-gaps.md), at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: Assume 0♯, and take a finite-test family for DD whose starter is induced by an increasing map of Silver indiscernibles. If its set M of active points is finite and definable over L from the whole orbit, ordinals below the third orbit point and indiscernibles above the last one, then the starter makes at most two passes. If further indiscernibles may be named, and the retained maps preserve regular cardinals of L, then k passes need at least B(k)-1-k extra ones strictly between orbit points, which grows faster than every polynomial in k.
verdict: holds as written

No error and no gap stands. Six minor points stand. They ask for added or changed sentences, not for a changed argument.

Some words used here. **0♯** ("zero sharp") gives a special class of ordinals, the **Silver indiscernibles**, that no formula can tell apart inside L, Gödel's constructible universe. The **starter** is the mask that must be used k times, and its **orbit** u_0, ..., u_k is the path of the first position. A point is **active** if a retained map moves it to another visible point. An earlier note says that a finite M, with a rank that drops for answers, would give a finite board. The proposed repair was to make M finite by naming the orbit in its definition. B is the sequence with B(0)=1 and B(n)=B(n-1)+B(⌊(n-1)/2⌋).

The claim rules out one way to prove an upper bound. It does not refute DD. It does not rule out another starter or another use of 0♯.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 95 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 96 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step of the argument. One finding is in both lists (point 1). Two findings concern the same opening paragraph but name different missing conditions (points 2 and 3). Both name the step on cofinality at regular cardinals (section 4, fact 3) as one that carries much weight.

They differ on one count: report a speaks of ten rows in the table of section 4, report b of eight. The table has eight.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The marker as a parameter: section 4, the theorem and the Scope paragraph** (a1, b1). M depends on the marker s, and the list of allowed parameters does not mention s. The theorem is true as stated, because a definition that names any other ordinal is outside it. But a reader may take s for granted. Report b's example is right: if s = u_k + ξ, with ξ an indiscernible between u_2 and u_3, then s and the orbit define ξ. In the construction at issue the marker is an indiscernible above u_k, so the theorem applies there.
   Repair: say that s counts as a parameter, and that it must be Silver or definable from the listed parameters.
2. **Definability is missing: the opening "Status" paragraph** (b2). It says that the obstruction appears at three passes for arbitrary skips. It does not say there that M must be definable from the named parameters. The theorem says it.
   Repair: add the condition. Pages that quote the result should keep it.
3. **Regularity is missing: the same paragraph, last sentence** (a3). The growth statement needs the assumption that retained maps preserve regular cardinals of L. The theorem and section 7 say so.
   Repair: add the assumption.
4. **A missing bound on k: section 4, "Applying these facts", the sentence on the shift through consecutive indiscernibles** (a2). It needs k at least 3, since it uses the gap between u_2 and a visible u_3.
   Repair: add "for k at least 3".
5. **A fact used in a more general form: section 4, fact 2** (b3). The text states only for shifts of a tail that ordinals below the first moved indiscernible stay fixed. Fact 2 uses this for every increasing index map that is the identity below a given index. This is true and standard.
   Repair: state the general form once.
6. **An unused condition: section 4, fact 2, last sentence** (b4). The condition σ(z) ≥ H^r(u_0) is not needed for the conclusion.
   Repair: drop it.

## Points judged mistaken

No finding is mistaken. The only slip is the "ten rows" in report a, named above. It does not touch its verdict.

## What I checked again

By hand, in the note itself: the place of each finding above; the factor lemma, with its order of quantifiers; inequality (5) and the separation of leaves in section 3; the four facts of section 4; and how the two parts of the theorem follow, including the case where only the set J_y is definable. I found no further problem. I did not write a third full report.

By computer: the eight rows of the table, and the identity that the sum of (4) is B(k)-1 for those k. All agree.

## Not checked by anyone here

- The standard theory of Silver indiscernibles is used as known. No reader opened the cited section of Martin's book. Goldberg's cited answer could not be opened. The note proves the case of it that it needs, and both readers checked that proof.
- Theorem 1 of [DD-terminal-intervals.md](../results/delayed-deletion/upper-bound-attempts/DD-terminal-intervals.md), which says why a finite M is wanted. The claim does not use it.
- The script in the appendix of the note was not run. It concerns section 5 only. Both readers tested parts of section 5 with their own scripts.
- No part was checked in Lean.

## What the result depends on

- For its truth: the existence of 0♯, which is an assumption of the theorem, and the standard theory of Silver indiscernibles. No other result in this repository.
- For its meaning as a failed repair: Theorem 1 of [DD-terminal-intervals.md](../results/delayed-deletion/upper-bound-attempts/DD-terminal-intervals.md) and the construction in section 6 of [DD-fixed-hugeness.md](../results/delayed-deletion/upper-bound-attempts/DD-fixed-hugeness.md). Both are drafts.

## Status

The status of the claim goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The header of the note is the reference. It now gives this status to the theorem of section 4, with its argument in sections 1 to 4. Sections 5 and 6 stay draft, because they are not part of the claim. Both readers followed them and found no fault.
- The proposed repair is **refuted** in the stated form: for three or more passes, no finite M has a definition of the kind named in the claim.
- The status is repeated on the [page for DD](../principles/dd.md), on the [topic page](../results/delayed-deletion/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/delayed-deletion-and-laver.md#cardinalslaver-tables-and-wholeness).
- The one-word entries in `history/sources.tsv` and `site/data/source-map.json` were left alone. They repeat what the source reported for each whole file.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the note can take the six points from here.
