# Summary of two reports: the rank-transfer lemma for Delayed Deletion is false

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-dd-rank-transfer-counterexample-a.md), [report b](2026-12-31-claude-dd-rank-transfer-counterexample-b.md), [the note they read](../results/delayed-deletion/orbits-and-extraction/DD-transfer.md) and [its program](../results/delayed-deletion/orbits-and-extraction/check-DD-transfer.py), at commit 6b0b1e7fca9e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for the note and the program
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC proves that there is a countable ranked monoid of masks that has all the simultaneous transport laws and in which the proposed rank-transfer lemma fails: an obstructed row passes its obstruction neither to an answer nor to any row of lower rank. Every finite subset of this monoid lies in a finite submonoid that solves all its ordinary DD squares.
verdict: holds as written

No error and no gap stands. Six minor points stand. They ask for added or changed sentences, not for a changed argument.

Some words used here. A **mask** is a strictly increasing list of points of a well-order, followed forever by an end marker. A **row** is the set of all answers with one fixed left mask. A row is **obstructed** if the parts of its answers below ω cannot be chosen once so that they work for every larger finite set of right masks. The **lemma** was a proposed step from one fixed order of hugeness to a finite board. It said that an obstruction always passes to an answer, or at least to some row of lower rank.

The claim is about monoids with the listed laws. It does not refute DD. It does not say that the monoids built from a 2-huge cardinal behave like this one.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 96 percent for the lemma, 94 percent for finite submonoids |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 96 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. One finding is in both lists (point 1). Both name the same place as the likeliest home of a missed error: the computation with types in section 5, where one symbol stands for many values. Both tested that place with programs of their own and found no failure.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The lemma is never stated: opening paragraph, sections 1 and 7** (a2, b1). The reader must put its two forms together from several places. Report b adds a correct remark: ranks are well-ordered, so if any row is obstructed, one of least rank is, and descent to a lower rank fails there. So the obstruction in section 2 and the ranks already refute that form. Section 7 is needed for the form "to an answer" and to find the least row.
   Repair: state both forms in section 1 and add the remark.
2. **A third fact is used: section 2, "Until 3 is moved the only possible letters are cuts and masks fixing all natural numbers"** (b2). The two displayed facts do not exclude a generator that fixes 0, 1, 2, 3 and then moves a larger natural number. There is none: in the printed list, every low type that begins 0, 1, 2 and has a fourth entry moves 3.
   Repair: add this as a third fact.
3. **The order type of a block: section 3, the paragraph on E** (a1). The target block [ω+4, ω·2+4) has type ω+4, not ω. The map from offset r to offset 3r needs only the first ω places, so it still fits.
   Repair: give the right type.
4. **A missing case: section 5, "Adding a finite offset to an X"** (a3). The program also turns a value ω+j with j ≤ 18 into the symbol X when the offset carries it past ω+18. This happens, for example, at the entry ω+18 of the type with entries ω+7, ω+8, ω+9, ω+13, ω+16, ω+17, ω+18, d. It is sound for the reason given for X: the next anchor bounds the value.
   Repair: name this case.
5. **A missing reason: section 7, "This works because P_r maps to identity"** (b3). The reason is that P_r and the identity first differ at r, and L(r) = s. The first-difference law then gives T(P_r) = 1.
   Repair: add it.
6. **Scope: opening paragraph and section 9** (a4). The starter makes three passes. The general lemma is refuted. A version only for starters with more passes is not discussed. The note does say that its starter has three passes, and that the case of actual embeddings is open. So this is a wish for one more sentence, not a fault.

## Points judged mistaken

None.

## What I checked again

By hand: the obstruction of section 2, the exceptions (8) for the row of A, the projection argument and the classification of obstructed rows in section 7, and the place of each finding above. I did not write a third full report.

By computer, with a script of my own written from sections 2 to 4 (not kept):

- all 27 entries of the table in section 4, at one choice of the parameters (u = 9, t = 40), on sampled points: they agree with the block rule;
- for 1,500 random pairs of words and each of the rows A, E, F: products, first differences, and the forward and inverse laws hold at all sampled points.

I also ran the note's program. It prints the 60 types, 3,600 pairs, 315 dependencies, the layer sizes, and the finite board with 33 points and 144 masks that the note states. I used its list of types to confirm points 2 and 4.

Sampled points support the argument and do not replace it.

## Not checked by anyone here

- The proof in [DD-simultaneous.md](../results/delayed-deletion/orbits-and-extraction/DD-simultaneous.md) that a 2-huge cardinal gives a monoid with these laws. The claim does not use it. It is only the reason for the hypothesis.
- Whether an earlier text states the lemma with a further hypothesis that this monoid lacks.
- No part was checked in Lean.

## What the result depends on

No other result in this repository. The program beside the note is part of the argument: it computes the list of generators and their layers. Both readers read it and ran it.

## Status

The status of the claim goes from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The header of the note is the reference. It now gives this status to the claim of sections 1 to 8. The remarks of section 9 on masks generated from one starter stay draft, because they are not part of the claim. Both readers looked at them and found no fault.
- The lemma was already called **refuted**. The refutation is now by a checked argument. That 2-hugeness gives DD stays **open**.
- The status is repeated on the [page for DD](../principles/dd.md), on the [topic page](../results/delayed-deletion/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/delayed-deletion-and-laver.md#cardinalsdd-orbits-and-extraction).
- The header of the program and the one-word entries in `history/sources.tsv` and `site/data/source-map.json` still say "draft". They repeat what the source reported for each whole file.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the note can take the six points from here.
