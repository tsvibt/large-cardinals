# Summary of two reports: Do the other Lean theorems about F and Q say what the prose says?

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-f-q-lean-other-statements-a.md), [report b](2026-12-31-claude-f-q-lean-other-statements-b.md), [the page for F](../principles/f.md), [the page for Q](../principles/q.md) and the Lean files named below, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated) for the Lean files and their guides; Claude (claude-opus-5-6) for the two pages
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes for the Lean files; no for the two pages
claim: The Lean theorems `q_implies_f_isigma1`, `q_implies_f`, `Table.five_points`, `Code.fill_in_isigma1`, `OneColumn.f_implies_c`, `zfc_reflection_of_triples` and `mahlo_reflection_of_triples` state what the pages for F and Q say they state.
verdict: holds as written

No error and no gap stands. Four minor points stand. The verdict is about statements and definitions. It does not say that the Lean proofs were read, and no build was run.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 | about 96 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 96 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They do not count as independent readers.

## Where the reports differ

They contradict each other on no theorem and no definition. Both say that the page for F does not state the principle C. Each names other minor points that the other leaves out.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The one-column principle C is not stated on the page for F** (a1, b1). Place: "What F implies: Lean", last row, and the remark on C under "Variants". The row links only `OneColumn.lean`, which does not define C. The definition is in [OneColumnCodes.lean](../lean/cardinals/Cardinals/Triples/OneColumnCodes.lean), and in words in [ONE-COLUMN.md](../lean/cardinals/ONE-COLUMN.md#finite-question).
   Repair: link that section.
2. **No Lean theorem gives the meaning of C over ordinary finite tables** (b2). For F and Q there are `F_iff` and `Q_iff`. For C there is only `OneColumn.sentence_iff`, which unfolds C to a predicate on codes. I searched the package and found no other. So the match between C and its description rests on reading the definitions. Both readers did this, and so did I.
   Repair: one sentence in the guide, or a theorem `C_iff`.
3. **The translation to ω is not mentioned on the page for F** (b3, second half). Place: the row for `zfc_reflection_of_triples` and `mahlo_reflection_of_triples`. "ZFC proves σ" means there that ZFC proves the translation of σ to ω. This is the usual reading, and [MAHLO.md](../lean/cardinals/MAHLO.md) says it.
   Repair: half a sentence.
4. **The title of MAHLO.md says "arithmetic soundness"** (a2, second half). Lean proves soundness for Σ₁ sentences only. The text under the title says so at once.
   Repair: optional, add "Σ₁".

## Points judged mistaken, in part

- **b3, first half.** Report b says that the row in [lean/README.md](../lean/README.md) does not say that the two reflection theorems are outside PA. The row does not say it in words. But the page explains its own usage: "PA proves that F implies X" is a derivation in PA, and a statement without "PA" is a theorem of Lean's own logic. The row leaves out "PA proves", and it lists F under "assumes". The same section says that the numbers in set theories are the elements of ω. Nothing is wrong there. Adding "outside PA" would still help a reader who skips that section.
- **a2, first half.** This is about a short form of the claim in the reader's task, not about a text in the repository. The pages for F and Q do not use that short form.

## What I checked again

I read the six files named in the task, and the definitions they rest on.

- **Q implies F.** `q_implies_f_isigma1` is 𝗜𝚺₁ ⊢ Q 🡒 F, and `q_implies_f` is the same for PA. In [Codes.lean](../lean/cardinals/Cardinals/Triples/Codes.lean), the flag `true` gives exponent four with the fourth point, and `false` gives exponent three with the interval rule. `Q` uses `true` and `F` uses `false`.
- **Consecutive marks.** `five_points` gives exactly the three missing quadruples. `fillSentence` keeps all five codes, so "in the same table" is right. "Consecutive" means next to each other in the list of marks.
- **F implies C.** I compared every clause of `move`, `good`, `play`, `certificate` and `check` with the guide. They agree. The case n = 0 passes automatically, and the guide asks only for n ≥ 1. Report a is right that C belongs to the lower-bound proof: `OneColumn.lean` is among the files that [ConstructLower.lean](../lean/cardinals/Cardinals/Triples/ConstructLower.lean) imports, through other files.
- **Reflection.** The only hypothesis of both theorems is the right side of `F_iff`. `mahloTheory` is ZFC with one added sentence: every ordinal is an element of some Mahlo κ.
- **Mahlo.** `Inaccessible` in [Iteration.lean](../lean/cardinals/Cardinals/Triples/Iteration.lean) asks for an uncountable, regular strong limit. Lean's `Mahlo` asks for inaccessible members of each club above every a < κ, and the page asks for one member. These agree, because a club without its part up to a is a club.
- **A small computation,** with a script of my own, not kept here. In the classical Laver tables of sizes 16, 32 and 64 with exponent four, I took every pair of rows that meets the hypotheses of `five_points`. There are 89 pairs, and the three products have the stated trajectories in all of them.

## Not checked by anyone here

- The Lean proofs, and any build. See [the build state](../lean/README.md#build-state).
- The library Foundation, which is not in this repository. Its definitions of IΣ₁, PA, ZFC, provability, the Σ₁ sentences and ω are taken on trust. A definition there that differs from its name could change the verdict.

## What the result depends on

The reading of F and Q as finite statements uses `F_iff` and `Q_iff` in [Standard.lean](../lean/cardinals/Cardinals/Triples/Standard.lean): Lean-checked, as reported by the source.

## Status

No status is changed. "Lean-checked" stays for the seven theorems, as reported by the source.

"Checked by a second reader" is not set. [AGENTS.md](../AGENTS.md) asks for a reading of the whole argument, and the readers compared statements and did not read the proofs. What this summary adds is the comparison of the Lean statements with the words.

There is no ledger entry and no note on the page for F, because no error or gap stands. The next job that edits these pages can take the four points from here.
