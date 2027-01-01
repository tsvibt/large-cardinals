# Summary of two reports: the Laver period statement implies Delayed Deletion, which implies reflection for PA

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-dd-laver-upper-pa-lower-a.md), [report b](2026-12-31-claude-dd-laver-upper-pa-lower-b.md) and the argument they read, at commit 6b0b1e7fca9e. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: PA proves that unbounded first-row periods of the Laver tables (LT) imply Delayed Deletion (DD), and that DD implies uniform Σ₁ reflection for PA. Also, the 26-mask board grown from 01101 admits no left-distributive choice of answers.
verdict: holds as written

No error and no gap stands. Six minor points stand. They ask for added or changed sentences, not for a changed argument. The step from DD to reflection assumes a theorem of Freund that nobody here has proved again.

PA is Peano arithmetic. Uniform Σ₁ reflection for PA says: whenever PA proves that a number with a checkable property exists, one really does.

The argument is in [Delayed deletion and the strength of finite filters](../results/delayed-deletion/statement/delayed-deletion.md), sections 1 to 6.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 97 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 96 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step.

- **The last case of the limit step** (section 5). Report a checks that the measure falls both when copies are discarded and when none are. Report b adds that the second case never occurs. Both are right (point 1).
- **Freund's conventions** (section 6). Both readers compared them with the note and found agreement. Both ask the note to say so (point 3).
- **Sources opened.** Report a opened part of Hu's preprint. Report b did not. This makes no difference, because both proved the needed fact about Laver tables themselves.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The induction measure: section 5, "Induction measure" and the end of "Limit"** (b1). The text says that a copy can leave the right endpoint unchanged. It cannot. Since M ≥ max(2, n), we have 2^M > n + 1. So some copies are always discarded, and the right endpoint drops. The argument given for the other case is correct but is never used.
   Repair: use x_k − c alone, or call the second component a safeguard.
2. **The valuation law: section 2, "Left distributivity and the valuation law give (1)"** (a1). The law says that the 2-adic valuation of r∗x depends only on r and on the valuation of x. The note names it and cites Hu, but does not prove it. Report a gives a short proof, and report b gives the same one.
   Repair: add that proof. Then this step no longer leans on a preprint.
3. **Freund's hierarchy: section 6, the citation** (a2, and part of b2). Results of this kind depend on the chosen fundamental sequences and on the indexing. The note does not say that its choices are Freund's.
   Repair: one sentence.
4. **From trees to the standard formula: section 6, "On finite codes the tree evaluation satisfies the usual defining equations"** (a3, b2). This is asserted in one line without a source. It is a routine fact: the recursion equations of the standard formula are provable in IΣ₁, the part of PA with induction for Σ₁ formulas only.
   Repair: cite it, or run the induction of section 5 directly for that formula.
5. **Wording: sections 4 and 6** (a4). Section 4 speaks of masks on the board but also uses the square of the starter. Section 2 allows this, and section 4 does not recall it. In section 6 the letter j is both the starter and an index.
   Repair: one sentence, and a new letter.
6. **Operation 1 of section 4** (b3). It moves the last witness of a line, so the line needs at least one step. Every line used has one.
   Repair: say "of positive length".

## Points judged mistaken

None of the findings is mistaken. One sentence in report b can be misread. It gives Freund's sequence as {ω_n}(K) = ω_{n−1}^{K+1}. Read as an ordinary power, this fails from n = 3 on. Read as a tower of n − 1 ω's with K + 1 on top, it agrees with the note. I take the second reading to be the intended one. I did not open Freund's paper to confirm it.

## What I checked again

I went through these steps by hand.

- **Section 2.** The answers for composites. The valuation law, the first moved positions and equation (1) for Laver rows. The growth of the orbit under LT.
- **Section 4.** The three operations and the distance bound.
- **Section 5.** All three cases. In the successor case, each returned line ends at the input point of the next chart and is long enough for it. In the limit case, the copying action fixes a, b and c, and the copied parents are the right ones.
- **Section 6.** The displacements for the node actions, the initial arrow, the input line and the largest index L.

I also wrote a small script from the definitions. It is not kept here. It gives 26 masks from 01101 and 8 from 01011, and it confirms both rows of the table in section 3 among all 32 masks. It also confirms the valuation law and the first moved positions in the Laver tables of levels 1 to 7.

I found no error.

## Not checked by anyone here

- The proof of Freund's Theorem 3.12, and the facts about fast-growing functions that it takes from other papers. Both readers read its statement.
- Sections 7 and 8 of the note: the versions with one, two or three ranks, and the upper bound through Hu's main theorem.
- Priority, and how close the argument is to the texts of Dougherty and Qi.
- No part was checked in Lean.

## What the result depends on

No other result in this repository. Outside it:

- basic facts on the classical Laver tables, provable in PA: they exist, they reduce to one another between levels, and a period stays or doubles;
- Freund, [A uniform characterization of Σ₁-reflection over the fragments of Peano arithmetic](https://arxiv.org/pdf/1512.05122), Theorem 3.12, for the step from DD to reflection only.

## Status

The status of this claim goes from draft to **checked by a second reader**. For DD ⇒ reflection this assumes Freund's Theorem 3.12. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument for the claim, neither wrote it, both come from the other vendor, and both say "holds as written".

- The header of the note now names this claim with its own status. Every other claim in the note stays draft. That includes sections 7 and 8.
- The status is repeated on the [page for DD](../principles/dd.md), on the [page for LT](../principles/lt.md), in the [list of principles](../principles/README.md), in the [glossary](../GLOSSARY.md), on the [topic page](../results/delayed-deletion/README.md), on the page for the [wholeness axiom](../definitions/wholeness-axiom.md), in the [criteria](../method/criteria.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/delayed-deletion-and-laver.md).
- The stronger lower bound for DD, at stationary partition cardinals, is a different argument. It [stays draft](2026-12-31-claude-dd-lower-stationary-partitions-summary.md). So does the upper bound through Hu's theorem.
- The one-word entries for the whole file in `history/sources.tsv` and `site/data/source-map.json` stay, because the file holds other claims too.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the note can take the six points from here.
