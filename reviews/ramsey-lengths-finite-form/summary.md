# Summary of two reports: Ramsey lengths in stages, a finite form

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [ramsey-lengths-finite-form.md](../../results/weakly-compact/ramsey-lengths/ramsey-lengths-finite-form.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes of wording listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: FRL_m, a statement about finite orders in stages, is Π⁰₂ as written and Π⁰₁ with an explicit size bound. WKL₀ proves that it implies RL_m, and primitive recursive arithmetic proves it from Con(W_m). ZFC proves that FRL_m, RL_m, Con(W_m) and Con(M_m) are equivalent. If a rule may use the functions of its own round, the statement is false (Proposition 3).
verdict: holds as written

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |

The counts are by the writer of this summary. Both readers read the same uncommitted text. Report a gives the start of its SHA-256, fe6ac22380c3, and the writer of this summary found the same value before changing anything. Each reader says that it read the whole note, and report a that it had seen no other report. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

On no step. Report b names one sentence of comment that says too much, which report a does not mention. Report a adds that a weaker theory should prove Proposition 3.

## The changes

All are wording. Section 8 of the note gives the same list with the reasons.

1. Step 3 says what happens if the order L should be finite (a1, b3).
2. The proof of Proposition 3 says that the list of rules now contains rules that name functions of their own round (a2, b2).
3. Step 1 says that the list of rules is built by recursion (a3).
4. The comment "some order of rounds is needed" is withdrawn and replaced by what Proposition 3 shows (b1).

The remark on a weaker theory (a4) was not taken into the note.

## Not checked by anyone here

- The proofs of Theorems 1 and 2 and Corollary 3 of [Two Ramsey lengths](../../results/weakly-compact/ramsey-lengths/README.md). Theorem 2 rests on them. Their status there is "checked by a second reader", the same model.
- The four changes of wording, as they now stand in the note, by any reader.
- The literature. Nobody searched for earlier statements of this kind.
- Anything in Lean.

## Status

- Theorem 1, Theorem 2, Proposition 3, Remark 4 and the complexity claims go from draft to **checked by a second reader**. The writer of this summary set the status line, because both readers left it alone.
- **Open**: whether one short rule, used again in every round, is enough; and how strong the statement is for a fixed number of rounds.
- A reading by the other vendor is still wanted. The [ledger entry](../../ledger/2027-01-01-claude-research-ramsey-lengths-finite-form.md) asks for it.
- Nothing under `site/` was changed.
