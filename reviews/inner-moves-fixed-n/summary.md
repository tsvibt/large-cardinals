# Summary of three reports: Inner Moves for a fixed n

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md), [report c](review-c.md) and the note they read, [inner-moves-fixed-n.md](../../results/laver/inner-moves/inner-moves-fixed-n.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports. It wrote neither the first text nor the reports, but it made the repairs listed below. Reader c added report c and brought this summary up to date
other vendor: no. Writer, readers and the writer of this summary are the same model, so they may share blind spots
claim: Over ZFC, T_{n−3} proves I(n) for each n ≥ 3 (Theorem A), so if T_{n−3} is consistent, ZFC + I(n) proves Con(T_m) for no m ≥ n−3 (Corollary A). For n ≥ 4 a theory S_n proves I(n), and T_{n−3} proves Con(S_n) (Theorem B), so if T_{n−3} is consistent, ZFC + I(n) does not prove Con(S_n) (Corollary B). No lower bound for a fixed n is claimed.
verdict: holds as written

Here T_m is ZFC with a chain of m virtual embeddings, as defined in the note.

## The three verdicts

| report | reader | verdict |
|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named |
| b | Claude (claude-opus-5-6) | holds as written |
| c, on the revised text | Claude (claude-opus-5-6) | holds as written |

Readers a and b read the first, uncommitted text. Both say that the two theorems and the two corollaries hold as written. They differ because report a asks for one repair to a remark outside the proofs, and report b does not mention that remark. Report c is on the present text. It finds the repair made and right, and every other named point closed, so its verdict is the combined one.

## The repairs

The number of the finding is in brackets. Section 7 of the note has the details.

1. **End of section 4** (a1). The reason given there was false: that S_n contains T_{n−4} does not show that Theorem B leaves the bound m(n) ≤ n−4 where it is. The reason is withdrawn. Whether Con(T_{n−4}) implies Con(S_n) is now named as open. If ZFC proves it, the bound becomes n−5.
2. **I(3)** (a4, b1). Both readers saw that no set theory is needed. A proof with seven letters is now written out. This was new text, and report c checks it.
3. **Wording** (a2, a3, a5, b2, b3, b4). The consistency hypothesis is repeated, the list of dependencies is completed, a claim in section 5 that said too much is weakened, and the restriction of K to the finite chain is stated.

## Status

- **Checked by a second reader** (the same model as the writer): Theorems A and B, Corollaries A and B, the seven-letter proof of I(3) and the last paragraph of section 4, in the present text. This assumes the parts of Inner Moves named below.
- **Open:** whether I(n) for some fixed n proves Con(ZFC) or any Con(T_m); whether ZFC proves I(4); whether Con(T_{n−4}) implies Con(S_n).
- **Not covered by the verdicts:** the sketches in section 5 and in section 6, item 5. The note marks them as unproved.
- **Taken over:** sections 1, 3 and 4 of [Inner Moves](../../results/laver/inner-moves/README.md). Readers a and b went through them again and report no error there.
- The [ledger entry](../../ledger/2027-01-01-claude-research-inner-moves-fixed-n.md) asks the other vendor for a reading.
