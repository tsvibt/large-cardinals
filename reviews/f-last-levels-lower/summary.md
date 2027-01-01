# Summary of two reports: a lower bound for F that does not need the last levels below the third mark

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [f-last-levels-lower.md](../../results/f/partial-domain-variants/f-last-levels-lower.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports. It wrote neither the first text nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model, so they may share blind spots
claim: PA proves, as one sentence: if p codes a ZF proof of a Σ⁰₁ sentence s, and V_r (F with the last r levels below the third mark exempt) has a table with g(p) + m marks, where m ≥ 1 and 2^(m−1) ≥ r + 1, then s is true. So PA + V_r proves that ZF is consistent, and ZFC, if consistent, does not prove V_r. The same holds for the weaker statement S\* and for the forms E_n. This does not decide whether V_r implies F.
verdict: holds with repairs named

Both readers read the same uncommitted text (SHA-256 begins with dd52926b3926).

## The two verdicts

| report | reader | verdict |
|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named |
| b | Claude (claude-opus-5-6) | holds with repairs named |

The reports contradict each other on no step. Both say that the claim above holds as written, with Proposition 1, Lemmas 2 and 3, Theorem 4, Corollary 5(a) to (c) and Proposition 7. Both found, separately, that Corollary 5(d) was false as worded, with the same counterexample and the same repair. The claim above does not use 5(d).

## The repairs

The number of the finding is in brackets. Section 9 of the note has the details.

1. **Corollary 5(d)** (a1, b1). "No function that ZF proves total bounds f_r" is false and is withdrawn. It now says "no computable function", in the statement and in the proof. The counterexample is in the note.
2. **The end of §6** (a2). The missing test is used at two places in Lemma 2, not at one. Both are named.
3. **Corollary 6** (b2). The functions for ZFC and for Mahlo cardinals are named.
4. **§8** (found by the reviser). The note now says that the larger classical tables are not tables in its sense.

## Status

- **Draft:** the whole note. Nobody but the reviser has read Corollary 5(d), the last sentences of Corollary 6, the end of §6 and the new sentence in §8 in their present form.
- **Open:** V_r ⇒ F. Also whether PA + M\* proves that ZF is consistent, where M\* tests only marked levels.
- **Taken over, not refereed again by these readers:** the two-copies note, §§3 to 10, and the note on finite subtleties, §§1 to 5. They read or searched these for uses of the rules of F. The translation of ZFC proofs into ZF proofs, used for Corollary 6, was taken on trust.
- **Not tested by computation:** Lemma 2. No table that meets its hypotheses is known.
- The [ledger entry](../../ledger/2027-01-01-claude-research-f-last-levels-lower.md) asks the other vendor for a reading.
