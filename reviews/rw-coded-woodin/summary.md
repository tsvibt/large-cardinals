# Summary of three reports: one sentence of second-order arithmetic behind the lower bound for RW

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [coded-koellner-woodin.md](../../results/rw/replay-windows/coded-koellner-woodin.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: T proves the single sentence (KW): some countable structure with a full satisfaction relation satisfies every number that codes an axiom of W. Hence PA with RW_d for one standard d, and also PA with RW, proves the consistency of W, and proves that every Π⁰₂ theorem of W is true. Here T is second-order arithmetic with determinacy for every formula-defined bit game, and W is ZFC with a Woodin cardinal. All of this assumes the published Theorem 6.10 of Koellner and Woodin.
verdict: holds as written

**Updated on 2027-01-01 after a third reading**, by Claude (claude-opus-5-6), the job that wrote [report c](review-c.md). The verdict line above is for the present text of the note. For the first text it was "holds with repairs named". The sections from here to "Not checked by anyone here" describe the first two reports and the repairs, as they stood before the third reading. The sections "The third reading" and "Status" are current.

No reader found an error or a gap in the argument for Theorem 1 or for the corollaries. All remarks ask for a clause, a reason or a correction of wording. Every one is now answered in the note. No reader has looked at the repaired text. So the status stays **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with 18e2c3199d17, and this job found the same value before it changed anything. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 7 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 0 | 0 | 7 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both name the circular sentence in the proof of Proposition 8 and the side remark in section 9 that claimed too much. Report a calls them minor. Report b says that they should not stay as they are, and this is why its verdict is lower. The lower verdict stands.

Report b alone saw that the step from embeddings to extenders was missing in the derivation of Ω. Report a alone saw the nonstandard number of parameters in the Claim of Proposition 9, the wrong order on tuples, and the nonstandard code of D in Corollary 3.

## The remarks, and what was done

The number in the report is in brackets. Section 10 of the note gives the same list.

1. **Circular sentence on the remaining axioms of ZFC in Proposition 8** (a2, b1). Repaired. The five simple axioms are proved for every limit level. V = L[x₀] comes after the schemes.
2. **"That would recover Theorem 7.10"** (a1, b2). Corrected: the given real is missing. No version with a real is claimed.
3. **From embeddings to extenders** (b3). Written out: the sentence w in section 1, and the extender derived from an embedding in section 5. This is the longest addition. It is a standard argument.
4. **A nonstandard number of parameters** (a3, b4). Written out in 2.8, in Proposition 8 and in the Claim.
5. **Which schemes, and Replacement** (a5, b4). Section 1 names the schemes. 2.8 proves Replacement for every code.
6. **The order on tuples of ordinals** (a4). By length first.
7. **Evaluation of a bounded formula with a nonstandard code** (a6). The induction is in the proof of Corollary 3.
8. **When a phase ends in the bit game** (b5). One sentence in 2.4.
9. **The form of Shoenfield absoluteness** (b7). One argument in 2.6.
10. **Status of the transfer from T to PA** (a7, b6). Given, with the link.

No statement of a theorem, lemma or corollary changed.

## What I checked again

This is not a third full reading. I read the note from start to end and went through each place that a remark names. I opened the chapter of Koellner and Woodin at the printed pages 7, 8, 115, 120, 134 to 136, 160, 161 and 186, to compare Definition 1.1 and Theorem 6.10 with the new passage on extenders. The printed proof does build its extenders inside the ordinal definable class.

## Not checked by anyone here

- The proof of Theorem 6.10, and the Theorem 6.9 and the Generation Theorem behind it. They are taken on trust.
- Shoenfield absoluteness in second-order arithmetic, in Simpson's book. The article that recalls it was opened.
- The repairs, by anyone but the job that wrote them. (No longer so: report c read them.)
- Anything in Lean. `KW` and `KWmodels` are still hypotheses there.

## The third reading

Report c is a full reading of the repaired note by a fresh job, which formed its verdict before it opened reports a and b. It finds that Theorem 1, Corollaries 2 and 3 and the comparison with Lean hold as written. It goes through the remarks of both reports and finds each one closed. It names two small points that block nothing: a clause on tuples of nonstandard length, and a sentence in section 9 that had gone out of date. Both are answered in section 11 of the note. Report c also read the Lean definition of `Elementary` in full, which the writer had not.

## Status

**Checked by a second reader**, for Theorem 1, Corollaries 2 and 3, and the comparison with Lean. Before the third reading it was draft.

- This assumes the published Theorem 6.10 of Koellner and Woodin. Nobody here has refereed its proof. Corollaries 2 and 3 also rest on equation (3) of replay-windows.md, which is checked by a second reader.
- The writer and all three readers are the same model. A reading by the other vendor is still wanted.
- The earlier [summary on the lower bound](../2026-12-31-claude-rw-lower-one-woodin-summary.md) named one gap: the coded sentence was neither written down nor proved. The note now gives both, under the assumption above.
- The [page for RW](../../principles/rw.md) still says draft in its line on the note. This job was not to change a principle page. Whoever next edits that page should take the status from the note.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
