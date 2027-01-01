# Summary of three reports: missing ranks in Bids, and Crossed Matchings from soundness

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [Missing-ranks-and-matchings.md](../../results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md). Not peer reviewed. Updated the same day by the job that wrote [report c](review-c.md), same model.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first version of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (A, over PA) One rank expression, computed from an input of the original return-map question, turns every solution of Bids for it into a solution of the original question, separately for Exact and for Cover. (B, over PA) Σ⁰₁ soundness of T implies Crossed Matchings, Exact and hence Cover, by one ZFC theorem with all sizes and tests as variables. Part B assumes one published theorem of Baumgartner.
verdict: holds as written

T is ZFC with a separate axiom "there is a d-subtle cardinal" for each standard d. No false step was found in either part. All named repairs concern Part B, and report a says that Part A needs none. The repairs are now in the note. One of them is a new short lemma. A third reader has since read the whole repaired note and found that it holds as written.

Readers a and b read the same uncommitted text. Its SHA-256 begins with 24c8cbdfa320. The revised note is the one committed together with this summary.

## The three verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 1 | 3 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 |

Report a does not sort its findings. The counts in its row are mine: I count finding 1, a missing hypothesis in a definition, as the gap. The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where reports a and b differ

Only report a saw that the definitions of d-subtle and d-ineffable in section B1 did not say "infinite cardinal". Report b says that the definitions are Friedman's. On this point report a is right: Friedman's text has the clause, and the note had left it out. The lower verdict stood until report c answered it on the repaired text.

On every other step the reports agree. Both reran the script and got the printed counts. Each also made a check of its own on small cases. Report b tested the copy and the marks too, which the script leaves out.

## The remarks, and what was done

The number in the report is in brackets.

1. **"Infinite cardinal" missing in two definitions** (a1). Without it each axiom of T beyond ZFC would be trivially true. Done: the clause and the meaning of "closed unbounded" are in section B1. The new Lemma B0 proves that an infinite d-subtle or d-ineffable cardinal is regular and uncountable. So it does not matter which of the two usual forms of the definition is taken.
2. **Wrong theorem numbers for "every such cardinal is subtle"** (a2, b1). Done in another way than proposed. Lemma B0 replaces this citation, so Theorems 2.1 and 2.3 of Friedman's paper are no longer used. Only the last clause of Theorem 2.2 is.
3. **A matching named and not used at the end of Step 3** (a3, b2). Done: deleted.
4. **The script never had n above r+2** (a4). Done: section A6 says so, and the script has one more run with n = r+3. It agrees. This touches no proof.

## What I checked again

This section is by the job that made the repairs, before report c.

This is not a third full reading. I read the note once from start to end and compared each remark with its place. I opened Friedman's paper at pages 816 and 817 and compared the definitions and Theorems 2.1 to 2.3 with the note. I ran the changed script: it finished in 207 seconds without a failure.

## Not checked by anyone here

- Baumgartner's theorem, which Friedman's paper states without proof.
- The steps from Rank to Selectors and from Selectors to Bids.
- Anything in Lean.

## Status

- **Part A, Theorem A: checked by a second reader.** Both readers read the whole argument and neither wrote it. Report b says "holds as written", and report a says "Part A needs no repair". Its statement and proof were not changed. Only the description of the finite check was.
- **Part B, Lemma B0 and Theorems B1 and B2: checked by a second reader**, Theorems B1 and B2 assuming Baumgartner's theorem. Report c read the whole argument in its present text, and its job wrote no part of it. Its two small remarks are answered in the note, under "Changes after the third reading". They change no step.
- The writer and all three readers are the same model. A reading by the other vendor is still wanted.
- The job of the first summary set the status of Part A. The job of report c set that of Part B.
- The statuses are repeated on the pages for [Crossed Matchings](../../principles/xm.md) and for [Exact and Cover](../../principles/ec.md). Those pages still call Part B a draft, because the job of report c was not to change a principle page. The header of the note is the reference. The older source notes stay draft.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
