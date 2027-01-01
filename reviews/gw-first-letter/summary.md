# Summary of two reports: the first letter in the compiler for Greedy Words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [Greedy-words-first-letter.md](../../results/unf/copying-jumps/Greedy-words-first-letter.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes of wording listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (Theorem 1) For every finite program of guarded recursions and every finite list of first-order questions there are a word length and a finite pattern list such that, in every linear order with a first letter and a greedy choice of kept words with first blockers, also an ill-founded one, a root word is kept exactly when its question is true. The relations computed on the way solve their equations and do not depend on the parameter z in the first position. (Theorem 2) In the limit structures of GW_m one row preserves all listed questions, with one parameter z from an earlier stage left unmoved.
verdict: holds as written

No error and no gap was found. Theorems 1 and 2 use only the [statement of GW](../../principles/gw.md). The verdict does **not** cover the lower bound "GW_m implies the consistency of ZFC with m−1 Vopěnka cardinals". That bound also uses sections 6 to 8 of [Greedy words and Vopěnka cardinals](../../results/unf/copying-jumps/Vopenka-greedy-words.md), called V here, and V is a draft.

Both readers read the same uncommitted text. Its SHA-256 begins with 03e338571db3, and this job found the same value before it changed anything. The script begins with c177468d5c00 and was not changed. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both worked out the target word of each of the 17 rows, recomputed the signs, and looked for a hidden use of well-foundedness or of uniqueness. They found none. Both reran the script and got the printed counts. Each also wrote a second compiler and tested parts that the script leaves out: the equations of the relations themselves, and least witnesses inside the bodies. No failure was found. Report b also evaluated the recursion for A and E directly, up to index 120,000.

Two findings are in both reports. Report a alone saw that the model M does not live in a limit structure with stages. Report b alone saw that the second repair, by cases, needs a change in the program for P, A and E.

## The remarks, and what was done

None affects a theorem. The number in the report is in brackets. Section 12 of the note gives the same list.

1. **Two pairs with one target in Lemma 1** (a1, b1). The sentence was false as worded. The proof now treats the pairs into the tag positions separately.
2. **The stage α in Theorem 1(c)** (a2). The statement now says "for every stage α" for a formula in a body.
3. **Item 1 or scheme 2 in section 7** (a3). The paragraph now works in the structure given by compactness and uses scheme 2. Item 1 is named as the reason why scheme 2 can be satisfied.
4. **What the script tests** (a4, b6). Section 10 now says it.
5. **"In all other rows it exists"** (b2). Restricted to rows that start at the state of the word.
6. **Which rows are repeated** (b3). Corrected.
7. **The second repair, by cases** (b4). The change it needs is now given. No theorem uses this repair.
8. **The letter η in the remark on ω** (b5). Changed, and the padding is written out.

## What I checked again

This is not a third full reading. I read the note once from start to end, with sections 5 to 9 of V beside it. I compared each remark with its place and followed each changed passage. I ran a copy of the script. It printed the counts of section 10.

## Not checked by anyone here

- Sections 6 to 8 of V as proofs. The readers looked only at what those sections ask of the compiler. Two [earlier readings of V](../2026-12-31-claude-gw-vopenka-bounds-summary.md) did go through them, and named one gap, in section 5 of V. Both readers of this note say that the note closes it.
- The theorem on an ill-founded order by computation. All tests are on finite orders.
- Whether the relations really differ for two values of z when z is kept in the first position, in a limit of witnesses of GW. This is **open**.
- The version over PA in section 9 of V. It stays **open**.
- Anything in Lean.

## Status

Lemmas 0 to 4, Theorem 1, Theorem 2 and the corollary on least elements go from draft to **checked by a second reader**. Both readers read the whole argument, neither wrote it, and both say "holds as written". After the readings only wording changed. In the statements, Theorem 1(c) now names the stage α, and Lemma 1 names the rows it means. Both readers had read them that way, or asked for these words.

- The lower bound for GW_m stays a **draft**. V does not carry the repair and does not link to the note. Before the status of the bound can go up, V needs that link or the repaired text, and a reader has to look at sections 5 to 8 of V together with the note.
- The readers left the status line alone. This job set it on the strength of their reports.
- A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-gw-first-letter.md) asks for it.
- The [page for GW](../../principles/gw.md#review-notes) has one line on the result.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
