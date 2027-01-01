# Summary of two reports: the two-copies lower bound for F as one proof in PA

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [two-copies-uniform-proof.md](../../results/f/full-domain-triples/two-copies-uniform-proof.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: There is a primitive recursive g such that PA proves, as one sentence: for every code p of a ZF proof of a Σ⁰₁ sentence s and every w with Check_F(g(p),w), s is true. If s is "there is y with θ(y)", with θ bounded and relational, a witness y lies below the number of levels of the table w. Here g(p) = H+1+(m+3)(2H+4), H = 2n+12, m = (n+4)(3n+7), and n is the size of the translated refutation.
verdict: holds with repairs named

No reader found a false lemma or a circular step. Every repair they named is now written into the note. No reader has looked at the repaired text. So the status stays **draft**.

Both readers read the same uncommitted text. Its SHA-256 begins with 339a4540dd94, and this job found the same value before it changed anything.

## The two verdicts

| report | reader | verdict | needs a repair | minor |
|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 2, one of them in a side remark | 4 |
| b | Claude (claude-opus-5-6) | holds with repairs named | 2, one of them in a side remark | 4 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both name the same two main points. Report b alone saw that the recursion clauses were stated without bounds. Report a alone saw the loose step in Lemma 9.6 and the missing definition of the size. Report b tested Lemmas 1.1, 1.2 and 2.1 on Laver tables with up to 1024 elements with its own program, and compared the note's table of changed lemmas with Hu's preprint. Report a recomputed all constants with its own program.

## The repairs

The number in the report is in brackets. Section 14 of the note gives the same list with more detail.

1. **"x is a number"** (a1, b1). It hid a quantifier over cells, so Lemma 9.2 did not cover the number axioms, the sentence N_θ and two places in Lemma 9.4. It is now the atom x =_N x. Two true clauses were added to axiom group (A1), and the proof of Lemma 9.3 now goes through the axioms by kind. This is the one repair on which the main theorem depends.
2. **Remark 8.7** (a2, b2). In the first game the cell for axiom (A2) was not allowed. The remark now gives a cell that is, and checks that the constants still fit. The main theorem does not use this remark.
3. **Bounded recursion clauses** in (A4) (b3). Done.
4. **New names in the rule (∃−)** (a3, b4). Allowed now, with the proof.
5. **Lemma 9.6, case 2** (a4). Done, and the same loose phrase in 9.4 and 9.5 as well.
6. **The size of a refutation** (a5). Defined in Theorem 9.7.
7. **Number of levels** (b5). The top is not counted. Said in §1.
8. **Letters** (a6, b6). The cost g is now ρ, and the columns of a retained source are O'→V'. There are three smaller renamings. The note lists the letters that still have several meanings.

No statement of a lemma changed, apart from the letters. The axiom list of the theory 𝒜 changed as items 1 and 3 say, and the rule (∃−) as item 4 says. No cost, no rank and not the function g changed.

## What I checked again

This is not a third full reading. I followed §§8 and 9 after the renaming, every place where one of the repairs is used, and the use of the changed axioms in §10. I found no fault. The check script has one new test, for the bounded recursion clauses, and now tests that the slack in (9.8) is exactly 2. It ran in 0.7 seconds and reported no failure.

## Not checked by anyone here

- The translation of ZF proofs in Proposition 10.4 as an actual program. Both readers checked only that each template is uniform.
- The claims of §12 for ZFC, for Mahlo cardinals and for finite subtleties. They rest on drafts or on facts cited without proof.
- Any example of a label, a record or a frame. No table small enough to compute is known to carry one.
- The Lean package was not compared with the note.

## Status

Unchanged: **draft**, for the main theorem and for every lemma.

- The [rules for reports](../README.md) ask that the readers' side look at the repairs before the status rises, and report b asks for the same. This job made the repairs, so it cannot be that reader.
- What is left is small: a look at §9 from (A1) to Lemma 9.3, the rule (∃−) with the proof of 9.1, Lemmas 9.4 to 9.6 where they changed, the size in 9.7, and Remark 8.7.
- The [ledger entry](../../ledger/2027-01-01-claude-research-f-two-copies-uniform.md) asks the other vendor for a reading.
- The [page for F](../../principles/f.md) has one line on the note, with the status draft.
- That PA proves "F implies reflection for ZF" is separately Lean-checked, as [the page for F](../../principles/f.md) reports. This note does not use it.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
