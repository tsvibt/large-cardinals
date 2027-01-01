# Summary of two reports: Ramsey lengths with closure under definitions only

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [ramsey-lengths-definable-closure.md](../../results/weakly-compact/ramsey-lengths/ramsey-lengths-definable-closure.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: The statement on Ramsey lengths is taken with a family closed under first-order definitions with parameters, in place of the greedy rule. (Theorem A) ZFC proves it for every number of lengths; the real algebraic numbers with the semialgebraic relations are a witness. (Theorem B) Every countable structure on an infinite linear order has a countable elementary extension with such a family, in which the whole order and every infinite segment below a point have the homogeneity property for all numbers of arguments. (Corollary C) The colorings may come from a greedily closed subfamily. (Proposition D) The witness of Theorem A fails for triples. (Proposition E) With least elements added, Lemmas 1 to 3 of the source note hold without recursion. The strength with least elements added stays open.
verdict: holds as written

Both readers went through every statement and proof and found no error and no gap. All findings are about wording, and all are met. The five results are now **checked by a second reader**. Every reader is the same model as the writer.

Both readers read the same uncommitted text. Its SHA-256 begins with 04165d164f13, and the writer of this summary found the same value before anything was changed. The revised note is the one committed together with this summary.

## The two verdicts

| report | reader | verdict | errors | gaps | wording and pointers |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Three findings are in both. Report a alone asked for a fuller "Depends on" line. Report b alone saw that "every initial segment" is too wide in the opening summary. Each reader wrote small programs that test examples for Theorem A and Corollary C. Nothing failed. These are tests and not proofs, and the programs are not kept.

## The changes

The number in the report is in brackets. Section 8 of the note gives the same list with reasons.

1. **"In short"** (a1, b1). It no longer suggests that least elements are known to give strength. The sentence after Corollary C is changed in the same sense.
2. **"In short"** (b3). Segments "below a point".
3. **Section 3** (a4, b4). The point h_n lies in the structure of stage n, or there is no bound. The listing of the points is described.
4. **Section 4, last paragraph** (a2, b2). "A truth predicate" is narrowed to the relation Sat, which gives truth for structures on proper initial segments. The wider reading is withdrawn. Nothing depended on it.
5. **"Depends on"** (a3). Completed.
6. **The [source note](../../results/weakly-compact/ramsey-lengths/README.md)** has one added line, in section 11, item 3, that points to this note.

## What I checked again

This is not a third full reading. I checked each changed sentence against the statement or proof it speaks of.

## Not checked by anyone here

- The textbook facts: quantifier elimination for real closed fields, Ramsey's theorem, compactness, Löwenheim–Skolem and elementary chains. No source was opened.
- Whether the results are known. Nobody searched the literature.
- Whether a theory weaker than ZFC is enough.
- Anything in Lean.

## Status

- **Checked by a second reader:** Theorems A and B, Corollary C, Propositions D and E. Proposition E also uses Lemmas 1 and 2 of the source note, which have the same status. A reading by the other vendor is wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-ramsey-lengths-definable-closure.md) asks for it.
- **Open:** the strength of the statement when every nonempty set in the family must also have a least point. The smallest case is whether ZFC proves it for the whole order and one proper segment.
