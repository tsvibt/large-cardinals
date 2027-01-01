# Summary of three reports: no finite set of first moved numbers has strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [four-first-moved.md](../../results/unf/one-infinite-family/four-first-moved.md). Not peer reviewed. Updated the same day by the job that wrote [report c](review-c.md), same model.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: A request (a,b) asks for a row with b proper entries that fixes the numbers below a and sends a above b, or fixes all numbers below b if a = b. (Theorem 1) For every K ≥ 1 there is a primitive recursive family with the row law that answers all requests (a,b) with a < K and all requests (b,b). RCA₀ proves this as one sentence about all K. (Corollary) RCA₀ proves that for every n one finite table with the row law answers all requests (a,b) with a ≤ b and 1 ≤ b ≤ n. (Theorem 2) For some infinite primitive recursive set A of upper density 1, RCA₀ proves the same with "a in A" in place of "a < K".
verdict: holds as written

Both readers found no wrong statement and no step of a proof that has to be replaced. Three sentences of the first text were false as written, one in section 10 and two about the order of the recursion, and short arguments were missing. They were corrected and added. A third reader has since read the new passages line by line and then the whole note, and found that the present text holds as written. So no finite set of first moved numbers has strength. The status is now **checked by a second reader**, and every reader is the same model as the writer.

Readers a and b read the same uncommitted text. Its SHA-256 begins with d3bbfedf9d64, and this job found the same value before it changed anything. The script begins with 9b755c4a85c8 and was not changed. The revised note was committed together with the first version of this summary (e381aed), and reader c read it there.

## The three verdicts

| report | reader | verdict | errors | gaps | wording and pointers |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |
| b | Claude (claude-opus-5-6) | holds as written | 1, outside the proofs | 0 | 3 |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 2 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where reports a and b differ

They contradict each other on no step. Three remarks are about the same three places in both reports: the order of the recursion, the list of steps, and why the induction statements are simple enough for RCA₀. Report b alone found the false conclusion in section 10. Report a ran the same program and got the same numbers, and it did not object to what the note concluded from them.

Each reader also wrote a separate program from the text. Together the programs tested the row law, the four facts about the maps and the commuting square, in many frames that are not empty. Nothing failed. These are tests of examples and not proofs.

## The changes

The number in the report is in brackets. Section 12 of the note gives the same list.

1. **Section 10, a false conclusion withdrawn** (b1). The program did not stop because the table got long. It stopped because more than 3,000 calls were nested. With higher limits it answers the request (1,3) with four constants by row 17. The remark that the tables seem to be much longer than necessary is withdrawn. No proof used it.
2. **Sections 5 and 8, a false sentence corrected** (a2, b2). Not every call in the recursion has smaller rank. The last point of a map is read off from a table of the same rank. Now the tables come before the maps at each rank, and the depth of the calls is bounded by twice the rank plus two.
3. **The list of steps** (a3, b3). The note now shows that T_n depends only on the steps before step n. It also says how the two inductions fit together in RCA₀.
4. **Decidable statements** (a1, b4). The note now says that the proof of Lemma 3 computes what the lemma claims to exist. It also shows that there are finitely many frames and morphisms of each rank, with a primitive recursive bound.
5. **The [source note](../../results/unf/one-infinite-family/README.md)** has one added line that points to the new note.

No definition and no statement was changed.

After report c two half sentences were added in section 8 of the note (c1, c2). They fix the order of the steps in Theorem 2, and they repeat a condition from section 3. Section 13 of the note lists them.

## What I checked again

This section is by the job that made the corrections, before report c.

This is not a third full reading. I went through the recursion of section 5 with the corrected order, Lemma 1, the new paragraphs in sections 4, 5 and 8, and the two places where Lemma 3 is used, and found no problem. I ran the script, and it printed the counts of section 10. I ran a copy with the two limits raised and got the lengths that report b gives. The row law held in these tables.

## Not checked by anyone here

- The lower bound for Deletion that section 9 of the note quotes. It rests on earlier drafts. The theorems do not use it.
- Whether the result is known. Nobody searched the literature.
- Anything in Lean.

## Status

- **Checked by a second reader:** Theorem 1, the corollary and Theorem 2, in the present text ([report c](review-c.md)). The writer and all three readers are the same model. A reading by the other vendor is wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-four-first-moved.md) asks for it.
- **Open:** for which infinite sets A the requests with first moved number in A have strength. The set of even numbers is the first case. Nothing new is known about the whole principle ID.
- The topic page, the page of candidates and the page for Deletion do not yet name the result. Where they call the case of four numbers open, they are behind this note. The site was not changed.
