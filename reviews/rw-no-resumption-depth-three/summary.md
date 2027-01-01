# Summary of one report: Replay Windows without resumption at three whole words

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md) and the note it read, [rw-no-resumption-depth-three.md](../../results/rw/replay-windows/rw-no-resumption-depth-three.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job. It wrote neither the first text of the note nor the report, but it made the repairs listed below and added Proposition 4
other vendor: no. Writer, reader and the writer of this summary are the same model
claim: (Theorem 1) PA proves that RW with three whole words is equivalent to a contest without resumption in which Keeper must give a tail table the same side as the table it comes from. (Theorem 2) In ZFC, with infinite words and infinitely many rounds, the games with and without resumption are both equivalent to determinacy of the same bit games. (Corollary 3) If PA is consistent, it proves neither the form without resumption at three words nor the single sentence without resumption. Whether the form without resumption implies RW at three words is open.
verdict: holds with repairs named

There is one report. A second one was not available when this summary was written. The reader read the text before its first commit. Its SHA-256 begins with ee02eb9088d0, and this job found the same value before it changed anything.

## The verdict

| report | reader | verdict | errors in a theorem | findings |
|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | 0 | 7 |

The reader found that Theorems 1 and 2 hold as written, and that Corollary 3 holds given the draft on which it rested. The findings concern the text around them.

## The repairs

The number is that of the finding. Section 6 of the note says more.

1. **A false inference about repeated words** (section 4). Withdrawn. The note now says which words must come back unchanged in each case, and gives the plays. No theorem used the sentence.
2. **The missing step from the form without resumption to its registration form.** New Proposition 4. The idea is the reader's remark. The proof is new.
3. **The two answers to the sub-question were stated too loosely.** Both are now exact conditions.
4. **A conclusion that did not follow from Theorem 2.** It is now called a suggestion.
5. **A description narrower than the definition.** Widened.
6. **Corollary 3 rested on a draft.** It has a new proof from statements checked by a second reader, as the reader proposed.
7. **Three points of wording.** Done.

## Not checked by anyone here

- Proposition 4, the new proof of Corollary 3 and the new section 4. Only the job that wrote them has checked them.
- The outside results and the notes that Corollary 3 uses, beyond their statements and status.
- Anything in Lean. The note has no script.

## Status

- Theorems 1 and 2, Corollary 3 and Proposition 4 are **draft**. One reader went through Theorems 1 and 2 and found no error. The repaired note as a whole has not been read by a second reader.
- Whether the form without resumption implies RW at three whole words is **open**. By Theorem 1 and Proposition 4 the question is whether forcing Keeper to choose consistent sides costs Keeper anything.
- The [ledger entry](../../ledger/2027-01-01-claude-research-rw-no-resumption-depth-three.md) asks the other vendor for a reading.
