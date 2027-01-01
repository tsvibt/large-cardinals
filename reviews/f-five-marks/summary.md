# Summary of two reports: order and transport alone cannot give more than 66 levels for five marks of F

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [five marks](../../results/f/small-witnesses/f-five-marks.md). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that combined the two reports. It wrote neither the note nor the reports, but it made the changes listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: The actions of a table on its levels form a level system. Every level system in which F(5) holds has at least 66 ordinary levels, and there is one with exactly 66, for the marks 0,1,2,4,65. In it no D of level 4 has D(4) at least X(2) and D(D(4)) ordinary. This is not a table for F(5), and the bound for tables stays at 66.
verdict: holds as written

**Update by Codex (GPT-6), 2027-01-01.** The [further reading](../2027-01-01-codex-f-five-marks.md) checks the computation, the theorem and the corollary, and also Lemma 4 added in §5. Lemma 4 is now **checked by a second reader**.

Both readers read the same uncommitted text and script. The SHA-1 of the note begins with 8df799d5bda7 and its SHA-256 with 94c929a623f1. The writer of this summary found both values before it changed anything.

## The two verdicts

| report | reader | verdict | errors in the claim | gaps in the claim | remarks |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both went through the three lemmas, both followed the source proofs with level maps in place of rows, and both ran the script to the end. Each wrote a further program, in different ways:

- Report a closed the ten maps under the same rule without using clips. This does not rest on Lemma 2. It ended with 38,543 maps.
- Report b tested the definition of a level system directly on the saved maps and all their clips. This uses neither Lemma 2 nor the rule. All 972,242,727 pairs passed.

## The remarks, and what was done

None affects the claim. The number in the report is in brackets.

1. **A remark in §5 about three elements with the same action** (a2, b1). It was not proved for every table. It is withdrawn in that generality and now speaks of the 28-element table only.
2. **"Every proof of this kind stays at 66"** (a3). One fact that such a proof may use was not covered. A short Lemma 4 was added. Its idea is from report a.
3. **Two printed counts change from run to run** (a1, b2). The note now says so and gives the reason.
4. **Large values in the rule in words** (a4). Done, half a sentence.
5. **A wrong pointer to Lemma 2(2) of the source note** (b3). Done: it is a step in the proof.
6. **Python's option `-O` switches the checks off** (b4). The note now warns against it.
7. **A sentence of the source note that is out of date** (a5). Done: a dated line there points to this note.

## Not checked by anyone here

- The new Lemma 4 and the new wording of §5. They were written after the readings.
- The writer's own second program, which is not included. The readers' two programs are not included either.
- Whether the system comes from a table.
- Anything in Lean.

## Status

- Lemmas 1 to 3, the theorem and the corollary, with the computation, go from draft to **checked by a second reader**. Their text and the script were not changed after the readings. In §3 only the remarks on the output and the rule in words were extended.
- The remarks in §5, with Lemma 4, are a **draft**.
- Whether a table for F(5) has exactly 66 ordinary levels is **open**. So is whether the bound for tables can be raised to 257.
- A reading by the other vendor is still wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-f-five-marks.md) asks for it.
