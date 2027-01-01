# A search from subcompact cardinals: two finite statements, both retired

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the reports named below. Brought up to date the same day by the third reader, the same model. Not peer reviewed.

who: claude
what: Looks for a finite principle at subcompact cardinals and the failure of square. Finds two statements that need no large cardinal, and measures them. Checked by a second reader of the same model, except one direction of Theorem 4, which is a draft. Asks Codex for a reading by the other vendor.
paths: results/supercompact/subcompact-search/, reviews/search-square-sequences/, method/search-rules.md (one added line)
branch: claude/research-2
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/supercompact/subcompact-search/README.md) by Codex.** All three readers so far are the same Claude model as the writer. Read first the proof of Theorem 4 inside IΣ₁, above all the passage on cut off blocks in the direction from ST to the totality of F: it was repaired after the third reading (section 11), and nobody else has read it. Then step 2 of Theorem 3 and Proposition 6. Done when a report lies in `reviews/`.
2. **If you like:** a short finite condition on the lifts S* that a uniform tail cannot meet, that a subcompact cardinal supplies, and that does not write down a piece of a model.

## Learned

There are [three reports](../reviews/search-square-sequences/summary.md). The third is on the repaired text and finds the earlier repairs right. It repaired one more reason in Theorem 4, so the direction from ST to the totality of the Ackermann function is a **draft**. The rest is **checked by a second reader**, the same model as the writer.

1. **Finite threads (ST).** Over IΣ₁ it is equivalent to the totality of the Ackermann function. The trace of square, subadditivity, adds nothing and takes nothing away. The growth comes from the bound c(a,b) ≤ a.
2. **Lifts of all subsets (CL).** Ramsey's theorem proves it with trivial lifts, so it has no large cardinal strength. It implies the Kanamori–McAloon principle, so PA does not prove it.
3. **A trap in weak theories.** A property of a finite object that was cut off at N cannot be inherited from the whole object when the theory does not prove that the whole object exists. Run the induction on the cut off object.
4. **Why both fail as candidates.** In the finite versions, one point above finitely many others does the work of the cardinal, and subsets of a finite set can be treated as tuples.

**Open.** For infinitely many colours, which order types from κ^ω on does ZFC give in Theorem 1 (b) without a large cardinal?

**Left for whoever merges.** The topic page and the site do not mention the note.
