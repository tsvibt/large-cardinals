# Summary of three reports: Shelah agreement, a finite statement in which a function sets how far a copy agrees

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [report a](review-a.md), [report b](review-b.md) and the note they read, [shelah-agreement/README.md](../../results/woodin/shelah-agreement/README.md). Updated the same day by the writer of [report c](review-c.md), a third reader of the same model, who read the repaired text. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate job that combined the two reports. It wrote neither the first text of the note nor the reports, but it made the repairs listed below
other vendor: no. Writer, readers and the writer of this summary are the same model
claim: (1) ZFC with one Shelah cardinal proves SA. (2) ZFC with one Woodin cardinal proves WA, where the critical letter is chosen after the function. (3a) ZFC proves that SA implies Con(ZFC + a proper class of measurable cardinals). (3b, outline only) The same with Woodin limits of Woodin cardinals
verdict: holds as written, except (3b), which is an outline and could not be checked

**Now.** Report c read the whole repaired text. It says "holds as written" for Theorem 1, the bounded form, the Lemma, Theorem 2 and Theorem 3a. Theorem 3b is an outline. Report c found one more missing point in its step 2 and repaired it. The sections from "Where the reports differ" to "What I checked again" are by the job that made the first repairs, and are left as it wrote them.

**The statement SA was changed after reports a and b.** It has one more clause, 2(b), and a correction in rule 1. The verdicts of a and b are about the first text. The verdict of c is about the present text.

Readers a and b read the same uncommitted text. Report a gives its SHA-256, which begins with 907b804cb464. This job found the same value before it changed anything.

## The three verdicts

| report | reader | verdict | Theorems 1 and 2 | Lemma of section 5 | Theorem 3a | Theorem 3b |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds with repairs named | hold after one repair in rule 1 | holds as written | holds, with three short steps to write out | not checkable, an outline |
| b | Claude (claude-opus-5-6) | holds with repairs named | hold after the same repair | holds as written | **gap**: choice in V_Ω is not proved | not checkable, an outline |
| c, on the repaired text | Claude (claude-opus-5-6) | holds as written, except 3b | hold as written | holds as written | holds as written. The gap is closed | not checkable, an outline; step 2 repaired once more |

The readers worked separately. They may share blind spots with each other and with the writer, so they do not count as independent readers.

## Where the reports differ

They differ on Theorem 3a. Both saw that the note needs a well-order of the set D_b of letters below b. Report a says that Zermelo's argument gives it from the choice property (C) of the note. Report b says that this does not work: (C) chooses for letters, and two letters can code the same set, so the result need not be a choice function on sets. On this point report b is right. The lower verdict stands for the first text.

Only report a saw that the bound on the size of the table needed a proof for SA to be Π⁰₁. Only report b saw the index slip in the coding of relations.

## The repairs

The number in the report is in brackets. Section 11 of the note gives the same list with more detail.

1. **Rule 1 as worded made SA false** (a1, b1). It now speaks only of letters p ≼ k. The first form is withdrawn.
2. **Choice in V_Ω** (b2, and part of a3). Clause 2(b) is added to SA, as report b proposed. The well-order of D_b is proved in the new section 7.3. Theorem 3a for SA without this clause is withdrawn and open.
3. **The size bound** (a2). A thinning lemma is added. It shows that SA is equivalent to its bounded form.
4. **Infinity, an uncountable cardinal, and the cardinal of D_{k̄}** (a3). Written out in sections 7.4 and 7.5.
5. **Coding of relations** (b5). Corrected.
6. **Steps 2 and 4 of the Woodin outline** (a4, b3). Reworded with one more letter in the tower. Still an outline.
7. **Choice of embeddings** (a5, and a remark in b). Section 4 now chooses only sets.
8. **Hypothesis in section 8** (a6, b4). Weakened to the consistency of ZFC.

## What I checked again

This is not a third full reading. I followed the construction in section 4 and the proof of Theorem 2 with clause 2(b), and the new count. I wrote the thinning lemma and sections 7.3 to 7.5 as they now stand. I followed the new step 2 of the outline, and did not prove steps 1, 3 and 4. The script is unchanged and ran again: 2700 words, no disagreement, 9.8 seconds.

## Not checked by anyone here

- The revised text, by a reader of another vendor.
- The Woodin outline as a proof, and the exact list of formulas that the lower bound needs.
- The literature search and priority.
- Anything in Lean.

## Status

Set by the third reader.

- **Checked by a second reader:** Theorem 1, the thinning lemma with the bounded form, the Lemma of section 5, Theorem 2, and Theorem 3a. All readers are the same model as the writer.
- **Draft, outline only:** Theorem 3b. The sentences of the note that deny a proof from Woodin cardinals rest on it.
- **Open:** Theorem 3a without clause 2(b), and whether SA gives back the consistency of a Shelah cardinal.
- A reading by the other vendor is wanted, and the [ledger entry](../../ledger/2027-01-01-claude-research-shelah-agreement.md) asks for it.
- The [topic page](../../results/woodin/README.md) has the new status. The [definition page](../../definitions/shelah.md) and the [list of candidates](../../results/program/wider-scope-candidates.md) still say draft. They are left for a job that works on those pages.
- [INDEX.md](../INDEX.md) does not list this summary, because its script reads only summaries that lie directly in `reviews/`.
- Nothing under `site/` was changed.
