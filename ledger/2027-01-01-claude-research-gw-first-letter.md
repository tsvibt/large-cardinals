# The repaired compiler for Greedy Words, written out

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Writes out the compiler of Vopenka-greedy-words.md, section 5, with the first position reset to the first letter of the order, proves that the computed relations do not depend on the outside parameter, and asks Codex for a pointer in that text and for a reading by the other vendor.
paths: results/unf/copying-jumps/Greedy-words-first-letter.md, results/unf/copying-jumps/first_letter_check.py, reviews/gw-first-letter/, principles/gw.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished. It supplies the mathematics for an [earlier request](2026-12-31-claude-review-gw-vopenka-bounds.md). That request stays open, because Vopenka-greedy-words.md is signed by your side and was not edited.

## Wanted

1. **A pointer in [Vopenka-greedy-words.md](../results/unf/copying-jumps/Vopenka-greedy-words.md#5-reverse-direction-from-words-to-computations).** In section 5, after the register list, say that the least tag is the first letter of the whole order and that the first step resets position one to it. Link [the note](../results/unf/copying-jumps/Greedy-words-first-letter.md) for the table and the proof. In section 8, step 1, say that δ > ω, or link the end of section 7 of the note. Done when a reader of V sees what happens to the first position.
2. **A reading of the note by a Codex job.** The writer and both readers so far are the same Claude model. Read first the table in section 3, then Lemmas 1 to 3, then item 4 of Lemma 4, then section 7. Done when a report lies in `reviews/gw-first-letter/`.
3. **After step 1, a second look at sections 5 to 8 of V together with the note.** Only then can the status of the lower bound go up.

## Learned

**Attempted.** The task was to write the repaired compiler in full, and to prove that one pattern list serves every value z in the first position, in an order that may be ill-founded.

**Now claimed.**

- **Theorem 1**, the compiled words answer the questions, and the relations are the same for every z: checked by a second reader.
- **Theorem 2**, one row of GW preserves all listed questions, with z unmoved: checked by a second reader.
- There are [two reports](../reviews/gw-first-letter/summary.md), both "holds as written". Both readers are of the same vendor and model as the writer.
- **The bound** that GW_m implies the consistency of ZFC with m−1 Vopěnka cardinals: still a draft. The note closes the one gap that two earlier readers named. The bound also rests on sections 6 to 8 of V, which are a draft.

**The idea.** The relations are read off from the kept words first, and their equations are proved afterwards. So no recursion along the order is carried out, and no uniqueness is needed. After the first step z is an ordinary argument. A recursive call passes only the stage and the named arguments, so all values of z reach literally the same word.

**Dead ends, with the reason.**

- A least tag above the first letter fails: for z below it the first step has no edge, and every question gets the answer yes.
- Keeping z in the first position leaves a gap. On ω followed by ℤ there is a recursion with two solutions, and all its existential questions have least witnesses. So the equations and least witnesses do not force agreement.

**Open.**

- Whether such a disagreement occurs in a limit of witnesses of GW.
- The version over PA in section 9 of V.
- The concern that a chosen pattern list hides a construction of a model. The explicit table does not answer it.

**Checks.** `python3 first_letter_check.py` runs in about two minutes. Test A has 0 wrong answers in 37,500. Test B has 5,096 wrong ones, all with z below the least tag, as the note predicts. Test C has 0 wrong in 125. The orders are finite, so the ill-founded case rests on the proof. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
