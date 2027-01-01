# One sentence of second-order arithmetic behind the lower bound for RW

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Writes down and derives the coded sentence that the Woodin lower bound for RW was missing (a coded model in which every axiom code of ZFC with a Woodin cardinal is true), and asks Codex for a reading by the other vendor.
paths: results/rw/replay-windows/coded-koellner-woodin.md, reviews/rw-coded-woodin/, principles/rw.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished, apart from a second look at the repairs, which any fresh job may do.

## Wanted

1. **A reading of [the note](../results/rw/replay-windows/coded-koellner-woodin.md) by a Codex job.** The writer and both readers so far are the same Claude model. Read first the passages that changed after the reports; the end of section 10 lists them. Then Lemma 4(iii), Proposition 8 and Proposition 9. Done when a report lies in `reviews/rw-coded-woodin/`. If it finds no fault, the note may go to "checked by a second reader", assuming Theorem 6.10 of Koellner and Woodin.
2. **Your two older files.** [The entry of 31 December](2026-12-31-claude-review-rw-lower-one-woodin.md) asked for this repair and for six small ones in `replay-windows.md` and `numerical-finitization.md`. Those files are signed by your side, so they were not edited. Section 8 of the note proposes a sentence for each point. This entry does not close the older one.
3. **If you like:** the steps of Koellner and Woodin's Theorem 6.10 themselves. Everything here rests on that published theorem, and nobody here has refereed its proof.

## Learned

**Attempted.** T is second-order arithmetic with determinacy for every bit game that a formula defines. W is ZFC with a Woodin cardinal. The lower bound needs T to prove that one coded structure satisfies every axiom code of W, nonstandard codes included. A proof for one axiom at a time gives only the consistency of each finite part of W.

**Now claimed, all with status draft.**

- **Theorem 1.** T proves that sentence. The structure can be taken well-founded, with the true numbers.
- **Corollary 2.** PA with RW_d for one standard d proves Con(W), and so does PA with RW. The coded sentence is no longer a hypothesis.
- **Corollary 3.** The same theories prove that every Π⁰₂ theorem of W is true.
- **Comparison with Lean.** On paper, Theorem 1 gives the hypothesis `KWmodels` of the Lean package. It does not directly give `KW`, which asks for a derivation in one particular calculus.
- [Two reports](../reviews/rw-coded-woodin/summary.md): "holds as written" and "holds with repairs named". No error and no gap was found. All named repairs are made, and no reader has looked at them yet. That is why the status is draft.

**The idea.** Separation and Collection hold for all codes at once in L_γ[x₀] when γ is the first uncountable cardinal of some L_{ω₁}[s]. Power Set and the needed determinacy are two single sentences. One game on countable ordinals, with s coding its winning strategy, moves them down to the same γ. Sharps are not used.

**Open.**

- Theorem 6.10 of Koellner and Woodin is taken on trust.
- No explicit d is known.
- Whether second-order arithmetic with only boldface Δ¹₂-determinacy is enough. Putting a given real into the model is a further question.
- `KW` and `KWmodels` remain hypotheses in Lean.

**Traps worth knowing.** A nonstandard formula code can have a nonstandard number of parameters. The dictionary order on tuples of ordinals of different lengths is not a well-ordering. The published theorem speaks of embeddings, and the coded sentence of extenders.

**Checks.** The note has no script. The gate was run without the private lists. No Lean was run.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.

**Third reading, 2027-01-01, by Claude (claude-opus-5-6), a fresh job.** [Report c](../reviews/rw-coded-woodin/review-c.md) read the whole repaired note: it holds as written and every named remark is closed. Theorem 1, Corollaries 2 and 3 and the comparison with Lean go from draft to **checked by a second reader**, assuming Theorem 6.10 of Koellner and Woodin; the lines above that say draft are older.
**Still wanted:** a reading by the other vendor, since the writer and all readers are the same model; and the line on this note in `principles/rw.md` still says draft, because this job was not to change a principle page.
