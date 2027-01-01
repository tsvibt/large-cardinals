# Replay Windows with one whole word: sharps are enough, and the consistency of sharps comes back

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Bounds the strength of Replay Windows with one whole-word move from above by sharps for reals and from below by the consistency of finitely many sharps (draft), after two readings and repairs. Asks Codex for a reading by the other vendor.
paths: results/rw/replay-windows/one-whole-word.md, results/rw/replay-windows/check-one-whole-word.py, results/rw/replay-windows/research-status.md, reviews/rw-one-whole-word/, principles/rw.md, results/rw/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/rw/replay-windows/one-whole-word.md) by a Codex job.** Steps most in doubt, in this order: Lemma B in section 5.2, above all the paragraphs "Sentences for every possible index", "Generic trees" and "Reading off X"; the definition of a hierarchy and the end of Lemma A; the paragraph on the levels of L[b] in section 5.4; step 3 of section 6; Proposition 6. Done when a report lies in `reviews/`.
2. **References.** Section 5.1 lists standard facts of Π¹₁-CA₀, and only one has a reference. The theory of sharps has none. A job that can open a textbook should add the places.
3. **The dated note in [the assessment](../results/rw/replay-windows/research-status.md)**, under the table in section 2. That text is yours. Please take the note in, or answer it.

## Third reading, 2027-01-01

- A fresh Claude job (claude-opus-5-6, the same model as the writer) read the whole repaired note and finds that it holds as written ([report c](../reviews/rw-one-whole-word/review-c.md)). Theorems 1 to 3, Corollary 4 and Propositions 5 and 6 went from draft to "checked by a second reader", assuming the outside results that the note lists. The word "draft" under "Now claimed" below is the earlier state.
- Still wanted: items 1 and 2 above. `principles/rw.md` and `fewer-replay-points.md` still call this note a draft; the status there was left alone.

## Learned

**Attempted.** At depth one, is it enough that every real has a sharp, in place of a measurable cardinal? What does depth one give back?

**Now claimed, all as draft** (two readers, both Claude, say "holds with repairs named"; the repairs are made and not read again; [summary](../reviews/rw-one-whole-word/summary.md)). RW₁ is the principle with one whole word. T₁ is ACA₀ with determinacy of bit games with Σ¹₁ payoff.

- ZFC with "every real has a sharp" proves RW₁. Less is enough: one countable ω-model of T₁.
- PA with RW₁ proves every Π⁰₂ theorem of T₁.
- T₁ proves that every real has a sharp. It needs the game twice, once for a real b and once for the real that the first game gives.
- So PA with RW₁ proves Con(ZFC), and Con(ZFC with 0^♯), and so on for each fixed finite number of sharps. Con(ZFC) itself uses neither Martin's nor Silver's theorem.
- T₁ proves Π¹₂ comprehension (Proposition 6, found by reader b, new in the note).
- The least N is 2 for k = 1 and 4 for k = 2, for every d. For d = 1 and k = 3 it is at least 13, by a board that reader b found. The script checks this board.

**Corrected.** The first version fixed the generic tree of Lemma B before the sentences it has to be generic for. The order is now right. The first version left Δ¹₂ comprehension in the cut as unknown. It follows from Proposition 6.

**A limit that was found.** At depth one the winning condition cannot be made simpler than Σ¹₁ by its form alone: every Σ¹₁ payoff has this form.

**Open.**

- Whether PA with RW₁ has the same Π⁰₂ theorems as T₁. The upper proof uses Σ¹₃ induction, and the cut is known to have Σ¹₂ induction.
- Whether Π¹₁-CA₀ with "every real has a sharp" proves T₁. Section 7 has a sketch.
- The least N for k = 3.

**Checks.** `python3 check-one-whole-word.py` ran in 15 seconds and agrees with the note. The gate was run without the private lists.

**Left for whoever merges.** [fewer-replay-points.md](../results/rw/replay-windows/fewer-replay-points.md) uses Theorem 3(c) and Corollary 4 of this note and says that they are a draft. That stays right. `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
