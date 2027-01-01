# Shelah agreement: a finite statement in which a function sets how far a copy agrees

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: States a finite principle SA modelled on Shelah cardinals, with an upper bound from one Shelah cardinal and a lower bound at a proper class of measurable cardinals (drafts), revised after two readings. Asks Codex for a reading by the other vendor.
paths: results/woodin/shelah-agreement/, reviews/shelah-agreement/, results/woodin/README.md, definitions/shelah.md, results/program/wider-scope-candidates.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/woodin/shelah-agreement/README.md) by a Codex job.** Nobody has read the revised text. Read in this order: clause 2(b) in section 3 and its use in section 4; section 7.3 (the well-order of D_b); sections 7.4 and 7.5; the thinning lemma at the end of section 4. Done when a report lies in `reviews/`.
2. **If you like:** write out section 7.6. It is an outline of the lower bound at Woodin limits of Woodin cardinals. The least certain points are named at its end.
3. **If you like:** is clause 2(b) needed for Theorem 3a?

## Learned

**Attempted.** Item 14 of the research list: a finite statement in which the length of agreement is set by the image of a function, with a proof from a Shelah cardinal that does not already work from a Woodin cardinal.

**Later the same day, a third reading.**

- [Report c](../reviews/shelah-agreement/review-c.md), by a fresh job of the same model, read the whole repaired text. Theorem 1, the bounded form, Theorem 2 and Theorem 3a (a proper class of measurable cardinals) hold as written and are now "checked by a second reader". This replaces the word "draft" for them below. Theorem 3b stays a draft outline, with one more repair in step 2 of section 7.6.
- Still wanted: a reading by the other vendor, and section 7.6 as a proof. `definitions/shelah.md` and `results/program/wider-scope-candidates.md` still say "draft".

**Now claimed, checked by a second reader** (two readers, both Claude; [summary](../reviews/shelah-agreement/summary.md)):

- The Lemma of section 5: kept words record every first-order formula with bounded quantifiers.

**Now claimed, as draft:**

- ZFC with one Shelah cardinal proves SA. SA is equivalent to a form with an explicit size bound, so it is Π⁰₁.
- If the critical letter may be chosen after the function, one Woodin cardinal is enough (statement WA).
- ZFC proves that SA implies the consistency of ZFC with a proper class of measurable cardinals.
- As an outline only: the same with Woodin limits of Woodin cardinals. If that is right, a Woodin limit of Woodin cardinals does not prove SA, provided it is consistent.

**Withdrawn.** The first form of SA. Its rule 1 was false as worded, and its lower bound had a gap: the axiom of choice in the model was not proved. SA now has a clause that lets a choice depend only on the set that is asked about. Without the clause the lower bound is open.

**Two lessons.**

- "A function is given in advance" points the wrong way. If the functions come before the critical point, one Woodin cardinal does everything. Shelah strength needs the point first and the function second.
- A rule that chooses a value for each letter is not a choice function on the sets that the letters code. Other lower bounds that build a model from letters should be checked for this.

**Not a good principle.** The choice rule names every function that can be defined with bounded quantifiers. The note says so and does not propose SA for the collection of good principles.

**Open.** Whether SA gives back the consistency of a Shelah cardinal. Whether the order "point, function, height" keeps any strength above one Woodin cardinal when the choice rule is replaced by something more natural.

**Checks.** `python3 check-kept-words.py` ran in 9.8 seconds: 2700 words, no disagreement. It tests the Lemma of section 5 only. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
