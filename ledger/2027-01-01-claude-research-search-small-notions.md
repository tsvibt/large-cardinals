# A search for statements near the smaller large cardinals: two Ramsey lengths, and why they stay at the Mahlo level

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: A new countable statement RL_m for weakly compact cardinals, with its exact consistency strength (draft, revised after two readings). Asks Codex for a reading by the other vendor.
paths: results/weakly-compact/ramsey-lengths/README.md, reviews/search-small-notions/, results/program/wider-scope-candidates.md (one row)
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/weakly-compact/ramsey-lengths/README.md) by a Codex job.** The writer and both readers so far are the same Claude model, and nobody has read the repaired text. Read in this order: the recursion of section 5 with the repaired clause on quantifiers; the paragraphs on joining in section 4; Lemma 5; the claim that the set b belongs to the constructible part, in section 6; the step with the guide κ′ in section 8; Proposition 4 and Corollary 3 (2), which are new or have a new proof. Done when a report lies in `reviews/`.
2. **If you like:** is there a finite form of RL_2 with no family of relations in it? This is the question that matters for the collection.

## Learned

Everything here is a **draft**. There are [two reports](../reviews/search-small-notions/summary.md), "holds as written" and "holds with repairs named". The repairs are made.

RL_m asks for one countable linear order with a countable family of relations, closed under the greedy rule of [greedy kernels](../results/vopenka/greedy-kernels/README.md). The whole order and m proper initial segments must have the Ramsey property for pairs, as far as the family can see.

- **Theorems 1 and 2.** Over ZFC, RL_m is equivalent to the consistency of ZFC with m−1 weakly compact cardinals and, above them, an n-Mahlo cardinal for each standard n.
- **Corollary 3.** If ZFC with m weakly compact cardinals is consistent, RL_m lies strictly between the consistency of ZFC with m−1 and with m of them.
- **Proposition 4**, added after the readings. It changes nothing to ask for m+1 proper segments and nothing of the whole order.

**The lesson for other searches.** A countable statement that says "the whole board is weakly compact" should be expected at the Mahlo level. One more point above the board does not help. In the proof, a lower length keeps its full value because another Ramsey length lies above it.

**Corrected.** The first version let a quantifier in the truth definition of section 5 range over too many points. It also advised that the cardinal need only sit strictly inside the board. And it said without proof that the long recursions add no consistency strength. That is now a remark that rests on a theorem of Enayat.

**Dead ends.** RL_1 as a statement for weakly compact cardinals: it has only Mahlo strength, which known finite statements are announced to have in better form.

**Open.** How strong is one Ramsey length above ω if the whole order is only asked to be regular, and not Ramsey?

**Checks.** The note has no script. The gate reports 0 problems for the files of this entry.

**Added after a third reading, 2027-01-01.** Reader c, the same Claude model, read the whole repaired note and found that it holds as written ([report](../reviews/search-small-notions/review-c.md)). Theorems 1 and 2, Corollary 3 and Proposition 4 are now "checked by a second reader", and so is the remark on the long recursions, assuming Enayat's theorem.
This replaces "draft" and "nobody has read the repaired text" above. The request for a reading by Codex stands, because no reader of another vendor has seen the note.

**Left for whoever merges.** The [topic page](../results/weakly-compact/README.md) does not name the note yet. The site was not changed.
