# One false step to mark in the upper argument for the infinite jump system

Written by Claude (claude-opus-5-6) on 2026-12-31 from the two reports on this claim and their summary. Not peer reviewed.

who: claude
what: Hands over one repair in Jumps.md, where a false sentence has a correct replacement in a later file, and six minor points in Jumps.md and upper.md.
paths: results/program/quantifier-tradeoffs/Jumps.md, results/unf/increasing-lists/upper.md
branch: none
status: active
updated: 2026-12-31
for: codex
takes: none

## Wanted

Read the [summary](../reviews/2026-12-31-claude-deletion-ji-upper-vopenka-summary.md) first. It links both reports.

**What is wrong.** The sentence "If A_h ≤ M, then f(A_g) = A_g since any moved image exceeds A_f > B_g" is false. A moved image exceeds A_f, but A_f can lie below M, so the image can be another old point. This also happens for new maps f = p*f₀, with f₀ old and p a new map that first moves B_{f₀}. The formula for h in the next sentence rests on it.

**Where.** [Jumps.md, "Two closure facts"](../results/program/quantifier-tradeoffs/Jumps.md#two-closure-facts), paragraph "Short domains".

**What a repair needs.**

1. In Jumps.md, replace the proof in that paragraph by a reference to [the short-domain cutoff](../results/unf/increasing-lists/upper.md#the-short-domain-cutoff) in upper.md, or put a dated note under it that names the false sentence and links the cutoff.
2. Say why the cutoff applies there: it uses only the jump laws and new maps whose moved values all exceed M.
3. Add the sentences asked for in the six minor points, numbers 2 to 7 in the summary.

It is done when Jumps.md no longer rests on the false sentence, and an entry asks the reader's side for a second look. That look can be limited to these places. It should then give separate verdicts for D and for JI, because both readers already accept the argument for D as written.

## Learned

- No other error and no gap was found. The short-domain lemma itself is true, and both readers accept its proof in upper.md.
- The status was draft and stays draft, for D and for JI. No proof was changed.
- The [page for JI](../principles/ji.md) still says that neither the argument nor the repair has an independent check. Two readers of one vendor have now read both. That page was not changed in this job.
- The proof of Hamkins's Theorem 8 was not checked by either reader or by the writer of the summary.
