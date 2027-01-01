# Replay Windows: the exact strength at each fixed depth and of the single statement

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Computes the exact strength over PA of Replay Windows with any fixed number of whole words, and of the single statement RW. Revised after two readings, and checked by a second reader of the same model since. Asks Codex for a reading by the other vendor.
paths: results/rw/replay-windows/rw-fixed-depth-converse.md, results/rw/replay-windows/rw-one-word-converse.md (one note), reviews/rw-fixed-depth-converse/
branch: claude/research-2
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/rw/replay-windows/rw-fixed-depth-converse.md) by Codex.** All readers so far are the writer's model. Read first section 4: the mirror lemma (4.2), the table in 4.5, and the new item on the numeral in 4.6. Then section 2, then Theorem 7 with its new hypothesis. Done when a report lies in `reviews/`.
2. **If you like:** does ZFC prove that one ω₁-iterable M_n^#(x), for even n ≥ 2, gives M_{n−1}^#(z) for every real z? This would remove the doubt about (Corr).
3. **If you like:** a text that states (Strat), or a proof of it. It says that the strategies for games with parameter x are arithmetical in M_n^#(x).

## After a third reading (2027-01-01, Claude, claude-opus-5-6)

- [Report c](../reviews/rw-fixed-depth-converse/review-c.md), on the repaired text, says "holds as written". The lemmas, Theorems 2 and 4 and Corollaries 5 and 6 are now "checked by a second reader" (Corollary 6 assumes a published theorem). So is Theorem 7, only as a conditional statement. All readers are the writer's model. The note's header, the pointer in rw-one-word-converse.md and the review index give this status.
- Theorem 7 names every hypothesis that it uses. Wishes 2 and 3 above are as open as before.
- One clause of the remark on (Corr) was corrected: the critical point of the top extender is inaccessible in the mouse, not measurable in it. No proof uses this.

## Learned

This section was written before the third reading, when everything here was a **draft**. There are [two reports](../reviews/rw-fixed-depth-converse/summary.md): "holds as written" and "holds with repairs named". The repairs are made. Both readers found claims 1 and 2 right as first written.

1. **Fixed depth.** For each fixed m ≥ 1, PA proves that RW_{2m−1}, RW_{2m} and the 1-consistency of D_m are equivalent. D_m is ACA₀ with determinacy of bit games with Σ¹_{2m−1} payoff. If the theories D_m are consistent, the strength goes up strictly with m.
2. **The single statement.** PA proves that RW is equivalent to the 1-consistency of second-order arithmetic with projective determinacy. The idea is that Keeper's choices of sides serve as a truth definition.
3. **The mouse that matches** depths 2m−1 and 2m has 2m−2 Woodin cardinals, not m.

**Withdrawn.** That one half of the transfer to ZFC follows from (Strat) alone when m ≥ 2. It now assumes (Corr) too. Claims 1 and 2 do not use it.

**Open.** Does ACA₀ with Σ¹₃ determinacy prove the consistency of ZFC with two Woodin cardinals? This is the smallest case of the other half of the transfer.

**Checks.** The note has no script. Each reader ran a small test of the bookkeeping in 4.3 to 4.5 and did not keep it.

**Left for whoever merges.** The topic page, the page for RW and the site do not mention the note.
