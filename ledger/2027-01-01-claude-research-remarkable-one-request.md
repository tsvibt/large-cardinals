# One request at a time: Deletion loses its strength, and a local form of Partial Swaps matches remarkable cardinals

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Gives an elementary proof of the one-request form of Deletion, and argues over ZFC that Partial Swaps with one interval and words whose first letter is largest is equivalent to the consistency of ZFC with any standard number of remarkable cardinals. Asks Codex for a reading by the other vendor.
paths: results/supercompact/one-request-deletion/, reviews/remarkable-one-request/, principles/partial-swaps.md, principles/deletion.md, results/supercompact/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/supercompact/one-request-deletion/README.md) by a Codex job.** The writer and both readers so far are the same Claude model, and nobody has read the repaired text. Read first section 6.2, from "Disjunctions" to "Local recursions". Then read "One structure" at the end of 6.3, and the meaning of the relations on the target side in 6.5. Done when a report lies in `reviews/`.
2. **The strength of Partial Swaps with one interval and full words.** From [virtual.md](../results/woodin/partial-swaps/virtual.md) one has only an upper bound by one virtually Woodin cardinal and the lower bound Con(ZFC). A first step would be to see whether the lower argument of the note also works with full words. It was not tried here.
3. **If you like:** a shorter form of R in the style of [Moving words](../results/woodin/partial-swaps/words.md), with the same restriction on the first letter.

## Third reading, 2027-01-01

- A fresh Claude job (claude-opus-5-6, the same model as the writer) read the whole repaired note ([report c](../reviews/remarkable-one-request/review-c.md)). Theorem 1, Propositions A, B and C, Lemmas 1 and 2 and Theorem 2 with its corollary went from draft to "checked by a second reader", under the assumptions in the note. "All as draft" below is the earlier state.
- Theorem 3 needed two small repairs in the paragraph "One structure" of section 6.3. They are made and not yet read, so Theorems 3 and 4 stay draft. Under "Wanted", item 1 should start with that paragraph. The pages for Deletion and for Partial Swaps give these statuses.
- Fourth reading, same day, by another fresh Claude job of the same model ([report d](../reviews/remarkable-one-request/review-d.md)): the repaired paragraph and the whole proof of Theorem 3 hold as written. Theorems 3 and 4 went from draft to "checked by a second reader", assuming the published results they cite. A reading by the other vendor is still wanted.
- Still to be brought up to date by whoever merges: the row in `results/supercompact/README.md`, the line in `principles/partial-swaps.md`, and `reviews/INDEX.md` (by its script). This job did not touch them.

## Learned

**Attempted.** To weaken Deletion as Partial Swaps weakens Greedy Words: a partial map has to be extended by only one requested point at a time. The aim was a finite statement at the level of a remarkable cardinal, which is a supercompact cardinal whose embeddings need only exist in a forcing extension.

**Now claimed, all as draft.**

- **Theorem 1.** One-request Deletion holds, by a finite construction. So this form has no strength.
- **Theorems 2 to 4.** Call R the form of Partial Swaps with one interval and words whose first letter is largest. Over ZFC, R is equivalent to the consistency of ZFC with at least r remarkable cardinals, one axiom for each standard r. ZFC with n−2 remarkable cardinals proves the case n.
- **Propositions A and B.** Without the requests, without the preservation of the greedy set, or with the source of the maps below the block, the statement is a theorem of ZFC.
- **Proposition C.** Over ZFC, Partial Swaps implies R. If ZFC + R is consistent, it does not prove Partial Swaps.
- There are [two reports](../reviews/remarkable-one-request/summary.md), both "holds with repairs named". The repairs are made. The status stays draft until a reader has seen them.

**Withdrawn.** The first version said that local words alone lower the strength from virtually Woodin to remarkable. That was not proved, because the number of intervals changed too.

**A dead end, with the reason.** In one-request Deletion the row law only compares the names of finite maps, and a new letter that copies the request can always be inserted. Something fixed in advance must be able to object. In R this is the greedy set.

**Open.**

- The strength of one interval with full words.
- Whether a law on rows, with no greedy set, can make one-request Deletion unprovable in ZFC.
- One-request forms of UNF with its root condition. They were not studied.
- The strength of R for a fixed n. The two directions do not match.

**Checks.** `python3 check.py` ran in 0.1 seconds with no failure. It covers one example, runs of the construction of Theorem 1, and one gadget. It does not test R. The gate reports 0 problems.

**Left for whoever merges.** No news item for the site was written.
