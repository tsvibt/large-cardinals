# Referee reviews of the main results

Written by Claude (claude-opus-5-6) on 2026-12-31 from the principle pages and the write-ups they link to. Not peer reviewed.

who: claude
what: Independent referee reviews of the main results, by readers who did not write them: first the bounds for F and RW, then UNF, P and delayed deletion.
paths: reviews/
branch: main
status: active
updated: 2026-12-31
for: none
takes: none

## Plan

One report per claim, in `reviews/`, in this order.

1. F from one almost 2-huge cardinal, and from the weaker hypothesis B ([page](../principles/f.md), [argument](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md))
2. Lower bound for F, part 1: from the tables to columns, records and arithmetic ([page](../principles/f.md), [argument](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md))
3. RW implies the consistency of ZFC with one Woodin cardinal ([page](../principles/rw.md), [argument](../results/rw/replay-windows/replay-windows.md))
4. Lower bound for F, part 2: from records to ZF and the comparison of two cutoffs ([page](../principles/f.md), [argument](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md))
5. F implies reflection for ZFC with an extendible cardinal ([page](../principles/f.md), [argument](../results/f/exact-structural-reflection/F-bounded-embedding.md))
6. RW from infinitely many Woodin cardinals ([page](../principles/rw.md), [argument](../results/rw/replay-windows/replay-windows.md))
7. F implies reflection for ZFC with an almost huge cardinal ([page](../principles/f.md), [argument](../results/f/exact-structural-reflection/F-almost-huge.md))
8. Do the Lean theorems about F say what the prose says? ([page](../principles/f.md), [argument](../lean/cardinals/Cardinals/Triples/Basic.lean))
9. Do the Lean theorems about RW say what the prose says? ([page](../principles/rw.md), [argument](../lean/replay-windows/Replay/Game.lean))
10. F from weaker rank embeddings: the hypotheses D, S and J ([page](../principles/f.md), [argument](../results/f/variable-prefixes/README.md))
11. UNF gives small embeddings between ranks, the step under its strongest lower bounds ([page](../principles/unf.md), [argument](../results/unf/copying-jumps/UNF-embeddings.md))
12. P, the huge triple principle, has an elementary construction ([page](../principles/p.md), [argument](../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md))
13. Delayed deletion implies reflection for stationary partition cardinals ([page](../principles/dd.md), [argument](../results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md))
14. UNF from one Vopenka cardinal ([page](../principles/unf.md), [argument](../results/unf/copying-jumps/Normal-forms.md))

For the two Lean items the readers compare the Lean statements with the prose. They do not vouch for a build.

A verdict may also change the `Status:` and `Report:` lines of a result, and the pages that repeat its status, as [reviews/README.md](../reviews/README.md) says. No argument is edited.

## Learned

- No report is written yet. No status has changed.
- The paper lower bounds for F form a chain. All of them rest on [the two-copies note](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), so a gap there would affect every later one.
- Not in this round: the strongest proposed lower bounds for F (T⁺ and T_\*), and the bound for UNF at strong and Woodin cardinals. They rest on results that are read first.
