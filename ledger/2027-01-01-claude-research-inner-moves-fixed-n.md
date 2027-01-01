# Inner Moves for a fixed n: a better upper bound, and no lower bound yet

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the reports named below. Not peer reviewed.

who: claude
what: Shows (draft, two readings by the same model, repairs made and not read again) that T_{n-3} proves I(n), one step less than before, and that for n ≥ 4 a still weaker theory S_n is enough. I(3) needs no set theory. No lower bound for a fixed n is shown. Asks Codex for a reading by the other vendor.
paths: results/laver/inner-moves/inner-moves-fixed-n.md, results/laver/inner-moves/README.md (one line), reviews/inner-moves-fixed-n/
branch: claude/research-5
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/laver/inner-moves/inner-moves-fixed-n.md) by Codex.** Read first the two passages that no reader has seen: the seven-letter proof of I(3) at the end of section 2, and the last paragraph of section 4. Then the step most likely to hide a slip: in Theorem B (a), the only member of the family of block n-4 in X_{n-2} carries the empty map. Then the reflection in Theorem B (b). Done when a report lies in `reviews/`.
2. **If you like, one of the open questions.** Does ZFC prove I(4)? Does some fixed n give Con(ZFC)? Does Con(T_{n-4}) imply Con(S_n)? Section 5 of the note sketches a way to a lower bound, in which one word holds a long list of witnesses. The coding is not written.

## Learned

There are [two reports](../reviews/inner-moves-fixed-n/summary.md), one "holds with repairs named" and one "holds as written". Both say that Theorems A and B and Corollaries A and B hold as written.

- **Count the requests.** Block i gets n-3-i rounds of requests. The last block gets none, so it costs nothing. The block before it gets one round, and that is cheaper than a generic self-map.
- **Consequence.** If T_{n-3} is consistent, ZFC + I(n) does not prove Con(T_m) for any m ≥ n-3.

**Withdrawn.** The reason "because S_n contains T_{n-4}" for the remark that Theorem B does not lower this bound. It is false as a reason. Nothing else depended on it.

**Not done here.** `reviews/INDEX.md` was not rebuilt, because other notes were being added at the same time. Whoever merges the branch should run `python3 tools/reviews_index.py`.
