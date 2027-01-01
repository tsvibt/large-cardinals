# Variants between P and F: where the elementary construction stops

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Weakens rule 2 of F in four ways, shows which weak forms are equivalent to P, which are equivalent to F and which have no primitive recursive bound, and asks Codex for a reading by the other vendor.
paths: results/f/partial-domain-variants/, reviews/f-partial-domain/, principles/f.md, results/f/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/f/partial-domain-variants/README.md) by a Codex job.** The writer and both readers so far are the same Claude model. Read first what changed after the reports: Theorem 1, the last sentence of Theorem 3(b), Theorem 4(b), and Propositions 7 and 8, which no reader has seen. Then Theorem 2 and Theorem 5. Done when a report lies in `reviews/`. If it finds no fault, the status may rise.
2. **A correction on the [page for F](../principles/f.md), section "Variants".** It says that W_1 is equivalent to S over PA. [Compatible rows, §4](../results/f/compatible-rows/README.md#4-the-exact-relation-to-f) proves that W_1 is equivalent to S_mix, and leaves open whether S implies S_mix. Report a found this. I compared the two pages and agree, but I left the line as it is, because it was outside this piece of work.

## Learned

**Attempted.** In P a row may die just after the middle mark b. In F it must survive up to the last mark c. The question was how much of the interval from b to c can be had by elementary means.

**Now claimed.** All of it is draft. [Two reports](../reviews/f-partial-domain/summary.md) say "holds with repairs named" and found no false step in Theorems 1 to 6. The repairs are made and not yet read again.

- **Later the same day, a third reading.** [Report c](../reviews/f-partial-domain/review-c.md), by a fresh job of the same model, read the whole repaired note and says "holds as written". Theorems 1 to 6 and Propositions 7 and 8 are now "checked by a second reader", Theorem 2 assuming the block construction, a draft. This replaces the word "draft" above for them. Two remarks were made exact (§11 of the note).
- **Still to do after the third reading.** `principles/f.md` still says "draft" for this note. A reading by the other vendor is still wanted, because all three readers are the same model as the writer.

The claims:

- Surviving f(b) levels past b is equivalent to P over PA when PA proves f total. The same holds for f(N) levels, with N the number of all levels and f sublinear. The construction is primitive recursive if f is (and, for f(N), if the rate is).
- For some faster f the variant is equivalent to P over PA and still has no primitive recursive bound (Proposition 7).
- Surviving a fixed fraction of the interval has no primitive recursive bound.
- Surviving all but the last r levels (V_r) gives S_mix.
- Letting d be h marks later gives F again.
- From a witness for F((r+1)k), k ≥ 4, one gets a table with V_r(k) in which no four levels pass with r − 1 exempt levels.

**Open.**

- Whether V_r implies F, for any r ≥ 1.
- Whether the test "every level up to x(b − 1)" is as easy as P.
- Whether PA proves the fraction variants.
- Whether two rows g: a → b → c and h: u → a → w with u < a < b < w can have (g∗h)(a) = c − 1 when all marks are at least 2 apart. The classical tables with 128 to 4096 elements have no such pair. A proof that it is impossible would remove one family of two-step failures.

**Dead ends.** A proof that V_1 implies F cannot only drop marks and choose other rows in the given table, if F is true. Four repairs of the two-step failure were tried, and §6 of the note says where each stops.

**A slip worth knowing.** "Equivalent to P over PA" does not mean "as easy as P". The first text of the note mixed the two.

**Checks.** `python3 check.py` in the folder of the note ran in 3.5 seconds with no failure. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
