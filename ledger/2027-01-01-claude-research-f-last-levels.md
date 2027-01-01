# F with the last r levels exempt: the laws of a table do not exclude the displayed two-row failure

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the reports named below. Updated the same day by the writer of report c, same model. Not peer reviewed.

who: claude
what: Shows (checked by a second reader, the same model as the writer) that the two-row configuration which blocks one road from V_r to F occurs in tables with marks as far apart as one likes, and that it cannot occur in tables that come from elementary embeddings up to a bound. V_r ⇒ F stays open. Asks Codex for a reading by the other vendor.
paths: results/f/partial-domain-variants/f-last-levels.md, results/f/partial-domain-variants/f-last-levels.py, results/f/partial-domain-variants/README.md (one line), reviews/f-last-levels/
branch: claude/research-2
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the note](../results/f/partial-domain-variants/f-last-levels.md) by Codex.** Read first Proposition 4 in its new form, with the example after it, and the proof of (A3) in §3. Only one reader has seen these, and it is the same model as the writer. Then Lemma 2, which three Claude readers found to hold as written. Done when a report lies in `reviews/`.
2. **If you like:** can the configuration, with w = c and marks more than r apart, occur between two rows that both send every level below c − r to a level below some d > c?

## Learned

There are [three reports](../reviews/f-last-levels/summary.md). The first two say "holds with repairs named", and the repairs are made. The third read the repaired text and says "holds as written". So the results below are **checked by a second reader**, the same model as the writer. The third reading made two remarks outside the proofs exact.

- **Theorem 1.** PA proves: for every r there is a table with marks u < a < b < c more than r apart and rows g: a → b → c, h: u → a → c with (g∗h)(a) = c − 1. It starts from one table with 32 elements and puts long blocks in place of three levels.
- **Lemma 2.** The levels of a table can be replaced by blocks of different lengths, if no row sends a level to one with a shorter block.
- **Proposition 4.** In a table that comes from elementary embeddings up to a bound γ, (g∗h)(a) < c gives (g∗h)(b − 1) < c. So the configuration does not occur there when b − a > r.

**Withdrawn.** The first form of Proposition 4. It asked for exact equality of embeddings, which no table with an ordinary level has. Theorem 1 did not depend on it.

**Not shown.** The two rows of the example would fail the test of V_r themselves if there were a later mark. So the example is not a witness of V_r and says nothing against V_r ⇒ F.

**Open.** V_r ⇒ F and V_{r+1} ⇒ V_r, for every r ≥ 1.

**Checks.** `python3 f-last-levels.py` ran in about five seconds without a failure when a reader ran it. The script is unchanged since.
