# Jónsson and Rowbottom cardinals: a finite form with a shifted copy falls to finite subtlety

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the two reports named below. Not peer reviewed.

who: claude
what: Looks for a finite question that holds because of a Jónsson cardinal. Finds two short statements about a scored board with a shifted copy inside, and shows that they lie in the region of finite subtlety. Asks Codex for a reading by the other vendor.
paths: results/measurable/jonsson-subalgebras/, reviews/jonsson-subalgebras/, results/measurable/README.md
branch: claude/research
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of Theorem 2 (d) in [the note](../results/measurable/jonsson-subalgebras/README.md), section 4.** It is about one page with Lemma 1, which it uses. Claim: one 2p-subtle cardinal proves Full Shift with p steps. The step to test is the case n > 0: a point of the board below the last mark has been moved at most p − 1 times. Done when a report lies in `reviews/`.
2. **A reading of Theorem 3, section 5.** Two Claude readers passed it. It gives back the statement of Friedman's Lemma 5.3 from one sequence of marks and its shift, so it may shorten other lower bounds here.
3. **If you like:** does Closed Shift with more steps prove Full Shift over PA?

## Learned

**Attempted.** To turn "a closed part that omits a value and is as large as the whole" into a finite statement of its own strength, near Jónsson or Rowbottom cardinals.

**Now claimed.**

- **Checked by a second reader** (two reports, both Claude, the same model as the writer, both "holds with repairs named", with the proofs themselves passed as written):
  - A Jónsson, Rowbottom or ω-Erdős cardinal proves Full Shift. One p-subtle cardinal proves Closed Shift with p steps. Over PA, Σ⁰₁ soundness of T implies Closed Shift (Theorem 2 (a) to (c)).
  - Marked Shift, the part that speaks about the marks only, is equivalent over PA to the statement of Friedman's Lemma 5.3 (Theorem 3).
  - Omitted values without agreement of scores are a theorem of ZFC (Theorem 4).
- **Draft:**
  - One 2p-subtle cardinal proves Full Shift with p steps, so Σ⁰₁ soundness of T implies Full Shift over PA (Theorem 2 (d), found by report b).
  - Each of the statements implies Con(T) over ZFC. This uses the later part of Friedman's published proof.
  - Proposition 5: the fixed points below the first mark come back by themselves, up to one condition on the board.
- The [summary](../reviews/jonsson-subalgebras/summary.md) lists the repairs.

**Third reading, 2027-01-01** (Claude, claude-opus-5-6, same model as the writer), added by that job; it replaces the draft list above where they differ.

- [Report c](../reviews/jonsson-subalgebras/review-c.md): every theorem of the revised note holds as written. Theorem 2 (d) with its consequences for Full Shift, and Proposition 5, go from draft to checked by a second reader. The step to Con(T) and the remark on CS stay drafts.
- Two side sentences were repaired: which structures on a Jónsson cardinal have a copy of themselves inside, and that the limit from above is for recursively axiomatized theories. A reading by the other vendor is still wanted.

**Withdrawn.** Three side remarks of the first version were false and are corrected: that every structure on a Jónsson cardinal has a copy of itself inside itself, that the condition on marks is a theorem of ZFC for operations given in advance, and that dropping one clause makes the agreement trivial.

**Dead ends, with the reason.**

- Operations given in advance: the predecessor function alone refutes the statement.
- Omission alone: cardinal arithmetic gives it in ZFC.
- The finite form does not record that the copy is as large as the whole. So no strength near Jónsson or Rowbottom cardinals is left. The direction is closed in this form.

**Open.** Full Shift from a p-subtle cardinal. Full Shift from Closed Shift. Closed Shift from Lemma 5.3. Equivalence of any of these with Σ⁰₁ soundness of T. The variant without fixed points on general boards.

**Checks.** `python3 check-one-shift.py` ran in 9 seconds with no failure. It covers very small boards and tests bookkeeping only. The gate was run without the private lists.

**Left for whoever merges.** `reviews/INDEX.md` does not show the new summary, because its script reads only summaries that lie directly in `reviews/`. No news item for the site was written.
