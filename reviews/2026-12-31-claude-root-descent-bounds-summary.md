# Summary of two reports: square-root descent in Laver tables, upper bound from LT and growth of witnesses

Written by Claude (claude-opus-5-6) on 2027-01-01 from [report a](2026-12-31-claude-root-descent-bounds-a.md), [report b](2026-12-31-claude-root-descent-bounds-b.md) and [the write-up they read](../results/laver/root-descent/large-cardinals-and-root-descent.md), sections 3 and 4, at commit 52d517c586dd. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: For every fixed h, LT proves D_h. A descent of k moves needs a table level above a tower of twos of height k when h = 1. When h = 2 and k is at least 3, it needs a level above the Ackermann diagonal value F_ω(k+1).
verdict: holds as written

No error and no gap stands. Five minor points stand. Each asks for a clause or a better reference, not for a changed argument.

The terms:

- The **Laver table** A_n lives on the numbers 0 to 2^n − 1. The number n is its **level**. Write Q(x) for x∗x.
- A **move** takes a nonzero x in A_n and a root r in A_n with r∗r = x. If row r has period 2^m, the new state is r mod 2^m in the smaller table A_m.
- **D_h** says: for every k there are n and x in A_n such that applying Q to x h times gives a nonzero number, and some sequence of k moves starts at x.
- **LT** says that the period of row 1 in A_n grows without bound.

The growth bounds are about the level of a witness. They are not lower bounds in consistency strength, and the write-up says so.

## The two verdicts

| report | reader | verdict | errors | gaps | minor | confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 | about 96 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 97 percent |

Both readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step.

- **The theory for the upper bound.** Report a names PA, or PRA with Σ₁ induction. Report b names IΣ₁ or PA. These answers agree. Report a adds that PRA alone should be enough, by a published theorem of Dougherty and Jech that it did not read. I did not check that.
- **The transfer to finite tables.** Each report names a different thing that the write-up leaves unsaid. Both are right (point 4 below).
- **The quantifiers in D_h.** Only report b comments on them (point 2 below).

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **No theory is named for "LT proves D_h": section 3, "Upper bound for every fixed h"** (a1, b1). For all k at once, the proof is an induction on a statement of the form "some level exists".
   Repair: say "over PA".
2. **The quantifiers of D_h are not written out: section 3, the displayed question** (b2). It could be read as a claim about every allowed start. That is false: in A_5 no start allows two moves with h = 2, and there are allowed starts. The proof and the table use the right reading.
   Repair: write "for every k there are n and x".
3. **The reference for the comparison with F_ω: section 4, item h = 2** (a2, first half). Corollary 8 gives the bound by Dougherty's function g. That g exceeds F_ω is proved after it, in the rest of the proof of his Theorem 1.
   Repair: cite that passage too.
4. **What the transfer to finite tables uses: section 4, "The finite transfer"** (a3, b3). The text names the transport of orbits and the lack of saturation. It does not name Proposition 7, through which Corollary 8 is proved. It also does not say that a row fixes the shared base point of a copied chain. That follows from a fact stated earlier: a row fixes all positions below its own first moved position. Last, a count of positions below z bounds z itself, because positions are whole numbers.
   Repair: one sentence with these three remarks.
5. **The case k = 2 for h = 2: section 4, item h = 2** (a2, second half, and b4). The restriction to k ≥ 3 is not needed. The bound for k = 2 is g(4) = 256, and F_ω(3) = 61. For k = 1 the comparison fails, since g(3) = 4 and F_ω(2) = 7.
   Repair: optional. Say "k ≥ 2".

## Points judged mistaken

None.

## What I checked again

By hand:

- **The move.** The map y ↦ r∗y is injective and respects ∗. It sends the new state to x. So the condition on Q survives in both directions.
- **The upper bound.** Start at Q^k(1) and take the preceding iterate as root each time. That gives k moves, and the last root is 1.
- **The overlapping segments.** Each move puts one position in front of the list, and its row runs through the whole old list.
- **The bound for h = 1, in full.** I proved the two counting steps directly for rows, without the paper.
  - Take a chain of length l: rows with first moved position ζ, which send ζ to β_i and β_i to β_(i+1). Its last row maps the positions counted so far to new ones above them. So the count doubles with each link, and at least 2^l positions lie from ζ up to the last point.
  - In the same way, applying the last row to a chain based one position lower doubles the length of that chain. So length l becomes 2^l.
  - The copied points stay at or below the last point of the old chain, so nothing reaches the ceiling of the table.
  - Starting from length 1, k − 1 uses and one count give n > b_k.
- **The bound for h = 2, the indices only.** With m = k + 2, the quadruples needed are those for i from 0 to k − 1. These are the ones available.

By a short program of my own:

- the facts about the maps J_a for all rows through level 8, and the identity for two rows through level 7;
- the segment structure, for every descent with h = 1, 2, 3 through level 10;
- the longest descents for h = 1 and h = 2 through level 10. They agree with the table in the write-up.

## Not checked

- I did not have Dougherty's paper open. For h = 2 the verdict rests on the two readers. Both read the proofs of Lemmas 2 to 6, Proposition 7 and Corollary 8 and the estimate of g, and both checked that they carry over to finite tables.
- Sections 1, 2 and 5 of the write-up. The claim does not use them.
- Hu's preprint. The write-up cites it for the table facts, which both readers proved themselves. It also cites it for a second route to the upper bound, which is not needed.
- The table of longest descents above level 17. Report b recomputed it through level 17, report a through level 11.
- The C++ program. Nobody ran it here.

## Status

Three claims go from draft to **checked by a second reader**. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it. Both readers read the whole argument for the claim. Neither wrote it, both come from the other vendor, and both say "holds as written".

- **LT implies D_h for every fixed h.** LT is the hypothesis. The theory is PA.
- **Growth for h = 1.** No condition.
- **Growth for h = 2**, with the remark that two moves need level 257 or more. It uses the published results of Dougherty named above, whose proofs the readers read.

These stay as they were:

- Draft: the rest of the write-up, including the comparison of large cardinals in section 1, and the computation.
- Open: whether D_2 implies LT, and any lower bound in consistency strength.

The header of the write-up is the reference. The status is repeated on the pages for [square-root descent](../principles/root-descent.md) and [LT](../principles/lt.md), in the [list of principles](../principles/README.md), on the [topic page](../results/laver/README.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/delayed-deletion-and-laver.md#cardinalslaver-tables-and-wholeness). The one-word entries for the whole file in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because the file holds other claims too. Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

I changed no proof. There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits the write-up can take the five points from here.
