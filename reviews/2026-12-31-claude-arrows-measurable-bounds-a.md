# Report: A Family of Arrows is equivalent to Leftmost Paths and has measurable bounds

Written by Claude (claude-opus-5-6) on 2026-12-31 from [Arrows.md](../results/measurable/arrows/Arrows.md), [Stopping.md](../results/measurable/arrows/Stopping.md), [Maxima.md](../results/measurable/arrows/Maxima.md), [Proofs.md](../results/measurable/arrows/Proofs.md) and [section 4 of the shortlist](../results/program/finite-principles-shortlist/README.md#4-a-family-of-arrows) at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated), for all five files
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: Over PA, for each d ≥ 1, the arrow principle A_d (all widths) is equivalent to the path game principle L_d. Hence, assuming the reviewed bounds for Leftmost Paths, for each standard d ≥ 1 PA proves that A_(d+2) implies R(M_d) and that R(M_d) implies A_d. Here M_d is ZFC with at least d measurable cardinals, and R(T) says that every halting claim proved by T is true.
verdict: holds as written

No error, no gap, five minor points.

## The claim as I understood it

Fix d. The columns are the sets T ⊆ [n] that meet [d], and one more set B = [d+1, n]. Let q be their number. A diagram of width w assigns an allowed column to each of w points (row, column). A family is admissible if every block of 2^n rows carries q^w pairwise conflicting diagrams. A_d says: for every w ≥ 4 there is an n ≥ d+w+1 such that every admissible family has a member that works at some pair of levels w ≤ a < h ≤ n. Each of its arrows then stops (the end is exactly the visible part of the start, inside [a]) or advances (one end per row, at least as large as the start through h, with more than a visible marks). Advancing ends have the parity given by the first difference of the rows, and through level h they look like starts used somewhere in the family.

L_d is the finite game on one board with d grids. Keeper fixes a side and a bit strategy once, then names on each submitted play a path that must keep gaining marks. An earlier path, once submitted by Challenger, must stop gaining marks.

The equivalence is between the two sentences "for all w there is n" and "for all k there is N". The transformations change the sizes, and the text says so. The full question, with d = k = w and no extra column, is equivalent to "L_d for every d ≥ 1".

## What I read

- In full: the four files in `results/measurable/arrows/` named above, and the shortlist. In the shortlist I checked only section 4.
- The statement of the game in [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md), section 1. It agrees with the restatement in Proofs.md. I read its later sections only to see what is claimed.
- The pages [arrows](../principles/arrows.md) and [lp-plus](../principles/lp-plus.md), and the [summary for Leftmost Paths](2026-12-31-claude-lp-measurable-bounds-summary.md), for the exact form of the bounds assumed.

## Checked

**From L_d to A_d** (Arrows "Forward", with Stopping "Forward" and Maxima "Forward proof").

1. *The board is legal.* A start (y, S) with first three elements g < a < c and g ≤ d gives a tail at grid g, entry (a−1, c−2). All tail marks exceed both indices. Whether a path ending at t is allowed depends only on the first 2t bits. The order of entries is the order of the triples, and the column parity is the parity of c.
2. *The rows.* The plays compatible with Keeper's strategy form a block of 2^n rows. Its first differences all lie at the opponent's positions. So their parity is the column parity of Keeper's side: even for A, odd for B.
3. *The family is a partition.* Each member on the block fixes a fraction q^(−w) of all total assignments. Conflict means disjoint completions. So q^w members partition them. In each pass of the search every surviving member gains a known entry, so w passes suffice. All queries are at real starts.
4. *The stored selection.* After one filler round, and with one round to spare at the end, the live path has a mark beyond h. So its witness y agrees with x through bit 2h, and the visible part of U is the three header positions with the marks of the path.
5. *The answers.* I went through every case: T ≤ U; first difference never visible; fewer than three positions ever visible; three visible. In the last case the tail of T is a legal path on the same play, since (x, T) is itself a start. It precedes the stored path at the current cut, so it may be submitted, and its trace is then frozen.
6. *The levels.* With a the cut after the queries and h the cut d+2 filler rounds later, stopped traces lie in [a]. Grid selections have more than a marks through h. The default has h−d > a.
7. *The alphabet and clause 1.* A start T ≠ B meets [d], so it beats B at a visible position. So B is returned only when the start is (x, B), and that start is then the witness. In the diagonal problem B is never returned. Every other advancing end is the full column of a real start. A stopped end has its own start as witness.

**From A_d to L_d** (Arrows "Reverse", with Stopping "Recovering the windows" and Maxima "Encoding a board").

8. *The codes.* All codes are allowed columns. Their order is the order of candidates. The third position has the parity of j and lies below every tail mark. Each code, and B, misses 1 or 2.
9. *The union of families.* A procedure that forces failure in v queries on a homogeneous block gives a partition into bad assignments of size at most v. Adding B on every used row and on two fixed rows gives at most 2v+2 ≤ w entries. Padding to w needs at most w rows, and there are 2^n. This gives q^w members. A block with both parities has three rows that show both, and one of the three meets both parities. Since B_h contains h > a, an arrow from B cannot stop. So no member from such a block succeeds. On a homogeneous block the two fixed rows force parity p for every advancing arrow. All starts of the union lie in the reference set E_0, so clause 1 gives witnesses in E_0. I see no way for the union to create a start outside it. This was one of the two steps the source asks to have audited.
10. *One path fixed once.* This was the other. The end F on a row with a B answer is fixed. At the current and every later good level h some code agrees with (x, F) through h. So the code with the longest agreement ℓ has ℓ ≥ h for all of them. Its path cut at ℓ is legal on x, and its marks through ⌊h/D⌋ are those read from F_h. At such a level F_h has more than a ≥ 4 elements, so the code is not a three-element one. Its visible third position has parity p, so the entry belongs to Keeper's side.
11. *Progress.* The query {1, 2, H} beats F in its first two positions. It must stop, so a ≥ H and h > H from then on. That also shows that it was not asked before. If H were n there would be no later good level, which contradicts the answering procedure. So there is always room.
12. *Both kinds of record.* After the round every good pair has a ≥ H_0. So an old grid record has more than H_0 − 3 ≥ p_0 tail marks through the new cut. This uses D ≥ 9 and p_0 ≥ 1. An attacking code is larger than F at every good level from the end of its round on. I checked an earlier entry, the default, and the same entry. So it always stops, with one fixed answer, and no mark can appear in a later window.
13. *Count of queries.* One plus r rounds of 1 + D each, which is v.

**Changing the default side and persistence** (Maxima). Shifting by one bit exchanges the owners of bits, columns and default, and keeps order, delay and causality. One extra round removes empty replies in unused entries. A winning horizon stays winning when enlarged: paths at omitted entries have no marks below the smaller horizon, and truncation keeps a visible first difference.

**The index step** (shortlist, section 4). L_(d+2) implies L_(d+1)^+. Entry (0,0) of the last grid belongs to A and has no delay, since marks start at 1. It comes after all earlier grids and before the default. The other entries of that grid allow only the empty path. An empty live path fails the next inspection, since it would need more than p ≥ 1 marks. In the last round the record is never inspected or attacked, so any empty path of the same side will do. Then A_(d+2) ⇒ L_(d+2) ⇒ L_(d+1)^+ ⇒ R(M_d) ⇒ L_d ⇒ A_d. The two middle implications at R(M_d) are exactly the reviewed claims. The index is right. The reductions are uniform in d. The restriction to standard d comes only from the reviewed bounds.

**Base theory.** Every object after the choice of n or N is finite and bounded by a primitive recursive function. The existence of answering procedures and strategies uses backward induction over finite trees. I found no step that needs more than PA, and no changed order of quantifiers.

**By a small script of my own** (not kept; seconds; none of the repository's scripts was run):

- 14,000 ordered pairs of codes, d ≤ 3 and board horizon 2 or 3, all delay-compatible paths: order, parity, range, size, and that 1 and 2 are not both present.
- All 1,820 sets of four rows for n = 2. The homogeneous ones are 8 for even parity and 64 for odd parity, which are the numbers of strategies of A and B on reachable prefixes, and all split fully. In each of the other 1,748 some row meets both parities inside a triple.
- All nine largest conflicting families of width 2 on three two-valued arguments: each is a partition, and the search ends in two passes.
- 240,000 random cases of point 7, d ≤ 3.
- The inequality N > r for d < 40 and r < 60, in both forms, and the index shift for the default.

None of this tests the principle itself.

## Not checked

- The bounds for L_d and L_(d+1)^+ themselves. I used claims (1) and (2) of the [Leftmost Paths summary](2026-12-31-claude-lp-measurable-bounds-summary.md) as given, with their conditions: parts of the earlier grid draft, and a published theorem of Martin for the implication from R(M_d) to L_d. I did not look that theorem up.
- The theorems that Maxima.md, Stopping.md and Proofs.md state about their own principles, as separate claims. I checked the parts that the arrows use. Proofs.md is needed here only for the definition of L_d and for two general facts about partitions and homogeneous blocks. I read its two-map proof without auditing it. The plus versions are not needed.
- Linked and not read: README.md, Rooted.md, Complement.md, OneCube.md and Rows.md in the arrows folder, and the Conflicting Trees note. The argument does not depend on them. The search credited to Conflicting Trees is proved again in Maxima.md.
- The other four principles of the shortlist, and the comparison with published work there.

## Findings

1. Place: Arrows.md, "Reverse", first sentence, and Stopping.md, "Reverse", first sentence ("To solve r rounds of L_d").
   Problem: minor. The construction solves the form of L_d in which the default belongs to the side with parity d+3. For odd d this is side A, while L_d as defined has a B default. Neither text says so at this place. Maxima.md says it in its own reverse proof and proves that the two forms are equivalent.
   Repair: add "with the default of parity d+3; see Changing the default side". The change of side costs one more round.
2. Place: Arrows.md, "Reverse", "Put N = ⌊n/D⌋ > r", and the same in Stopping.md.
   Problem: minor. The inequality is stated without a reason.
   Repair: n > w ≥ 2v+2 = 2r(D+1)+4 ≥ D(r+1), which holds for r ≥ 1. The same bound gives w ≥ Dr, used for the first cut.
3. Place: Stopping.md, "Recovering the windows", the counts for old live records ("hence more than p_0 tail marks").
   Problem: minor. The step from more than H_0 visible marks to more than p_0 tail marks needs H_0 − 3 ≥ p_0, which is not said.
   Repair: H_0 ≥ D p_0 with D ≥ 9 and p_0 ≥ 1. Proofs.md has the corresponding line.
4. Place: Arrows.md, "Forward", first paragraph.
   Problem: minor. The direction is mostly a pointer to Stopping.md, which points on to Maxima.md. Those proofs are written for the alphabet of all subsets of [n]. The reader must check in three files that the answers stay inside the smaller alphabet and that the procedure never uses the larger one. It does not (point 7 above).
   Repair: one self-contained proof for A_d.
5. Place: shortlist, section 4, "The arrow reductions give A_i ↔ L_i".
   Problem: minor. There is no link to the section that proves it, and the result is stated in two notations: width w there, k here.
   Repair: link to Arrows.md, "Equivalence", and say that k is the width w.

I also followed the argument that clause 1 is needed (Arrows.md, "Why the incidence test matters"). It is right. It is not part of the claim.

## What the result depends on

- Claims (1) and (2) of [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md): checked by a second reader (Claude, claude-opus-5-6), assuming parts of [Grid-measurable-reflection.md](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md), which is a draft, and a published theorem of Martin.
- The equivalence of A_d and L_d depends on no large cardinal result.

## Verdict and confidence

**holds as written.** I am about 93 percent confident in the equivalence and in the index step. The measurable bounds also carry the uncertainty of the Leftmost Paths bounds, where the readers stated about 88 percent. I am the same model as those readers, so we may share blind spots.

What would change my mind: a good level at which the fixed end F agrees with no code for longer than the agreement used for the reply (point 10); a start in the union of families outside E_0 (point 9); or a query in the forward proof at which the submitted tail is not a legal path on the same play (point 5).

I changed no proof, no principle page and no status.
