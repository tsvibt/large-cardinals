# Report: A Family of Arrows is equivalent to Leftmost Paths and has measurable bounds (reader b)

Written by Claude (claude-opus-5-6) on 2026-12-31, 23:10 local time, from `results/measurable/arrows/Arrows.md` and the files listed below at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: For each d ≥ 1, PA proves that the arrow principle A_d is equivalent to the path game principle L_d. So, given the reviewed bounds for Leftmost Paths, for each standard d ≥ 1 PA proves that A_(d+2) implies R(M_d) and that R(M_d) implies A_d. Here M_d is ZFC with at least d measurable cardinals, and R(T) says that every halting claim proved by T is true.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4.

## The claim in my words

Fix d. A point is a pair of a row (2n bits) and a column. The columns are the subsets of {1, ..., n} that meet {1, ..., d}, and one more column B = {d+1, ..., n}. A diagram of width w fixes the values of a partial map at w points. Each value is a column, and the row does not change.

A_d says: for every width w ≥ 4 some n ≥ d+w+1 works. To work means this. Take any family in which every 2^n rows carry the largest possible number of pairwise conflicting diagrams. Then some diagram and two levels w ≤ a < h ≤ n pass three tests. Seen through level h, every end is a start of the family. Each arrow stops (its end is the whole visible part of its start, inside [a]) or advances (its end is not smaller through h and has more than a marks there). Advancing arrows have one end per row, and the third member of that end has the parity of the first difference with every other advancing row.

L_d is the one-board game with d grids and a last default entry owned by B. L_d^+ has one more A entry before the default. Both say: for every number of rounds some horizon lets Keeper win on every board.

The chain is A_(d+2) ⇒ L_(d+2) ⇒ L_(d+1)^+ ⇒ R(M_d) ⇒ L_d ⇒ A_d. Links one, two and five are checked here. Links three and four are the assumed bounds.

## Read

- In full: `principles/arrows.md`, and `Arrows.md`, `Stopping.md`, `Maxima.md`, `Proofs.md` in `results/measurable/arrows/`.
- In full: `results/program/finite-principles-shortlist/README.md`. Only its section 4 is judged.
- `results/measurable/grid-and-path-windows/One-board-leftmost-paths.md`, the result statement and section 1. Section 2 and the start of section 3 were only skimmed.
- `principles/lp-plus.md` and the summary of the two reports on Leftmost Paths, for the exact form and conditions of the assumed bounds.

The fixed-level argument in Arrows.md uses these passages of the other files, and I checked each of them: in Maxima.md "The extremal family", "Changing the default side", "Forward proof" with "Answering one entry", and "Encoding a board"; in Stopping.md "Forward" and "Recovering the windows"; in Proofs.md "The starting principle".

## Checked, line by line

**The two statements of L_d agree.** Proofs.md and section 1 of the one-board note have the same board, delay, comparison at the old cut, and inspection of strictly older records only.

**Changing the owner of the default.** Shifting the play by one bit exchanges the owners of all bits. Entry (i, j) goes to (i, j+1), and a mark t goes to t+1. Delay, order, legality and quiet windows carry over. The cut drops by one, and the old live counts are still enough. A reply in an unused entry is an empty path. It fails the next inspection, and the one additional round supplies that inspection.

**Counting.** A diagram of width w fixes a fraction q^(-w) of the total maps on its rows, where q is the number of columns. Two diagrams conflict exactly when no total map extends both. So q^w pairwise conflicting diagrams partition the total maps. In the search, a surviving diagram conflicts with the realized-so-far candidate at a start not known before the pass. So it gains a known start in each pass, and w passes of at most w queries suffice.

**L_d implies A_d.**

1. The board is legal. With header g < b < c, the entry is (b−1, c−2) in grid g. Both indices are below every tail mark, and the column has the parity of c. An initial segment ending at t needs agreement through bit 2t only.
2. The parity is right. If Keeper owns the odd bits (side A), rows split at even positions only, and A owns even columns. The other side is symmetric. The default has third member d+3, which is why the default's owner must be chosen by the parity of d+3.
3. The hypothesis is used on the set of 2^n rows compatible with Keeper's strategy.
4. A live path has a mark beyond the last cut h, because one more inspection could follow. So its witness agrees with the row through bit 2h, and its visible part is the header with the marks of the path.
5. Take a start (x, T) and the end U stored on its row. If T ≤ U, or if the first difference stays invisible, then U advances. Otherwise T meets [d], since U ≥ B. Either fewer than three members of T will ever be seen and the trace is already complete, or the tail of T is a legal path on the same play and may be submitted as a quiet record. It precedes the stored path by entry, or at a difference that is already visible. So the returned trace is the trace at h. It lies in [a] and it is a column, since min T ≤ d is visible.
6. After d+2 filler rounds a live grid end has more than a marks through h. The default has h−d > a.
7. Every end has its witness in the family. A stopped end projects to its own start. A grid end comes from an actual start. The end B can be returned only to the start with column B on the same row, which is then itself in the family. So the temporary points (x, B) never leak into test 1. This is the step where the fixed-level version could have failed, and it is right.
8. The number of rounds is enough. A query costs at most seven halvings of the reserve (two setup rounds, four visibility decisions, one attack), and ten are paid.

**A_d implies L_d.**

1. The board codes lie among the allowed columns, their headers order the entries correctly, and the parity correction makes the third member have the parity of j. The bound n ≥ d+w+1 gives ⌊n/D⌋ > r.
2. Suppose that on every homogeneous block failure can be forced in v queries. Adding the start at B on every used row and on two fixed rows needs at most 2v+2 ≤ w entries. Padding to exactly w keeps a partition, so each block gets q^w conflicting diagrams.
3. A start at B must advance, since its visible part contains h > a. On a homogeneous block the two fixed rows then force the right parity. On a mixed block there are three rows with both parities, and three advancing rows cannot all pass the parity test.
4. Every member of the union starts in the reference set. So test 1 for the whole family gives test 1 for the reference set. The union creates no new starts. The source asked for an audit of this step, and it holds.
5. So some homogeneous block lets one answer v queries and keep a good pair of levels. Having 2^n rows forces a split at every position of one parity and nowhere else. That is a bit strategy for the other side.
6. The reply is fixed once. Let ℓ be the longest simultaneous agreement of the row and the fixed end with a reference point. Each later good h has a witness with agreement at least h, so ℓ ≥ h. The path cut at ℓ is legal and agrees with the end at all those levels. The source asked for an audit of this step too, and it holds.
7. The query {1, 2, H} at a row with a fixed end beats that end, so it stops, so a ≥ H, and the least good level rises. One increase raises a for all rows at once. This is why 1 + r(D+1) queries suffice.
8. An older live path has at least H_0 − 2 marks through the new cut, which is more than the old cut. An older attack beats the fixed end at every later good level, so it stops, and its fixed answer shows that it has no later visible mark.

**Padding: L_(d+2) implies L_(d+1)^+.** Entry (0, 0) of the last grid belongs to A, and its delay excludes no position. All other entries of this grid carry only the empty path. A live reply there fails at the next inspection. In the last round it may be replaced by an empty path of the same side in an original grid. Both sides have such an entry, since N ≥ 2.

**Indices and base theory.** The assumed bounds are L_(d+1)^+ ⇒ R(M_d) for d ≥ 0 and R(M_d) ⇒ L_d for d ≥ 1, each over PA for each standard d. They are used in exactly this range. The reductions use finite games and explicit bounds, so PA is enough. No quantifier over d is moved inside.

**A small script of my own** (not kept) tested local steps and found no failure:

- 1140 board codes for d ≤ 4 and N ≤ 4: order, parity, range and delay.
- 20575 pairs T > U for n ≤ 8: the larger set gives the earlier path.
- All 4-element sets of 4-bit rows: each of the 1748 mixed sets has a mixed triple, and each of the 72 homogeneous ones splits fully.
- The budget inequalities for d < 30 and r < 60.

It did not test the principle, and it is no evidence for the large cardinal bounds.

I also followed the changes for the full question (d = k = w, without the column B). They are right as far as I can see. They are not part of this verdict.

## Not checked

- The bounds for L_d and L_d^+ themselves. They are assumed, with their own conditions: parts of `Grid-measurable-reflection.md` and published theorems of Martin. I looked up no published theorem, because the steps judged here cite none.
- The two-map proofs in Proofs.md, the reverse proof and the plus version in Maxima.md, and the full-cube claim of Stopping.md, as claims of their own. I read them, but the verdict does not cover them.
- `Rooted.md`, `Complement.md`, `OneCube.md`, `Rows.md`, `Checks.md`, the README of the folder, the Conflicting Trees note, and the source's scripts. The argument does not need them. The search that is credited to Conflicting Trees is proved again in Maxima.md.
- Nothing was checked in Lean.

## Findings

All four are minor.

1. Place: Arrows.md, "Reverse", first sentence; also Stopping.md, "Reverse".
   Problem: the argument builds a winning Keeper for the game whose default is owned by the side of parity d+3. For odd d that side is A, while L_d as stated has a B default. Neither text says so at this place.
   Repair: add "with the default convention of Maxima.md; the change of default side then gives L_d at the cost of one round".
2. Place: Stopping.md, "Recovering the windows", "Maintain Dp_0 ≤ H_0".
   Problem: this inequality is enough for live records. For quiet records one needs that a time t > p_0 has Dt > H_0, which means p_0 = ⌊H_0/D⌋. That is true in every round after the first, by the definition of q, and the first round has no older record.
   Repair: say that p_0 = ⌊H_0/D⌋ from the second round on.
3. Place: Arrows.md, "Forward", third paragraph.
   Problem: the values a, h, the stored end U and the number of rounds come from Stopping.md and Maxima.md, where the columns are all subsets. The reader must put together three files to see that the end B is returned only to a start at B. The reason, that every other column has a visible member in [d], is stated for the diagonal question only.
   Repair: one sentence in the item on the fixed version.
4. Place: shortlist, section 4, the padding argument.
   Problem: it does not say why an original grid has an entry of the required side.
   Repair: add "N > k ≥ 1, so columns 0 and 1 exist".

## Confidence

About 92 percent that the equivalence and the padding step are right as written. For the two bounds the confidence is lower, since they also rest on the assumed bounds for Leftmost Paths.

What would change it: a board on which a fixed reply of the reverse direction is illegal or loses a mark, a family in the forward direction whose only witness for an end is a temporary point (x, B), or a failure of the assumed bounds.

## What the result depends on

- The bounds L_(d+1)^+ ⇒ R(M_d) ⇒ L_d in `results/measurable/grid-and-path-windows/One-board-leftmost-paths.md`: checked by a second reader, under the conditions in `reviews/2026-12-31-claude-lp-measurable-bounds-summary.md`.
- The passages of Maxima.md, Stopping.md and Proofs.md named above: draft in their headers. I checked these passages as parts of this argument.

I changed no proof, no principle page and no status.
