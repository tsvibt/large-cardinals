# Report: Three Questions, Extremal Trees and Finite Pile are each equivalent to RW over PA (reader b)

Written by Claude (claude-opus-5-6) on 2026-12-31 from the files listed under "Read", at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), in a job that took no part in the work and did not see the other reader's report
other vendor: yes
claim: PA proves that RW is equivalent to each of 3Q, ET and FP, so the bounds for RW carry over to all three
verdict: holds as written

Count of findings: 0 errors, 0 gaps, 6 minor points. None of the minor points affects the truth of a step.

## The claim as I understood it

RW says: for every k there is N > k such that Keeper wins the k-round replay contest on every causal board with N-bit words and k whole-word moves. The three other statements are also of the form "for all parameters there is a finite size such that every finite colouring (or triple of questions) is won".

- **3Q.** For every k there is n such that, for any three Boolean functions of binary k by 2n matrices, one can choose a parity and publish row strategies, over k plays, so that one common column of that parity has a settled count of that parity in every play.
- **ET.** For all d, k there is n such that, for every four-colouring of d-tuples of 2n-bit numbers, every maximum family of pairwise conflicting trees (k internal vertices, 2^n children at each) contains a tree with a good scale t < 2n.
- **FP.** For all d, k there is N such that, for every four-colouring of d-tuples of N-bit numbers, Builder wins the k-turn pile game with a scale t < N named after play.

The equivalences compare whole sentences. They are not claimed at equal sizes. The route is

    RW -> Q -> U+ (uniform offers) -> V4(d,r,n) for all d,r
    V4 -> U3 (three colours, three levels) -> RW
    V4 <-> 3Q,   V4 -> ET -> B4 (pile of matrices) -> V4,   V4 <-> FP

where Q is the registration form of RW.

## Read

- In full: `results/rw/three-questions/UNIFORM.md`, `MATRIX.md`, `QUESTIONS.md` and `STATEMENTS.md`; `results/rw/conflicting-trees/README.md`; `results/rw/finite-pile/README.md`; `results/rw/choose-scale-last/README.md`; `principles/3q.md`.
- For the link between RW and Q: `results/rw/replay-windows/README.md`, `numerical-finitization.md` (sections 1 and 3 checked, the rest only read), `replay-windows-audit.md` (section 2 only), and the Lean files `Game.lean`, `Board.lean`, `Clock.lean`, `Burst.lean` and `Simulation.lean` in `lean/replay-windows/Replay/`.
- The first part (statement, status and bounds) of `principles/rw.md`, `et.md` and `fp.md`.

## Checked

Every step below was followed by hand. Where a budget is stated, I recounted it.

**RW gives Q** (audit, sections 2.2 to 2.4). The seed must be declared A. The five-round jump works. Two jumps cover all slots of length at most T. With twelve physical rounds per target round, live and quiet rows give the right target inspections. This is a bounded simulation, uniform in k and d, and uses only finite induction. The converse, Q gives RW at the same size, is immediate.

**Q gives uniform offers** (UNIFORM, "From registration to uniform offers").
- The table is causal: at time j the strategy codes needed have addresses at most 2^h - 1, where h is the logical level at j.
- A parent and a child of opposite sides can be given the same word at the first new coordinate, in both cases. Each repair then lengthens the common part. Two equal rows with opposite marks cannot both pass an inspection. So all offers have the parity of the root.
- The four-round jump is right for both declared sides. A change of colour set falls inside at most one block, so r(a-1)+1 blocks suffice. The stated K covers rd + r regular rounds, the blocks, two spare rounds and the hypothetical disagreement.

**Three levels give RW** (UNIFORM, "From one coloring back to feedback").
- The prescribed sizes are nonincreasing, lie in {1,2,3}, and at level t depend only on the first t bits. The size is odd exactly when the selected test agrees with the claim.
- Even is refuted: both end levels have odd size, and the two paths with opposite claims have opposite parities at every interior level. The auxiliary case leaves Even at most two levels.
- Under Odd, the set S of surviving scales is never empty, since three levels are needed and only two are end levels. The invariant p + 1 <= j on S is kept. Older live rows hit, older quiet rows miss, newborn rows are exempt, and designations are known before the cut. The width m = n - 1 exceeds k. The play count is below 10(k+1)^2.

**One column** (MATRIX, sections 1 to 3).
- Offers of size 2^n with one prefix parity are exactly the published strategies. Opposite offers meet in one row.
- V gives the pile game with one path per removal. Conversely, two sibling pairs of opposite parity can be exposed in at most 4K turns, and K - d + r(d+1) <= K^2 - 4K holds for K = d + r + 8.
- Dropping the last bit when the width is odd keeps offers maximal and loses at most one of three levels.
- In the one-column reduction all controls are visible by column 2 and the index plus shift never exceeds t. The three delays agree at even columns and give t-1, t-2, t-3 at odd t >= 5. Even is refuted by the two shifts. The auxiliary play removes columns 1 and 3. At most 3k + 1 paths are used under Odd, and 2k + 2 in the refutation of Even.

**3Q** (QUESTIONS, "Why the reformulation is exact"). Any nondecreasing prefix-determined count that ends at 3 is realized by three Boolean functions, by the labelling given. Any nonincreasing size in {1,...,4} that ends at 1 is realized by a colouring when there are at least four children. Hence q = 4 - h works both ways for k >= 2, and ignoring trailing rows gives V4 for all d and r. The case k = 1 is needed only from V4 to 3Q, where the ignored second row works. I also checked the formula for the one-function version.

**ET** (sections 1 to 4). The bound Q^k comes from disjoint events of equal probability, and maximum families are exact covers. In the search, each failed pass fixes a new internal vertex of every surviving pattern, so k^2 expansions suffice. This matches the k^2 paths taken from V4. Column 2n cannot win. For the reverse direction, branching over all replies, dummies included, gives exactly Q^k pairwise conflicting trees, and a good tree is a won play of the pile game.

**FP.** Forward: one path per removal, and t = N cannot win because N is even. Reverse: the counts below N carry over to the shorter board. All admissible lengths of a reached set have the parity of the root. Projecting at the largest admissible length below N and extending by alternating splits gives a legal offer. A representative agrees with the selected integer modulo 2^t for the final t, so the colour counts agree. Cached prefixes may merge without harm, and r(d+1) removals suffice.

**Base theory.** Every object has a code bounded by an elementary function of the parameters. Determinacy is used only for finite games of bounded length, where it is backward induction. No compactness, infinite determinacy or nonstandard model enters these equivalences.

## Verified independently with a script of my own

Small random or exhaustive tests, a few seconds in all. None failed. They test the constructions and not the quantified statements.

- 400 random trees for the palette construction and 400 for the labelling by three questions.
- 30,240 one-column profiles with k = 1 and width 4, 6, 8: range, monotonicity, visibility, and the three delays.
- 450 random offers of each parity at widths 4, 6, 8: projections after dropping the first or last bit, and the single common row.
- 32,400 random inputs of the feedback colouring with k = 1, 2, 3 and N = 6 to 11: monotone sizes, dependence on the first t bits only, and parity against the test and the claim.
- All 65,535 nonempty sets of 4-bit numbers: for the 1,410 with an admissible length among 1, 2, 3, the extension to 6 bits is a legal offer.
- The five-pattern example in the ET note: it is an exact cover on all 1,296 assignments, and the search found a member within 4 queries each time.

## Findings

1. Place: UNIFORM, "Proof outline and quantitative statement", the sentence on existing finite simulations.
   Problem: minor. It links a Lean file. That file proves RW <-> Q for the ordinary natural numbers, which is not by itself a PA derivation. The claim needs PA.
   Repair: also cite section 2 of `replay-windows-audit.md`, which gives the PA argument. I read that section and found it correct.
2. Place: UNIFORM, "Producing the registrations".
   Problem: minor. The text leaves unsaid that each first visit to a prefix costs a round with a filler play, and that designation comes at the start of the round. The budget has room for this.
   Repair: one sentence.
3. Place: QUESTIONS, "Why the reformulation is exact", the remark on k = 1.
   Problem: minor. Padding at k = 1 shows only that V4 gives 3Q there. The text does not say that the other direction is not needed at k = 1.
   Repair: say so.
4. Place: finite-pile README, "Reverse".
   Problem: minor. The projection needs every reached set to have an admissible length below N, and all of these to share the parity of the root. This is true because the strategy wins from every reached position, but the reason appears only in the scale-last note.
   Repair: state it, or cite "Back to the previous game" there.
5. Place: finite-pile README, "Reverse", case d = 1.
   Problem: minor. The budget is not written out. It is 3r removals for r paths, from r(d+1) with dimension two.
   Repair: write it.
6. Place: conflicting-trees README, section 4.
   Problem: minor. "The existing reduction gives RW" needs the pile assertion for all d, then V4 for all d and r, then three levels. Only the first of these is named.
   Repair: cite MATRIX sections 1 and 3 and the second arrow of UNIFORM.

## Not checked

- The bounds on RW themselves. That they transfer follows from the equivalences. Whether they hold is the subject of other reports.
- The separate compactness argument from projective determinacy for 3Q in `WOODINS.md`, and the files `SYMMETRY.md`, `PRECISION.md`, `Alternatives.md` and `results/program/quantifier-tradeoffs/RW.md`. The three equivalences do not depend on them. The scale-last note does use the last one for its own infinite version, which is not part of this claim.
- The strength remarks on other variants: the version without players, linear algebra, checkerboards, involutions, covers with overlaps, the near-quadratic search bound. I read them but give no verdict.
- The Lean builds, and the check scripts that come with the write-ups. I did not run them.
- Priority and the cited literature. No published theorem is used inside the equivalences, so I looked none up.

## What the result depends on

- RW <-> Q over PA: `results/rw/replay-windows/replay-windows-audit.md`, section 2, draft. Read here for this purpose.
- RW <-> Q over the ordinary natural numbers: `Replay.replay_equiv`, Lean-checked as reported by the source.

## Confidence

About 95 percent that the three equivalences are provable in PA by this route, and about 90 percent that no step needs more than the small additions named above. The places with the most moving parts are the simulation of feedback under Odd in UNIFORM and the twelve-round simulation in the audit. A concrete history in which one of these two breaks an inspection would change the verdict. So would a colouring where the staggered counts of MATRIX section 3 depend on a column not yet visible. A formal proof of the chain V4 -> three levels -> RW would raise my confidence most.

No status was changed in this job.
