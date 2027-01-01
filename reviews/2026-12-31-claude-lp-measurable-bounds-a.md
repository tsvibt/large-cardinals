# Report: Leftmost Paths and measurable cardinals, lower and upper bounds

Written by Claude (claude-opus-5-6) on 2026-12-31 from [One-board-leftmost-paths.md](../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md) and [Grid-measurable-reflection.md](../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md) at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers; I did not see the other report
other vendor: yes
claim: For each fixed d, PA proves that L_{d+1}^+ implies R(T_d) (d at least 0), and that R(T_d) implies L_d (d at least 1). ZFC with d measurable cardinals and a Ramsey cardinal above them proves L_d^+ (d at least 1).
verdict: holds as written

I found no error and no gap. There are six minor points. The verdict takes two determinacy theorems of Martin on trust. I compared their statements with the use made of them, but did not check their proofs.

Below, "LP file" is `One-board-leftmost-paths.md` and "grid file" is `Grid-measurable-reflection.md`.

## The claim in my words

A board is a finite ordered list of entries. Each belongs to side A or side B. On each bit play an entry offers a tree of increasing lists of positions. Keeper commits once to a side and to one bit strategy for it. Challenger then submits plays. For each play Keeper names a path of his own side. Challenger may attack a named path with any path that comes earlier in the order. A named path must have more than p marks up to the new cut q, where p is the old cut. An attacking path must have no mark in any later window. L_d says: for every number k of rounds there is a horizon N at which Keeper wins on every board with d grids. L_d^+ allows one more A entry after the grids.

T_d is ZFC with at least d measurable cardinals. R(T_d) says: if T_d proves that a given computation halts, then it halts. Each implication is proved for one fixed standard d at a time. The two bounds do not meet: d+1 grids with the extra entry give d measurables, and d measurables give d grids without it. The source says so.

The lower proof has four parts.

1. In a countable nonstandard model with a failure of R(T_d), play standardly many rounds on one fixed board. The cuts define an initial segment I, closed under exponentiation. The restrictions to I of the internal sets satisfy Pi-1-1 comprehension, and Keeper's strategy wins one infinite game H there.
2. In H two players produce d+1 blocks of countable ordinals. Player I names a block and bets on the first comparison of a "bad map" for it.
3. Player I has no winning strategy. A winning strategy for II gives sequences with no bad map in any block.
4. Such sequences give a coded model of T_d that satisfies each coded axiom. So R(T_d) holds on I, which contradicts the chosen failure.

## Read

- LP file: sections 1 to 6 line by line. In section 7, the proof that L_d(2k,N) implies S_d(k,N). The control experiment in section 2 was read but is not part of the claim.
- Grid file: sections 3 to 7 and 9 line by line. Section 2 for the method of the cut; its two-sided game rules are not used by the claim.
- The principle page [lp-plus.md](../principles/lp-plus.md). Its statement of the game and its table of bounds agree with the LP file.
- [numerical-finitization.md](../results/rw/replay-windows/numerical-finitization.md), sections 3 and 4, for the earlier form of the jump and of the fair history.
- Martin, *Determinacy of Infinitely Long Games*, online draft: the definition of the difference hierarchy, Theorems 5.2.30 to 5.2.32 and 5.3.12 with their proofs in outline, and Exercises 5.3.4 to 5.3.6 with hints.

## Checked

**Upper bound, the finite step (LP 2).** I redid the limit argument.

- After passing to subsequences the boards, the plays and the strategies converge at each fixed coordinate. A limit play follows the limit strategy. So its first successful entry belongs to the chosen side.
- An attack has either a fixed entry or indices that grow without bound. In the second case the delay rule empties the limit.
- A fixed entry with infinitely many limit marks contradicts either "first successful entry" or "leftmost branch". For the second I used that the first difference lies below the fixed cut p, so it survives in the limit. This is where the restriction on comparisons is needed.
- A late fixed cut then meets both requirements of every older record.

**Upper bound, determinacy (LP 2, grid 9).** Martin's Theorem 5.2.32 needs the payoff and its complement both in the class of length (omega squared times d) plus 1. His convention is that the first failure must be odd, limits are even, and no failure counts as the length.

- For L_d both representations have that length.
- For L_d^+ the B representation has it. The A representation is two places longer. So 5.2.32 with d measurables does not cover L_d^+, and the source does not say that it does. It uses 5.3.12, or d+1 measurables with padding. Both are correct uses.
- Theorem 5.3.12 asks, for each real a, for a proper class model with d measurables above omega and a proper class of indiscernibles for the model and a. I followed the construction from a Ramsey cardinal in grid 9: simultaneous homogeneity, well-foundedness, and the argument that each element has only a set of predecessors. It gives this.

**R(T_d) implies L_d.** L_d has the form "for all k there is N" with a decidable test. T_d proves it, so PA proves that T_d proves each instance. Reflection gives the instance.

**The fixed board (LP 3).**

- A commitment to the wrong side loses. For the clock, the two plays with opposite answer bits give paths that together contain every position from 3 on. Two attacks then leave no quiet window.
- The live requirement gives a mark above p, since more than p marks lie in [1,q]. So two disjoint windows would each contain i-1, which is impossible. All clock answers are therefore 1, and the largest input forces the jump.
- The codes in the tree test increase along branches and with the child number. All genuine paths precede the fallback, and the fallback precedes the default.

**The cut (LP 4).**

- An attacker coded on I has an internal representative. Its first illegal prefix, if any, ends above I, so it can be truncated without changing its part on I. Once recorded it is quiet in all later windows, so it is bounded in I. Hence the named path is the leftmost one that is unbounded in I.
- A named path has total enumeration on I. The internal list serves as a table, so decoding needs no extra comprehension.
- Jump step: the least branch claims exactly the true memberships. The competing branch is a finite prefix with a default tail, so it is coded. This gives arithmetic comprehension.
- Tree step: changing the choice at s from 1 to 0 changes nothing earlier in the order. So the zero choices are exactly the ill-founded trees. This gives Pi-1-1 comprehension.

**The boundedness lemma (grid 3, LP 5).**

- All strategy outputs in the family are well-orders, by the order of the tests. The family is analytic in the bound and the strategy.
- The Kleene-Brouwer order of the combined tree bounds each output. I redid the induction.
- The fixed point theta has theta many good points below it and is good itself.
- The recursive sum needs arithmetic induction along a well-order for totality, and Pi-1-1 induction for well-foundedness. Both are available.
- The block index only adds earlier coordinates with a common bound below the current point.

**The two cases of H (LP 5).**

- Changing finitely many terms of one block keeps all the limits, all the predicates U_i, the model M and the truth of all auxiliary formulas. So the selected map stays the same. This is needed in every step and holds.
- I's bet 0 fails at an adjacent increase. I's bet 1 makes the map strictly increasing and regressive on a set of type theta+1 that ends in theta. That is impossible.
- Against a strategy for II, one choice of sequences serves all d+1 types at once, because the bounds cover all opening bits of I.
- The condition that II wins at the extra entry is analytic once all orders are good: every object in the certificate is unique.

**The model (LP 6, grid 5 to 7).** I checked the eventual elementarity of the levels, Separation, Replacement, Power Set, Choice, completeness of each measure, and that the d cardinals are distinct uncountable cardinals in M. In the Power Set step the D-limit b_* need not belong to M, and the argument does not use that it does. The soundness step is one induction over proof codes in I with a coded satisfaction relation.

**A test against known results.** By Martin's Exercise 5.3.6, full determinacy of length (omega squared times d) plus 1 gives d measurables with indiscernibles. The claimed lower bound for one fixed game is weaker than that. So the claim does not conflict with the published equivalences.

**Small script of my own (under a second).** It checked these points:

- the clock union for m up to 5 and horizon 80;
- the window argument for cuts 32 to 59, with up to about 300 inputs each;
- the inequality for the jump for cuts from 32 up to 19,999;
- that the first path is the least branch on 3,000 random finite trees of depth 5;
- the parity of all four representations for d = 1 and 2 with short rows.

All passed.

## Not checked

- The proofs of Martin's Theorems 5.2.32 and 5.3.12. They are taken on trust.
- The equivalence of the leftmost path principle with Pi-1-1 comprehension in Towsner's slides. The LP file proves what it needs directly, so nothing rests on it.
- Grid file, section 8 (a stronger lower bound), and the bounds for G and G^+ themselves.
- LP section 7, the part on packing many boards into one, and section 8.
- I did not write out the certificates of LP 5 as an explicit formula. I checked that each clause is arithmetic in the listed data.

## Findings

No errors. No gaps. Six minor points, none of which affects the argument.

1. Place: LP 2, representation of A for L_d^+.
   Problem (minor): the text shifts "each row and the extra test" but does not say that the limit position before the extra test holds a dummy that never succeeds. Without it the extra test would sit at an even place.
   Repair: say it, as grid 9 does.
2. Place: LP 2, "Both lengths are below omega squared times (d+1)".
   Problem (minor): a reader can think that Theorem 5.2.32 with d measurables already covers L_d^+. It does not, because the A representation is too long.
   Repair: one sentence saying which of the two representations exceeds the length.
3. Place: LP 4, second paragraph.
   Problem (minor): the base theory on I is not named. Bounded comprehension, induction for coded sets and exponentiation are shown. The bounding principle used later ("the preceding enumeration bound") holds because I is a proper initial segment of a model of PA, but this is not said.
   Repair: name the base theory and add that line.
4. Place: LP 4, the restriction to competing branches whose initial segments have codes in I.
   Problem (minor): by the same bounding principle every coded total branch has this property. The proviso is harmless but not needed.
   Repair: optional; drop it or say that it always holds.
5. Place: LP 5, "the remaining II-win condition is analytic".
   Problem (minor): the formula is not displayed, and the source itself lists this as a main item to check. The reduction to "each local check is arithmetic and each object is unique" is sound but very compressed.
   Repair: list the components of the certificate and the check for each.
6. Place: LP 6, item 1, "Fix the tag, including tuple length, then the coordinates by arithmetic induction".
   Problem (minor): the tag is a natural number, and normality applies to it only because every term of t is above omega. This comes from a requirement in section 5 and is not recalled. It matters most for d = 0.
   Repair: recall it.

## What the result depends on

- Martin's two theorems, published online and cited above. Only the upper bounds use them.
- Grid file, sections 3 to 6 for the lower bound and section 9 for the Ramsey cardinal. That file is a draft. I read these sections for this report and found that they hold as used here.

## Confidence

About 88 percent that the three statements are true as claimed and that the argument proves them. About 93 percent for the upper bounds alone.

What would change it: a clause of the certificate at the extra entry that is not arithmetic in the listed data; a place where the selected map depends on the first terms of a sequence or on how an order is presented; or a failure of the uniform bound when its construction is iterated along a coded well-order.
