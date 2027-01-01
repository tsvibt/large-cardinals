# Report: Three Questions, Extremal Trees and Finite Pile are each equivalent to RW over PA

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/rw/three-questions/UNIFORM.md`, `MATRIX.md` and `QUESTIONS.md` in the same folder, `results/rw/conflicting-trees/README.md`, `results/rw/finite-pile/README.md` and `results/rw/choose-scale-last/README.md`, at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not named in the sources)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA proves that RW is equivalent to each of three statements: Three Questions (3Q), the theorem on largest families of conflicting trees (ET), and the finite pile game (FP). So the bounds known for RW hold for all three.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 5. The verdict covers the equivalences only. It says nothing new about the strength of RW. No status was changed by this report.

## The claim in my own words

RW says: for every $k$ there is a word length $N>k$ such that Keeper wins the $k$-round inspection game, with $k$ whole-word moves per play, on every public causal board.

The three other statements have the same form, "for all parameters there is a finite size, such that for all finite data a finite object exists".

- **3Q.** For every $k$ there is $n$ such that, for any three yes-or-no questions on binary $k\times 2n$ matrices, you can choose a side, announce a strategy for each next row when its preceding rows first appear, and end with one column of your parity at which the number of settled questions has your parity in all $k$ plays.
- **ET.** For all $d,k$ there is $n$ such that, for every four-coloring of $A^d$ with $|A|=4^n$, every largest family of pairwise conflicting $2^n$-branching trees with $k$ internal vertices has a member with one scale $t<2n$ that fits all its sibling differences and all its color counts at depth $d$.
- **FP.** For all $d,k$ there is $N$ such that, for every four-coloring of $A^d$ with $|A|=2^N$, Builder can answer $k$ removals with nonempty sets so that one scale $t<N$, chosen at the end, fits all the sets and all the recorded tuples.

The chain I checked, where an arrow means "implies, over PA, with the sizes adjusted", is

RW → registration game Q → $U_a^+$ (many consecutive common levels) → $V_4$ (one column, full offers) → 3Q, ET, FP,

and back

3Q → $V_4$; ET → one-level ET → pile game $B_4$ → $V_4$; FP → $V_4$; and $V_4$ → $U_3$ (three levels) → RW.

## Checked

Every step of the chain was gone through by hand. The main points, and why they hold:

1. **RW and Q** (`replay-windows-audit.md`, section 2).
   - From Q to RW: Keeper can compute the next registration before the cut is announced, because no opposing move lies in between.
   - From RW to Q: seed plays are forced to side A. They can issue any start with ones at the even places. The five-round jump works, including the bound $p\le T+2$. Two jumps pass every slot of length at most $T$ once $T\ge8$ and $D\le T$. Hits and misses transfer between slots and target times.
2. **Q to $U_a^+$** (UNIFORM, "From registration to uniform offers").
   - The registered table is causal: bit $h$ uses code addresses at most $2^h-1\le j$ when $h\le\lambda(j)$.
   - In the argument that the side cannot change, I followed both cases (parent A with child B, and the reverse). After the first pair of tail moves the turn orders agree. At each mismatch exactly one of the two plays has Keeper to move, so the other can be resumed. The process ends with two equal rows of opposite type, which one inspection refutes.
   - The four-round jump, the count of blocks, the $b$ distinct levels per block and the budget $K$ are right. A block without change gives the chosen parity at every level in it, since live rows must hit and quiet rows must miss.
3. **$U_3$ to RW** (UNIFORM, "From one coloring back to feedback").
   - Any nonincreasing prescription of sizes that ends at 1 is realized. The prescribed sizes are determined by the columns read so far. They are odd exactly when the selected test agrees with the claim.
   - Even is refuted: on the two paths with opposite claims the free and the forced bits are exchanged, so the decoded data can be made equal.
   - Under Odd, the marker under claim B is forced by the offer, and under claim A it is free, as the argument needs. I checked the one-step offset in claim B, the invariant $p+1\le j$, the exception for newborn rows, strict increase, $p'\le m$, and the case of too few scales.
4. **$V$ and the pile game** (MATRIX, section 1). Two sibling pairs of different parity can be exposed within $4K$ turns. Offers made with at least $4K$ turns left are therefore homogeneous, and of maximal size. The budget $K-d+r(d+1)\le K^2-4K$ holds for $K=d+r+8$.
5. **$U_a^+$ to $V_a$** (MATRIX, section 2). Dropping the last bit when the width is odd loses at most one of three levels. One of two consecutive columns has the right parity.
6. **$V_4$ to $U_3$** (MATRIX, section 3). The staggered indices never decrease and are visible in time. Even is refuted by the shifted copy, including at the last column. Under Odd, columns 1 and 3 are excluded. At an odd column $t\ge5$ the three delays give levels $t-1,t-2,t-3$. The first-row bit $e$ turns an Odd-offer into an Even-offer of length $2n-1$, in step with the added 1 in the counts.
7. **3Q and $V_4$** (QUESTIONS). The binary labels give exactly the prescribed number of settled answers, already with two children per node. In the other direction four children are needed, hence $k\ge2$ or one ignored row. An announced row strategy for a side is the same thing as an offer of that parity.
8. **ET** (sections 1 to 4).
   - The count $\binom{m^2}{m}^k$ is right, and largest families are exactly the exact covers.
   - In the search lemma, every surviving pattern gains an expanded vertex in each failed pass, because the prefixes of the disputed vertex were present. So $k^2$ expansions suffice.
   - In the reverse direction a counterstrategy in the pile game gives $\binom{m^2}{m}^k$ pairwise conflicting trees. Dummy child sets cause no trouble. The strict bound $t<2n$ agrees with the pile game, since the last column always fails when something was recorded. If nothing was recorded, $t=1$ is allowed in both.
9. **FP** (both directions).
   - Forward: full offers split exactly as demanded, and $t<N$ since $N$ is even.
   - Reverse: each color count of the larger board below level $N$ is realized on the smaller board. The root set fixes the parity of every possible final scale. Every possible final scale for a set is at most the projection length used for that set. So the representative agrees with the selected number at the final scale. Merged prefixes still receive equal offers.
10. **Quantifiers and PA.** In every arrow the new size is taken from the given size before the coloring, the questions or the board is seen. The parameters grow by explicit polynomials. Strategies, histories and families are finite objects, and the inductions have arithmetic statements. Nonstandard parameters cause no problem. No determinacy, compactness or choice is used in any arrow.

I also wrote a small script of my own, and it found no violation. It checked:

- random palettes and question labels on small trees;
- the staggered prescription for even widths up to 38;
- the size table and the inferences for live and quiet rows, for all rows and markers with $n\le7$;
- 600 random parent and child clashes, all repaired within the stated budget;
- all nonempty subsets of $[0,8)$ and $[0,16)$ for the lift in FP;
- the cover search for $m=2$, $k\le4$, on families made by random adaptive expansion, which are not all largest families;
- the budget inequalities on ranges of small parameters.

These are local tests. They are not a test of the quantified statements.

## Not checked

- Read but not part of the claim, and not verified: in UNIFORM the "version without players"; in MATRIX the results on weaker rules and the version with unrestricted offers and no pile; in QUESTIONS the Boolean function, checkerboard and linear algebra forms; in the ET note the scaffold example, the near-quadratic lower bound (Kothari's theorem was not looked up) and the cover theorem with overlaps; in the FP note the remarks on infinite boards.
- `choose-scale-last/README.md` was read in full. Its change of games is the model for the FP proof, and I found no fault in it. Its own equivalence with RW rests on `results/program/quantifier-tradeoffs/RW.md`, which I did not read. **The FP proof does not need that file.**
- The Lean file `Simulation.lean` was read, and part of `Game.lean`. No Lean build was run, and nothing above rests on Lean.
- The bounds of RW itself. The upper bound from infinitely many Woodin cardinals and the lower bound from one Woodin cardinal have their own reports.
- No published theorem is used in the equivalences. The literature cited for background and priority was not looked up.
- The scripts that come with the sources were not run.
- No earlier or parallel report on this claim was read.

## Findings

1. Place: UNIFORM, "Proof outline and quantitative statement", the sentence that the sentences for registration and feedback are equivalent by the "existing finite simulations" (link `[sim]`).
   Grade: minor.
   Problem: the link goes to the Lean theorem `Replay.replay_equiv`. That is a theorem about the ordinary natural numbers in Lean's own logic. `lean/README.md` says that the equivalence inside PA is not derived there. The claim here is over PA, and it needs RW → Q, so this source alone does not support it.
   Repair: cite section 2 of `replay-windows-audit.md`, which argues the equivalence over PA on paper. UNIFORM already links that file for other purposes. I checked that section, so the chain is complete.
2. Place: UNIFORM, "Why the side cannot change".
   Grade: minor.
   Problem: the table has $K$ whole-word moves, but only the first $2(d-i-1)$ matter, and the parent has one more pair than the child. The text says that the "meaningful" moves are aligned. It does not say that the later moves are filled arbitrarily and may differ.
   Repair: add one sentence. The output rows do not read these moves.
3. Place: FP note, "Reverse", the phrase "largest admissible length below $N$ for that set".
   Grade: minor.
   Problem: the note does not say why an admissible length exists for each set, or why all of them have the root parity.
   Repair: say that any finished continuation gives a winning scale for both the root set and the new set, and that whether a set has one or two classes modulo 2 fixes the parity of its admissible lengths. The scale-last note says this.
4. Place: ET note, section 4, the last step.
   Grade: minor.
   Problem: the comparison of "$1\le t<2n$" with the pile rule, which allows $t=2n$, is left out. So is the case in which no word was recorded.
   Repair: only one direction is needed. A good tree at some $t<2n$ gives a win in the pile game at that same $t$. This is immediate, also when nothing was recorded.
5. Place: the bounds tables in `principles/3q.md`, `principles/et.md` and `principles/fp.md`.
   Grade: minor.
   Problem: the lower bound carried over is only as good as the one for RW. That one stays a draft, with a gap named on the page for RW: the published theorem is needed in a coded form that is not written down. The three pages do not name this gap.
   Repair: add half a sentence, or a link to the review notes on the page for RW. The transfer itself is fine.

## What the result depends on

- `results/rw/replay-windows/replay-windows-audit.md`, section 2 (RW and Q equivalent over PA): draft. I read and checked this section for the present claim.
- `results/rw/replay-windows/numerical-finitization.md`, section 3 (the four-round jump): draft. The needed lemma is proved again in UNIFORM and was checked there.
- The ET and FP notes depend on MATRIX, sections 1 to 3, and through it on UNIFORM: drafts, checked here.
- For the bounds only: the upper and lower bounds of RW, with the statuses given in `principles/rw.md`.

## Confidence

About 95 percent that each of the three equivalences is provable in PA by these arguments. About 90 percent that no step needs more than the small additions named above.

What would change my mind: a position in the $U_3$ → RW simulation where the offer forces a bit that the simulation treats as free, or the reverse; a final scale in the FP lift that exceeds the projection length of some set; or a flaw in the RW → Q simulation, on which every upper direction rests. A formal check of the arrow from $U_3$ to RW would add the most.
