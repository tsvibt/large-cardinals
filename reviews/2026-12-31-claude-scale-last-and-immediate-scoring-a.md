# Report: The pile game with the scale chosen last, and the refuted version that scores at once

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/rw/choose-scale-last/README.md` and `results/program/quantifier-tradeoffs/RW.md` at commit 52d517c586dd. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not named in the sources)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: Over PA, RW is equivalent to the integer game with one computable four-coloring of tuples, and to the pile game on all natural numbers whose scale is named only at the end. If every full tuple that enters the pile is scored at once, the pile statement is false, already in dimension two with two removals.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4. The equivalence rests on earlier reductions in this repository, listed at the end. No status was changed by this report.

## The claim in my own words

**Integer game.** For every $k\ge3$ and every computable four-coloring $c$ of $\mathbb N^k$ there are a precision $n$ and a parity $p$, both fixed before play, with which you win this game. The opponent builds $k$ samples coordinate by coordinate. You offer a largest set of residues modulo $4^n$ whose differences all have 2-adic valuation of parity $p$. The same earlier coordinates always get the same offer. At the end one $t$ with $0<t<2n$ and parity $p$ must give every sample a residue class modulo $2^t$ whose number of colors has parity $p$.

**Pile game.** For every $d\ge1$, every number of turns $r$ and every computable four-coloring of $\mathbb N^d$, you win this game. The opponent removes tuples from a pile. You expand a short tuple by any nonempty finite set $S$. At the end one $t\ge1$ must fit every $S$ you played and every full tuple that was removed. To fit $S$ means: in the tree of low-order digits of $S$, a split at index $i<t$ (counted from zero) happens everywhere if $t-i$ is even and nowhere if $t-i$ is odd. To fit a tuple means: its class modulo $2^t$ has a number of colors with the parity of $t$.

**Claims.** PA proves RW, the integer game and the pile game equivalent. If all full tuples that enter the pile are scored, removed or not, a computable coloring of $\mathbb N^2$ defeats you in two removals.

## What I read

- Both files named above, in full, and the principle page `principles/fp.md`.
- `results/rw/three-questions/MATRIX.md` and `UNIFORM.md`, and sections 1 and 2 of `results/rw/replay-windows/replay-windows-audit.md`. I read these as sources of the steps used here. I did not referee them again line by line.
- `results/rw/finite-pile/README.md` up to "Why the restriction appeared", for comparison only.
- After I had formed my view of every step, I opened the first 40 lines of an earlier report on other equivalent forms of RW, to see the format. Its header lists the pile note among its sources. Nothing below is taken from it.

## Checked

### From the integer game to the pile

1. With $k\ge\max(3,d,r)$, one simulated sample per removal is enough. Every tuple in the pile consists of entries taken from stored offers, so a sample can follow it.
2. The padded coloring has the same palette on every class, and stays computable.
3. An offer of size $2^n$ splits at every occupied class at each of the $n$ indices of parity $p$, and nowhere else. So every winning $t$ of parity $p$ fits every set played.

### From the pile to the integer game

1. The tree of plays is finite. The first set $S$ is the same in all plays, because the only first move is to remove the empty tuple. A scale $t$ that fits it satisfies $2^{\lfloor t/2\rfloor}\le|S|$. This bounds all final scales before $n$ is chosen.
2. Index 0 is tested for every $t\ge1$, so the number of classes of $S$ modulo 2 fixes the parity of all scales that fit $S$. Each reached set shares a final scale with the first set, so the parity $p$ is common.
3. For the largest fitting length $j<2n$, the projection modulo $2^j$ splits exactly at the indices of parity $p$. Its extension splits at all $n$ such indices below $2n$. So it is a legal offer.
4. Every final scale is below $2n$ and fits every set reached on that play. So it is at most $j$ for each of them, and sample and representative agree modulo $2^t$ in each coordinate. This is the step that avoids guessing the scale, and it is sound.
5. Storing offers by the pile prefix is consistent when different real prefixes have the same representative. The $k$ samples have $k+1$ prefixes each, so $k(k+1)$ removals are enough.

### From RW to the integer game

The finite game $V_4$ gives $n$ from $k$ alone, before the coloring. The true palette sizes at depths below $2n$, with size 1 at depth $2n$, form a legal prescription. The last column has an even number and an odd count, so it can never win. This gives $t<2n$. The finite table of palettes exists in PA by induction for $\Sigma_1$ formulas.

### From the integer game to RW

1. The audit's board is defined bit by bit with no reference to the word length. So one coloring for each $r$ serves all $n$.
2. All prescribed counts are known at the depth where they are used, and they never increase. In the ordinary branch at depths $2j$ and $2j+1$ only board bits up to $j-1$ enter, and every input bit they need lies at position at most $2j$.
3. The coloring of tuples of integers realizes the infinite tree exactly. Child 0 keeps the first color. Each color at a node comes first at some child, since there are at least four children.
4. Even fails. In the auxiliary branch all even columns from 2 on have count 3 or 1. In the ordinary branch the two opposite claims can be given the same decoded data, by copying from the track fixed on one path to the free track on the other. Their counts then have opposite parity at each even column below $2n$.
5. Odd simulates Keeper. I checked the invariant $p+1\le j$ on the surviving scales through all three steps: new starts, new results with both tests for side B, and the advance of the cut. The surviving set is never empty, since every play extends to a win. The new cut is above the old one and at most $m=n-2$. Live rows are hit, quiet rows are not, and a newborn row skips exactly one inspection.
6. The budget $2(r+1)+3r+\binom r2$ counts every sample used and is below $k=10(r+1)^2$. The dimension needed is $r+5$, also below $k$.

### The refuted version

At $t=1$ every count is 4. At even $t$ every count is 3 or 1. At $t=2j+1\ge3$ a set that fits $t$ has both choices at digit positions $2,4,\ldots,2j$ along every branch. So it contains a number whose first 1 among the even positions is at $2j$, and its class has exactly two colors. Two removals put this number into the pile as a second coordinate. No scale is left. The refutation is correct.

### The side remarks

- The tiling form of the first condition holds in both directions. The polynomial argument is right: the factor for $D_t$ does not vanish at a primitive $2^{i+1}$-th root of unity when $i$ has the parity of $t$, and the size of $S$ modulo $2^t$ leaves no room for other splits.
- With required splits dropped, constant singleton play wins. With three colors, $t\le3$ is enough. Both arguments are complete.
- The quantifier counts ($\Pi^0_3$) are right.
- The counterexample to offers fixed in advance, at the end of `RW.md`, holds by hand for Even and for Odd, in the finite and in the infinite form.

### Checked by my own script

The script is not one from the repository. It ran for six seconds.

- For all 65,535 nonempty subsets of $[0,16)$ and $t\le4$, the valuation form and the splitting form agree. The tiling form agrees wherever I tested it (one set in seven, and all sets that fit). 1,410 sets fit some scale, and the extensions to six bits are legal. Both this number and the number 11,280 in the note are confirmed.
- The tiling form also agrees on 3,000 random sets at $t=5,6$.
- The coloring of $\mathbb N^2$ in the refutation has exactly the prescribed palette sizes through depth 5. Every set of residues that fits some $t\le6$ contains a failing child.
- On 20,000 random boards and plays the counts of the ordinary branch never increase. On 20,000 random pairs with the same decoded data and opposite claims, the counts have opposite parity at every even column from 2 to 12.

## Not checked

- RW to $V_4$, and the board of the audit to RW, beyond reading them. They are taken from the files named above, whose headers report a second reading.
- The strength of RW, and any bound that comes from large cardinals.
- The imported scripts. I did not run them.
- No published theorem is used in these arguments, so I looked none up.

## Findings

None of these affects the verdict.

1. Place: `choose-scale-last/README.md`, "Question", and the same point in "Back to the previous game".
   Problem: minor. The player has infinitely many possible offers, and inside PA the number of turns may be nonstandard. So "can you win" has no direct meaning as a formula with alternating quantifiers. The meaning intended is that a finite strategy tree exists. The text says this only later, under "Quantifiers".
   Repair: define winning as the existence of such a finite tree when the game is introduced.
2. Place: `choose-scale-last/README.md`, "Where simplification stops", third item.
   Problem: minor, the result can be sharpened. Dimension two is not needed. Dimension one with one removal already refutes the version that scores at once. Use the same sizes, now read from the single number. In the binary tree the sizes along any branch are 4, 4, then 3 repeated, then 2, then 1 (or 3 forever). A node with $s$ colors gives its child 0 the first colors of its list and its child 1 the last ones. Two children always cover the parent, since no size drops by more than one. Each color at a node is attained, because below every node that still has more than one color one can choose a 1 at an even position and reach size 1. My script confirmed the sizes through depth 9.
   Repair: optional. The stated claim is true as it stands.
3. Place: `quantifier-tradeoffs/RW.md`, "Why the reverse needs a construction", second paragraph.
   Problem: minor. "This specific board at every $r$ suffices" needs the uniform case of the audit, where the board for $r$ rounds also has $r$ whole-word moves, and where the audit takes $r=12k$ for the target $k$. The sentence does not say which case is meant.
   Repair: add "with $D=K=r$, the uniform case of section 2.4".
4. Place: `choose-scale-last/README.md`, last sentences of "Back to the previous game".
   Problem: minor. The note says it does not reverify the older reductions, but does not name them. A reader has to follow three files to find what the phrase "equivalent to RW over PA" rests on.
   Repair: list them in a line `Depends on:`, as below.

## Confidence and what would change it

About 97% that the two changes of game and the refutation are correct as written. About 94% for the full equivalence with RW over PA, because it includes steps I read but did not referee. An error in the reduction from RW to $V_4$, or in the reduction of RW to the audit's board, would break one direction of the equivalence. It would not touch the equivalence of the two infinite games with each other, or the refutation.

## What the result depends on

- `results/rw/three-questions/MATRIX.md`, sections 1 and 2, and `UNIFORM.md`, "From registration to uniform offers": RW gives $V_4$. Their headers say: checked by a second reader, for that use.
- `results/rw/replay-windows/replay-windows-audit.md`, section 2: RW follows from its restriction to one explicit board. Its header says that the equivalence of RW and the registration form is checked by a second reader. The proof there goes through this board.
- `results/program/quantifier-tradeoffs/RW.md`: a draft. The reductions between RW and the integer game were read here in full.
- The refutation depends on nothing else.
