> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/MATRIX.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The reductions in sections 1 to 3, as steps in the proof that Three Questions, Extremal Trees and Finite Pile are each equivalent to RW over PA, are checked by a second reader (Claude, claude-opus-5-6). Changes at import: 3 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-rw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md), for that claim only.

# One column

27 December 2026 · [Earlier formulation and RW reductions](UNIFORM.md) · [Local checks](matrix-check.mjs) · [Project criteria](../../../method/criteria.md)

## The question

**For every $k\ge1$, is there an $n\ge1$ such that you can win the following game for every four-coloring of the binary $k\times 2n$ matrices?**

Start with a pile containing the empty matrix with $2n$ columns. Play $k^2$ turns. Your opponent takes a matrix from the pile.

* If it has $k$ rows, set it aside.
* Otherwise put $2^n$ distinct one-row extensions of it in the pile.

You win if there is a column $t$ such that **the following numbers all have the same parity**.

1. $t$ itself.
2. The common prefix length of each pair of matrices set aside, reading row by row.
3. For each matrix set aside, the number of colors possible given its first $t$ columns.

Columns start at 1. Reading row by row means concatenating the rows into one bit string and counting the matching initial bits up to the first difference. The count in item 3 uses all matrices with the specified columns, including ones that never entered the pile. The coloring is given at the outset and may omit colors. You choose the extensions. Removal is permanent. The pile cannot run out prematurely, since even the binary tree of height $k$ has at least $k^2$ nodes.

**Example.** Let $k=n=2$. Color by the two bits in the first column. Whenever a row is needed, offer $0000,0001,0100,0101$. Any two different rows in this offer have common prefix length 1 or 3. Any complete matrix set aside admits just one color at $t=1$. Thus column 1 works on every play.

There is also a version without the pile. Have the opponent build $k$ matrices in succession, one row at a time, choosing each row from $2^n$ options you supply on first reaching that sequence of preceding rows. Reuse the options at the same sequence. Score just the resulting $k$ matrices, comparing distinct matrices in item 2. The same equivalence holds.

## Results

I get the following by explicit finite reductions over PA. These are paper proofs. The checks below test parts of the transformations.

| Change | Result |
|---|---|
| The game above | Equivalent to the single diagonal Replay Windows sentence |
| At most three colors | Four columns suffice for every $k$ |
| Drop item 1, keeping agreement between items 2 and 3 | Elementary at a fixed column |
| Drop item 2 | Ten columns suffice |
| Require more than $2^n$ extensions | False for all sufficiently large $k$, even with a constant coloring |
| Require the parity of every pair of rows offered together, including unchosen ones, to agree with $t$ | Still equivalent to RW |
| Use $k$ colors instead of four | Still equivalent to RW |

A fourth color and the parity of the column number let us replace three common levels by **one column**. The rules do not designate a side or restrict the structure of any individual offer. Only the matrices the opponent actually takes are scored.

## 1. Recovering the offers from the score

A set of $2^n$ distinct rows of length $2n$ is called a $p$-offer here if every pair has longest common prefix length of parity $p$. These are precisely the maximal homogeneous sets used in [Three colors, three levels](UNIFORM.md). At a split at bit $i$ the common prefix length is $i-1$. Thus the bits of parity $p$ have to be determined by earlier bits. Only the other $n$ bits are free, so the maximum size is $2^n$. Equality makes every choice of the free bits possible. These observations also show that each Odd-offer meets each Even-offer in exactly one row, by successively taking each forced bit.

Use $V_a(d,r,n)$ as an intermediate test. Given an $a$-coloring of the $d\times 2n$ matrices, choose one parity $p$. Build $r$ matrices by the successive-row version, using only $p$-offers. Require a common $t$ of parity $p$ such that every resulting matrix has a color count of parity $p$ at $t$. Repetitions count too. Write $B_a(k,n)$ for the pile game.

**From $V$ to the pile.** $V_a(k,k^2,n)$ suffices for $B_a(k,n)$. On every removal, use one simulated path through the removed matrix. This is possible because every row on its path was originally offered, and the same offer is retained at each prefix. For an incomplete matrix expose the offer for its next row, put the corresponding extensions into the pile and finish the simulated path privately in any legal way. A full matrix taken from the pile is itself a simulated path. The simulation can make extra commitments and record extra full paths without weakening the guarantee. Pairwise agreement follows by looking at the first differing row. The earlier rows have even total length. This direction already satisfies the stronger condition on all sibling rows.

**From the pile to $V$.** For $K=d+r+8$ we have

$$
                 B_a(K,n)\quad\Longrightarrow\quad V_a(d,r,n).
$$

Here is the useful observation. At a history of a winning strategy with at least $4K$ turns left, **all pairs of sibling rows offered so far have one common prefix parity**. To witness a pair of siblings in the score, the opponent needs one full matrix below each child. Such a matrix might already have been set aside. Otherwise the opponent can follow the child or one of its remaining descendants in the pile down to a full matrix and remove it, at a cost of at most $K$ turns. The subtree cannot have disappeared without a full matrix having been set aside there. The resulting two matrices witness the parity of the original sibling pair. Two conflicting pairs therefore give a loss within $4K$ turns. This argument works even if both pairs come from the same offer.

Pad a $d$-row coloring by ignoring $K-d$ **leading** rows. Their presence does not change any color count on the last $d$ rows. Follow one stem for $K-d$ steps and use the root offer's parity for $V$. To supply each requested offer, remove the corresponding partial matrix if it is still in the pile, and otherwise read its previously recorded children. Remove each requested full matrix once, recording repeats. This costs at most

$$
             K-d+r(d+1)\le K^2-4K.
$$

Thus every required offer is homogeneous of the root parity and, by size, maximal. Finally force two full matrices below distinct children of the root, using at most $2K$ further turns. This fixes the parity of any winning column, even if all simulated paths coincided. Any completion of the pile game supplies the required column for all recorded points. The same proof works against an adaptive opponent in $V$, since each offer is given before its row is picked.

In the version with $k$ successive matrices and unrestricted offers, reserve four extra paths to expose conflicting sibling pairs. One can revisit a prefix by selecting its previous rows, and then take any member of the offer. Pad the dimension and use any ignored coordinates. The same extraction works for a dimension at least $\max(d,r+4)$. Conversely $V_a(k,k,n)$ directly supplies a strategy for that version.

## 2. Upper reduction

The [uniform-offer theorem](UNIFORM.md#from-registration-to-uniform-offers) gives, from RW via registration, any prescribed number of consecutive common levels at which every tested matrix has the parity of the offers. Use $a$ colors, dimension $d$, $r$ paths and a block of three levels. This gives a width $H$. If $H$ is odd take $2n=H-1$, lifting an arbitrary coloring of the shorter matrices by ignoring a final bit in each row. Project the offers and extend any selected shorter row to the least surviving longer one in its offer. This preserves repeated prefixes. At most one level of the block is lost. If $H$ is even just take $2n=H$.

Among two consecutive surviving columns one has the same parity as the offers. This proves $V_a(d,r,n)$, uniformly in the finite parameters. In particular the upper proof works with either four or $k$ colors, and for the strengthened sibling condition.

## 3. The one-column reduction

It remains to recover the three-level assertion from $V_4$. This is the part where a single test has to carry more information than ordinary finite backward induction can supply.

Let $U_3(k,k,3,m)$ denote the [earlier game](UNIFORM.md#the-question) with $m$ bits per row. It asks for three distinct common levels with the right color-count parity. The levels themselves have no parity requirement. We show

$$
 V_4(k+3,3k+4,n)\quad\Longrightarrow\quad U_3(k,k,3,2n-1).
$$

Write $N=2n$. Given the old three-coloring $c$ on $k$ rows of length $N-1$, construct a four-coloring on $k+3$ rows of length $N$.

### Prescribing counts

At a prefix of $t$ columns, think of the matrix as a node of a tree of branching $2^{k+3}$. Any prescription of numbers in $\{1,2,3,4\}$, determined by the columns present, nonincreasing on paths and ending at 1, is realized by a four-coloring. Give the root the prescribed number of colors. From a node with $s$ colors give child $i$ the prescribed number of consecutive colors in cyclic order starting at index $i\bmod s$, numbering from zero. The children cover the parent since there are at least $s$ of them. The singleton leaf colors have exactly the required counts by induction upwards.

Give the root and column 1 size 4, and column $N$ size 1. For $2\le t<N$ use these rules.

* **First row.** Bit 1 sets a shift $e\in\{0,1\}$. Bit 2 selects either the auxiliary case or the main case.
* **Auxiliary case.** Use size 3 at column 2, size 2 at column 3, and size 1 thereafter.
* **Main case.** From each of the next $k$ rows read $N-1$ bits starting at bit $1+e$. Call the resulting matrix $x$. The second bits of the last two rows choose a delay $b\in\{1,2,3\}$ by any fixed surjection.

Write $h_i(x)$ for the color count of $x$ in $c$ at level $i$. In the main case prescribe the count

$$
 h_{\lambda_b(t)}(x)+e,\qquad
 \lambda_b(t)=
 \begin{cases}
  \max(1,t-2)&t\text{ even},\\
  \max(1,t-b)&t\text{ odd}.
 \end{cases}
$$

These are valid prescriptions. All controls are visible by column 2, and $\lambda_b(t)+e\le t$. For each odd interior $t$ the three delays use levels between those of the neighboring even columns, with truncation at 1. Thus the indices never decrease. The colors needed for the count of $x$ are determined by the columns of $x$ already visible. The endpoint prescriptions take priority for small $N$.

**The reason for the staggered indices** is that the three tests coincide at even columns and separate at odd columns. At odd $t\ge5$ the three values of $\lambda$ are precisely $t-3,t-2,t-1$.

### Forcing Odd

Suppose the $V$ strategy chooses Even. It fixes the even bits, so its first offer contains rows with either first bit. If either selected row gives the auxiliary case, that one play rules out every even column. Column 2 has count 3 if interior, all larger even columns have count 1, and column $N$ always has count 1.

Otherwise use both first rows, retaining one path for each shift. On the unshifted path, projection to the first $N-1$ bits of each next offer is a maximal Even-set. On the shifted path, fix the unused first bit to zero, which is free, and project to the last $N-1$ bits. The resulting set is a maximal Odd-set, since deleting a leading bit reverses positions. The two projected sets meet in exactly one word. Select representatives so that both paths give this word, and continue until all $k$ rows of $x$ agree.

The offers need not be visible simultaneously at the outset. At each coordinate make a provisional trip down each of the two paths to read the offers. Then retain the matched extensions for the next visits. Complete both final paths. Repeated prefixes retain the necessary offers. At most $2k+2$ paths suffice. On every even interior column the index $\lambda_b(t)$ is independent of the delay. Thus the two counts are $h_{\lambda}(x)$ and $h_{\lambda}(x)+1$, of opposite parity. Column $N$ has count 1, so also fails for Even. This contradiction forces Odd.

### Reading three levels from a single column

The global Odd strategy fixes the first bit $e$ of the first row. It leaves the second bit free. Make one auxiliary play. Column 1 has count 4, and column 3, when present, has count 2. Any winning column must therefore be odd and at least 5. For all other plays use the very same representative of a main-case first row.

On the next $k$ rows read the projected offers. For $e=0$ these are maximal Odd-sets of length $N-1$. For $e=1$ the deleted first bit is fixed by the offer and the remaining sets are maximal Even-sets. Use these as the offers for the old game with parity Odd if $e=0$ and Even if $e=1$. Take canonical representatives of selected words. A repeated projected prefix then returns to precisely the same physical prefix.

For each old completed $x$, make three visits through that prefix, choosing the three delays. This is possible since second bits are free under global Odd. At the common winning column $t$, each of

$$
               h_{t-3}(x)+e,\qquad h_{t-2}(x)+e,\qquad h_{t-1}(x)+e
$$

is odd. Hence those three common levels of every old $x$ have the required parity. The total cost is $1+3k$ paths, with spare paths filled arbitrarily. This completes the reduction.

The proved arrows are uniform finite inductions on plays, prefixes and tables. Together with [the earlier two simulations](UNIFORM.md#proof-outline-and-quantitative-statement), they give the equivalence to the **single diagonal RW sentence** over PA for the direct finite game codings. In the $k$-color version, for the lower direction use four colors in the larger dimension, ignoring the others.

## 4. Sharpness and failed simplifications

**Three colors.** Take width 4. If some complete matrix has an odd color count at column 1, use Odd-offers that always fix the first bit of each row to that of the matrix. This forces the count and the right pairwise parity at column 1. Otherwise every first-column count is exactly 2. Use ordinary finite backward induction on a single matrix, playing successive bits of each row alternately from Odd, where Odd wins for an odd count at column 2. The winning side's bit strategy at each row gives a whole offer of that parity. Use it throughout the pile. If Even wins, column 2 works. If Odd wins, the count at column 2 is 1 and stays 1, so column 3 works. This proof tolerates any number of turns up to exhaustion.

**Without requiring $t$ itself to agree**, solve the same one-matrix game for any fixed column. Its winning side supplies the offers.

**Without comparing pairs**, take width 10. Fix any reference matrix. Its positive counts, at most 4, cannot decrease strictly at every step through its first five columns. Two consecutive equal counts give a column of the matching parity. At each row offer all $2^5$ extensions of the reference row's first five bits. Every resulting matrix has exactly the reference counts through column 5.

**More than the square root.** A set of more than $2^n$ rows must contain pairs of both prefix parities. At the first move such pairs can be exposed by taking full descendants of the corresponding children in at most $4k$ more turns. For $k\ge5$ this fits the budget. Conversely, the upper strategy for the square root also handles smaller branching by taking subsets, for as long as moves are available.

## 5. Other views and scope

**Arithmetic form.** Read each row with the least significant bit first. The pile consists of sequences from $\{0,\ldots,4^n-1\}$. For two full sequences let $a,b$ be their first unequal entries. The parity in item 2 is that of $\nu_2(a-b)$, since the preceding whole rows contribute even length. The color count in item 3 is the number of colors attained on a coordinatewise residue class modulo $2^t$. This is a literal translation of the same test. The matrix form makes it particularly easy to see why one reads by rows but tests by columns.

**Relation to the project.** The graph on words defined by parity of common prefix length is the finite version of the minimal coloring in [Geschke, Goldstern and Kojman, Definition 2.8](https://www.math.uni-hamburg.de/home/geschke/papers/ContRamseyU_rev7_3.pdf#page=6). [Aguilera, Müller and Schlicht, Theorem 2.1](https://arxiv.org/pdf/2011.04947#page=2) record the infinite determinacy comparison motivating the use of successive rows. For finite-game precedents compare [Taranovsky, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) and the [RW audit](../replay-windows/replay-windows-audit.md). I did not locate the same matrix question in the search. Priority is open.

The finite player chooses only rows. Pairwise testing forces a full bit strategy at each expanded prefix, and the pile lets one return to previously untried branches. The common column tests all sampled points at once. The reversal shows that these ingredients together still handle the generality of RW. In particular a single fixed coloring can have many different continuation games. That remains relevant to the project's concern about general-purpose requests.

**Bounds.** These reductions preserve the [RW comparison](UNIFORM.md#interpretation-and-prior-art), including the external coded-model input in the [one-Woodin consistency implication](../../../lean/replay-windows/ONE-WOODIN.md). They give no new exact large-cardinal calibration. The upper argument and the conditional comparison below LT carry over on the same assumptions. No new Lean verification is claimed.

**Checks.** Run `node matrix-check.mjs`. This checks all 1,820 sets of four length-four rows, all 4,368 sets of five such rows, 4,160 intersections of opposite projections, 43,460 decreasing count profiles through width 80, and 40,000 budget pairs. These are local tests. They do not search all pile strategies.

**Decision.** Continue with the matrix question. A further restriction worth testing is whether the colors can be required to be invariant under permuting the rows. The current proof uses distinguished rows for shifting and choosing the delay. The first unresolved direction is whether the symmetric restriction still implies the unrestricted game.
