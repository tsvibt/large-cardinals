> **Provenance.** Imported 2026-12-31. Source: branch cardinals/quantifiers-and-simple-matrices, commit 027c76eb8746, path jobs/2026-12-30-quantifier-tradeoffs/RW.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The equivalence over PA of RW with the integer game stated here is checked by a second reader (two reports, both by Claude, claude-opus-5-6). Changes at import: 3 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md](../../../reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md), for that claim only.

# Replay Windows with one coloring of the integers

Paper argument over PA using the project's existing finite simulations. The coding below makes the precision depend on a *single* coloring. All the samples are finite. No determinacy assumption is added.

## The question

For every $k\ge3$ and every computable four-coloring $c$ of $\mathbb N^k$, can you choose a precision $n\ge1$ and a parity $p$ and win the following game?

Build $k$ samples in $(\mathbb Z/4^n)^k$, one at a time. At each coordinate offer an inclusion-maximal set of residues such that $\nu_2(u-v)$ has parity $p$ for all distinct members. Your opponent chooses one member. Reuse the offer whenever the same tuple of preceding coordinates recurs, including the empty tuple. You may otherwise adapt.

Win if some $0<t<2n$ of parity $p$ makes
$$
 \#\{c(y): y\in\mathbb N^k,\ y\equiv x\bmod 2^t\}\equiv p\bmod 2
$$
for **every** sample $x$. Congruence is coordinatewise. The representatives used for a valuation do not matter since distinct residues differ before bit $2n$.

One can quantify just over primitive recursive colorings. The prefix is naturally $\Pi^0_3$ for either reading. For a given precision the finitely many palette membership queries are existential machine facts. Guess all palettes, a strategy, and occurrence witnesses, then universally rule out extra occurrences. For arbitrary program indices the other way to discharge an instance is to witness an input diverging or giving an invalid output, also $\Sigma^0_2$. A finite strategy can use the entire correct palette table. It need not be computable uniformly from the input index.

## Finite RW implies the question

Read bits least significant first. The valuation is the common-prefix length. A maximal offer fixes the bits of parity $p$ in positions numbered from 1, as functions of previous bits, leaving the others free. This follows by inspecting the splits of the prefix tree.

Use the finite game $V_4$ of [One column](../../rw/three-questions/MATRIX.md), with the same $k$ paths and dimension, and width $2n$. Prescribe the number of colors at each proper prefix to be the actual palette size for the corresponding congruence class. At depth $2n$ prescribe 1, which makes this last even column unusable. These sizes decrease weakly. They are realized by a finite coloring. At each node of size $s$ order its colors and give child $i$ the requested number in cyclic order starting at $i\bmod s$. The $2^k$ children cover the parent. Thus the earlier finite equivalence gives the desired strategy. The argument also applies to arbitrary colorings in ZFC.

## Why the reverse needs a construction

Allowing a fresh precision for each computable coloring could weaken a uniform finite theorem. It is not enough to choose a different hard coloring at each width. The following gives one primitive recursive coloring per parameter working at every width.

Fix a target of $r$ rounds and $r$ whole words and set $k=10(r+1)^2$. Use the horizon-independent feedback board in [the RW audit, §§2.1–2.4](../../rw/replay-windows/replay-windows-audit.md). This specific board at every $r$ suffices for RW by that finite reduction. Its next bit depends only on the prefixes seen so far.

Define a tree of counts on $k$ binary tracks. Set the root and depth 1 counts to 4. At $t\ge2$ read the first even bit of word 1 to select a branch.

* Auxiliary branch. Let $b$ be the first 1 position in the even track of word 2, default infinity. Use count 3 before $2b+1$, 2 at it, 1 later. Even never succeeds. Odd can be denied any specified odd column greater than 1.
* Ordinary branch. At $j=\lfloor t/2\rfloor$ use exactly the ordinary two-track decoding of [Uniform offers, From one coloring back to feedback](../../rw/three-questions/UNIFORM.md#from-one-coloring-back-to-feedback). Word 1 gives the start on the even bits after the tag. Word 2 claims A or B by its first odd bit. Word 3 gives the bit game at positions $(2i-1,2i)$ under A or $(2i,2i+1)$ under B. The next $r$ words encode the successive whole moves. On these and later words use the odd bits for the claimed side and even bits for the other. B supplies the count $b$ of leading zeros on the next word's B track. A selects early or late with the first A bit of the next word. If $w$ is the board output, use
$$
 E_j=[j\le b],\qquad H_j=[\exists i\ (b<i+1\le j\ \land\ w_i=1)].
$$
For A use $2+E_j$ or $2-H_j$ respectively. For B use $1+E_j$ or $3-H_j$. Each count is known at the stated depth and decreases weakly along a path. In particular only the first $j-1$ board bits are needed.

Realize these counts on integer tuples by the same ordered cyclic palettes as above, taking the next column's bit vector as child number, with the all-zero column numbered zero. Choose the first color after all nonzero bits have ended. Further zero columns preserve it. Conversely every requested color at a node occurs by moving to a child starting with that color and then taking zeros forever. This is primitive recursive and realizes the entire infinite tree exactly.

### Decoding a win

Even is impossible. If word 1 ever gives the auxiliary branch use it. Otherwise keep one word 1 and choose opposite claims in word 2. At word 3 play the shifted strategies against each other, obtaining identical inputs through the first $n-2$ bits when $n\ge2$. On subsequent words a chosen track on one path is free on the other, so copy it there, revisiting the actual prefixes. This uses at most $2r+8$ samples by the scouting argument in the linked proof. The counts have opposite parity on every candidate even column. For $n=1$ there is no even candidate.

For Odd, column 1 fails. The possible odd columns are $2j+1$ for $1\le j\le n-1$. The auxiliary branch deletes any one $j$ in one sample. Delete $1,\ldots,r+1$, or all scales if fewer. A winning strategy must leave a scale, so $m=n-2>r$. Run the ordinary feedback simulation at length $m$. Its largest scale is $m+1$, just as required. More explicitly let $S$ be the scales good for every sample so far. It never becomes empty and only shrinks. Maintain $p_0=r$ and $p+1\le j$ on $S$ for the current cut $p$.

1. Scout each new start via word 1. Word 2 announces the side and the word 3 offer gives its bit strategy, retaining the unused first bit for B. Return to these representatives to play or resume any prefix, with the free bits supplying the opponent's moves.
2. On a new B result try both early and late tests after the same marker. This forces $b<j$ and no hit with $b<i+1\le j$ on $S$. Remember $b$. On an A result store the prefix through the output.
3. Delete $p+1$. For each older A result specify $b=p+1$. Early fails, so late must witness a hit $i>p$ with $i+1\le j$ throughout the remaining $S$ (take the first such hit). Advance to the maximum of $p+1$, these hits and any newborn B bound. The invariant persists, this cut is at most $m$, and all older B results are dark across the interval.

Initial deletions, scouting, primary plays, extra quiet tests, advances and live probes together cost at most $2(r+1)+3r+\binom r2\le k$ samples. Unused samples are harmless. These are precisely the finite steps of the earlier reduction, with the terminal column excluded and the auxiliary marker targeting only odd columns. This proves the claimed reversal subject to the cited finite simulations.

## Why we still need adaptive offers

A tempting simplification commits in advance to one full tree of offers, then asks only that every two outcomes have some shared successful column. This is false, even for two rows. Here is a fixed-width counterexample for the finite $V_4$ game, and the same argument works with the endpoint excluded.

At width $2n$ use count 4 at depth 1, count 1 at the leaves. For $n\ge2$ let $j$ be the first $i\in[2,n]$ for which bit $2i-2$ of row 1 is 1, default $n$. Bit 1 of row 2 selects L or R. On the interior columns $2\le t<2n$ set the L count to 3 before $2j-1$ and 2 thereafter. Set the R count to 2 through $2j-1$ and 1 afterwards. These are decreasing and determined by the visible prefix, so the cyclic palette construction applies.

For Even fix row 1 and branch on the free bit 1 of row 2. L needs an even column at least $2j$, R one at most $2j-2$. For Odd every $j$ is attainable since row 1's even bits are free. Choose one outcome per $j$. Its good odd columns $2i-1$ have $2\le i\le n$ and require $i<j$ on L or $i>j$ on R. These intervals have empty common intersection since $j=i$ is available. Two intervals already fail to intersect, or one is empty. At $n=1$ neither column works. In fact one computable coloring defeats the static version at all widths with the endpoint excluded. Use the same tree with no leaf override and let the first index range over all $i\ge2$, default infinity. Realize it on integers as above. In the Even argument, if no marker is visible then L has no good even column. For Odd all the finite choices $2\le j\le n$ are still available. Thus moving the precision outside the coloring does not explain the obstruction.
