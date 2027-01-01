> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-finite-pile, commit 97827b5b3802, path jobs/2026-12-30-rw-finite-pile/README.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The claim in "Equivalence over PA" that PA proves this statement equivalent to RW is checked by a second reader (Claude, claude-opus-5-6). Changes at import: 3 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-rw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md), for that claim only.

# A finite pile game without computability

30 December 2026 · Paper corollary of [One column](../three-questions/MATRIX.md) and [the scale-last argument](../choose-scale-last/README.md).

## Statement

For every $d,k\ge1$ there exists $N\ge2$ such that for every coloring $c:A^d\to\{1,2,3,4\}$, where $A=\{0,\ldots,2^N-1\}$, Builder can win the following public game.

Start with just the empty tuple in a pile. For $k$ turns or until the pile empties, Challenger removes any tuple $u$. If its length is $d$, record it. Otherwise Builder chooses any nonempty $S\subseteq A$ and adds all the tuples $u^\frown a$ for $a\in S$ to the pile.

Builder wins if a single $1\le t<N$ satisfies both conditions.

* For each chosen $S$ and $0\le i<t$, each residue class modulo $2^i$ met by $S$ splits into exactly two classes met by $S$ modulo $2^{i+1}$ if $t-i$ is even, and exactly one if odd.
* For each recorded $x$, the number of colors of tuples in $A^d$ congruent to $x$ coordinatewise modulo $2^t$ has the parity of $t$.

The final scale can depend on the play. The bound $N$ precedes the coloring. The strict endpoint matters. If odd $N$ and $t=N$ were allowed, Builder could always choose sets with the required splits at $N$, and every color count would be 1.

## Equivalence over PA

All data after $d,k,N$ are finite with primitive recursive bounds, so this is a $\Pi^0_2$ presentation. Use the game $V_4(d,r,n)$ from One column, reading bits least significant first. We use the earlier paper reductions between uniform $V_4$ and RW without rechecking them here.

**Forward.** Take the width $N=2n$ from $V_4(d,k,n)$, which works for all colorings. Each removal costs one simulated path, following the chosen prefix, using the next offer for the expansion if needed and filling in the rest arbitrarily. Reuse at identical prefixes makes every removal possible. Finish any unused paths. Every recorded point was tested. The winning column is strictly below $N$, since $N$ is even and its color counts are 1. All the offered sets have the required splits through that column.

**Reverse.** For $d,r$ take the new assertion at $d,k=r(d+1)$. Enlarge the resulting width $N$ to the next even $2n\ge N$ if necessary. For each coloring at this larger width, take its counts of possible colors through levels $t<N$. They are positive and nonincreasing along each branch. For $d\ge2$ realize these counts on the width-$N$ board. Give the root an ordered list of its required size. At each node of size $s$, give child $j$ a cyclic sublist of the required length beginning at $j\bmod s$. Prescribe size 1 on the leaves. The $2^d\ge4$ children cover the parent. The singleton leaves now define the desired coloring. For $d=1$ use dimension two and ignore the extra coordinate in the longer coloring, simulating a second coordinate arbitrarily on each path and using the budget for dimension two.

At most $r(d+1)$ removals suffice to simulate $r$ paths, caching the expansion at each reached prefix and the recording of each full point. At the root, whether both parities occur in $S$ determines the parity of every possible winning scale. On any expansion project its set through the largest admissible length below $N$ for that set and extend by alternating splits up to $2n$ bits with the root parity, using zeros at nonsplits. This is a legal full offer. Map each selected integer to a representative in the original set agreeing through the projection length. Cache by the pile prefix, allowing several paths to coalesce. A final witness works through every projection, so the simulated and recorded tuples see identical counts there. This is the finite instance of the scale-last proof. In particular no hard computable coloring is needed to reverse this version.

## Why the restriction appeared

For arbitrary colorings of $\mathbb N^d$, the same cyclic construction realizes all their counts below the finite bound, giving a win in the unbounded pile directly in ZFC. In dimension one use the padding just described. Conversely the [earlier integer proof](../../program/quantifier-tradeoffs/RW.md) uses only a primitive recursive family for its reversal. Thus the unrestricted infinite statement and the computable version agree over ZFC given those reductions. Quantifying over program indices was a way of keeping the infinite-board wording in arithmetic. It does not make evaluation of the palette of an infinite residue class decidable.

No new large-cardinal assumption or calibration is used. These are paper reductions, with no new formalization or computational test.
