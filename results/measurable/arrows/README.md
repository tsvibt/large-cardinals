> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/README.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# A prefix problem for the measurable hierarchy

30 December 2026 · Paper reductions over PA · [Proofs](Proofs.md) · [Small checks](check.py)

**Current checkpoint** · [A Family of Arrows](Arrows.md) · 30 December 2026  
**Previous checkpoint** · [Two Equal Maxima](Maxima.md)

The current version removes the independent relation and the separate choice of homogeneous rows. [One cube](OneCube.md) gives a version with functions of a single binary string. See [the checks](Checks.md) for verification and open questions.

Here is a static version of the [one-board First Surviving Path principles, §1](../grid-and-path-windows/One-board-leftmost-paths.md#1-finite-question). It uses a relation between two binary cubes, a partition of a product, and one common prefix length. The relation can be completely arbitrary subject to a size condition on each fiber. In particular there is no rule for how the data have to vary from one string to the next.

**Further simplification.** [Two equal maxima](Maxima.md) replaces both maps by one partial function. [The same-row obstruction](Rows.md) shows why agreement through a prefix is useful.

## The question

Write $[n]=\{1,\ldots,n\}$, $X=\{0,1\}^{2n}$. Write $x\sim_h y$ for agreement in the first $2h$ bits and $S_h=S\cap[h]$. Compare sets by their membership strings from position 1, with $1>0$.

**For every $k\ge1$, does some $n\ge4$ work?**

Take any $A\subseteq X\times 2^{[n]}$ such that each $x$ occurs with some set missing at most $k$ positions.

Find $C\subseteq X$ of size $2^n$ whose pairwise first differences all have the same parity $p$, numbering bits from 1. Require the following.

Partition the space of pairs of maps
$$
 f:C\to A,\qquad b:A\to[n]
$$
in any way into parts each specified by fixing at most $k$ values in total. Some part must admit an $h\in[n]$ satisfying the following for **every** fixed $f(x)=(y,S)$ in it.

1. $x\sim_h y$, $|S_h|\ge4$, and the gap between the second and third elements of $S_h$ has parity $p$.
2. For every fixed $b(z,T)$ in that part,
$$
 z\sim_h x,\quad T_h>S_h
 \quad\Longrightarrow\quad
 \max T_h=b(z,T)<|S_h|.
$$

Only fixed entries count. A part contains all completions of the specified entries. Different parts can fix different entries. All the objects in this statement are finite.

For example, if $S_h=\{2,4,7,9\}$ and $T_h=\{1,3\}$, the second test in the same prefix class requires the value 3 and passes with it. For $T_h=\{1,4\}$ no value works. An earlier set must end before the **number** of positions in the selected set.

## The theorem and the extra quantifier

Separate the two uses of $k$. Give the missing-position bound the name $d$ and the number of fixed entries the name $w$. Write $P(d,w,n)$ for the finite assertion. For each $d\ge1$ the paper reductions give
$$
 L_d\quad\longleftrightarrow\quad
 \forall w\ \exists m\ \forall n\ge m\ P(d,w,n)
 \quad\longleftrightarrow\quad
 \forall w\ \exists n\ P(d,w,n).
$$
Here and below the sizes of cubes are at least 4 and widths are positive. The single question above is equivalent to the **uniform** sentence $\forall d\ L_d$ by taking $k=\max(d,w)$. There is a [one-clause variant](Proofs.md#the-plus-version) for $L_d^+$ as well.

One way to arrive at the question is to fix $w$ and ask how many positions have to be missing in a counterexample. Let
$$
 a_w(n)=\min_{A\text{ failing the conclusion at width }w}
 \ \max_{x\in X}\min_{(x,S)\in A}(n-|S|),
$$
using relations with every fiber nonempty. The minimum exists, since using just the empty set at each string fails by fixing one $f$ entry. The uniform principle says **for each fixed $w$, $a_w(n)$ tends to infinity**. This $\Pi^0_3$ formulation permits arbitrary relations at all large dimensions. The bound on missing positions controls the number of grids and supplies the default option. Prefix agreement recovers the timing rule on the original input. Projecting a counterexample at $n$ to a smaller dimension gives another counterexample without increasing the number of missing positions. So $a_w$ is nondecreasing and mere unboundedness suffices. The displayed finite question is back at $\Pi^0_2$.

The other useful change in quantifier order is internal to the finite problem. Pick a single cutoff **after** a part has been found. A fixed $b$ value states where an earlier set ends at that cutoff. It still binds when the information grows. A set $\{1,2,r\}$ can force the cutoff past $r$ once it has reached $r$. This is why no sequence of cutoffs, test for a split of two strings, or special rule for a clock occurs in the question.

## What the equivalence costs

* In the forward proof a width-$w$ partition takes at most $w^2$ inspections. A separate finite argument handles comparisons that first become visible late. One integer per point of $A$ suffices even though it must work for every nearby string in $C$.
* In reverse the information on a part can be read under adaptively chosen queries. At each step take the **least** compatible cutoff. A short extra query forces that least cutoff to move. The proof uses at most $1+(2d+13+k)k$ map entries for $k$ rounds, with the same $d$.
* For fixed $d$ the same upper and lower comparisons for $L_d$ carry over if the earlier reflection arguments are correct. For instance the earlier draft argues $L_{d+1}^+\Rightarrow R(\mathrm{ZFC}+d\text{ measurables})\Rightarrow L_d$ for each fixed $d\ge1$. This note does not recheck that calibration or promote it to a uniform reflection theorem. The equivalences here use only the finite definitions. They concern the leftmost-path modification, not the older grid game without that requirement.

The method combines the [quantifier-tradeoff investigation](../../program/quantifier-tradeoffs/README.md) with the [Conflicting Trees partition argument](../../rw/conflicting-trees/README.md). Here the partition is on an ordinary Cartesian product. The main extra work is recovering the sequence of inspections and handling all the comparisons with one cutoff.

## Checks and handoff

Run `python3 check.py` with assertions enabled, using only the standard library. The run gave 8 even and 64 odd sets of maximum size at dimension 2, 579,584 tests of lifted entries with coincident projections, 5,817,600 comparisons in the encoding, 135 budget checks and 1,232 partition/input pairs on the three-bit cube. The encoding test uses orders 1 through 3, both variants and all delay-compatible tails through time 4. It also checks that the three-element sets precede the codes. The script tests local steps. It does not verify the general simulations, the reflection arguments or the full finite searches. No Lean formalization.

First audit the shared value $b(z,T)$ in the forward proof and the preservation of old quiet paths in reverse. The [follow-up](Maxima.md) answers the question of removing the second map. The fixed answer itself records a stopped trace.
