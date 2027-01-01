> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/OneCube.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A single string as the argument

This alternative even removes the two-coordinate domain of [A family of arrows](Arrows.md). It costs a rule for reading a string from both ends. The input functions here take **one binary string**. The orientation that reads the far end of a string is determined by the other arguments of its function. There is no arbitrary coloring or designated input relation.

## Statement

For every $k\ge4$, is there $n\ge 2k+2$ with this property?

Take a family of partial maps $f:\{0,1\}^{2n}\rightharpoonup 2^{[n]}$, each with exactly $k$ arguments. On every $2^n$ strings there are $2^{nk}$ members with domains contained in those strings, pairwise disagreeing somewhere on their common domains.

Call a member uniform if all pairs of its arguments first differ at positions of a single parity $p$, numbered from 1. At an argument $x$ of such a member read the bits of parity $p$ **backwards**, giving the set
$$
 R_p(x)=\{i\in[n]:x_{2(n+1-i)-p}=1\}.
$$
For an integer $h$ write $x\sim_h y$ for agreement on the first $2h$ bits and $S_h=S\cap[h]$. Order sets by their membership strings, with $1>0$ starting at position 1.

Some uniform member admits $k\le a<h\le n/2$ with the following property. At each argument $x$, writing $T=R_p(x)$ and $S=f(x)$, either
$$
 S=T_h\subseteq[a]
 \qquad\text{or}\qquad
 |S_h|>a,\quad S_h\ge T_h.
$$
In the second case require the following.

* The third member of $S$ has parity $p$. All second-case answers at $\sim_h$-equivalent arguments are identical.
* If $S$ meets $[k]$, there is an argument $y\sim_h x$ of some uniform member of parity $p'$ such that $R_{p'}(y)_h=S_h$.

In particular $p'$ is that other member's own parity. The same string can be read in two ways if used in two different uniform members.

## Equivalence

Over PA the statement is equivalent to $\forall d\,L_d$. Using $[d]$ instead of $[k]$ in just the last bullet gives the fixed-order equivalence with $L_d$ when one requires $n\ge 2(k+d+1)$. The two halves of a string can be kept distinct throughout the proof.

### Forward

Write $r=\lfloor n/2\rfloor$. Take $r$ to be a sufficiently large winning horizon for $L_d$ with $d=k$ for the diagonal. From each argument $z$ of every uniform member of parity $p'$ form the point
$$
 (z\restriction 2r, R_{p'}(z)_r).
$$
Adjoin $B=[d+1,r]$ in each row as a temporary default. Use [the full-cube construction](Stopping.md#forward) on these points. The bit commitment determines a homogeneous set of $2^r$ prefix rows with parity $p$. Extend each row in all ways with the remaining bits of parity $p$ free and the other bits zero. This gives $2^n$ strings. The supported partition given in the question uses only uniform members of parity $p$, since $k\ge4$. Its coordinates are individual strings and the answers have $2^n$ possibilities. At most $k^2$ queries suffice, by the same partition search. At an argument $z$, answer on its prefix row using $T=R_p(z)_r$, padding output sets by zeros after $r$.

There is one extra issue. The displayed test wants a common **full answer** even on different prefix rows that still agree through the final level. Use the following modification.

Keep representative plays for the rows reached so far. When a new prefix row comes in, for each representative decide whether the first differing pair will be visible. If the rows agree, reuse that representative. Otherwise use the [halving procedure](Maxima.md#answering-one-entry) at the index of the first differing pair. If the difference can be reached within half the usable remaining rounds, reach it now. Otherwise restrict to half the remaining rounds and the difference stays invisible. Reuse a representative for which the difference will be invisible. If there is none, store the new play. These decisions are permanent, so any two rows still matching at the final level use the same representative.

When reusing a play, cut the queried $T$ at the common pair length $\ell$ of the new and representative rows. All legal candidate tails through $\ell$ transfer to the representative by the prefix rule. This truncation has no effect through the final level $h\le\ell$. Use the selection already stored for that representative. A visible earlier candidate can still be submitted as a quiet path using the truncated tail, and otherwise the common full selection works. For fewer than three visible positions decide their visibility individually as in the original proof. Thus all second-case outputs in a prefix class are identical. A selection from the temporary default misses $[d]$. Every other selection has a witnessing point from some uniform member, giving the last bullet.

There are at most $k^4$ extra decisions. For example $2^{20(k^2+1)^2}(2d+2k+40)$ rounds suffice, as each decision keeps at least half the usable reserve. Take $a$ at the end of the queries and $h$ after $d+2$ fillers, leaving another inspection. This is exactly the count argument in [Stopping and advancing](Stopping.md#forward). The extra condition $h\le n/2$ holds by construction.

### Reverse

Use a target board of order $d$ and $s$ rounds. Put $D=d+8$, $v=1+s(D+1)$, and choose $k\ge\max(2v+2,d+4)$. At the size $n$ supplied, set $r=\lfloor n/2\rfloor$. Use the [reverse construction](Stopping.md#reverse) on $r$ positions, with the board horizon $\lfloor r/D\rfloor>s$, and call its allowed starts $E$. The provisional test for partial assignments on a homogeneous prefix block is the one there, with width threshold $k$, agreement with $E$ through level $h\le r$ for all advancing answers, and third parity fixed by the block.

Suppose that every homogeneous $2^r$-set of prefix rows has a query procedure forcing failure within $v$ queries. For each homogeneous $2^n$-set $C$ of long strings, project to its first $2r$ bits. The projection is a homogeneous $2^r$-set of the same parity $p$. Equality in the splitting bound forces every free bit at every reachable prefix to be available. Thus for every permitted $(x,T)\in E$ with $x$ in this projection, choose a distinct $z\in C$ such that
$$
 z\restriction 2r=x,\qquad R_p(z)_r=T .
$$
This is possible because $2r\le n$ and these $r$ prescribed bits lie in the last $2r$ positions, all at the free parity. This is where reading backwards is useful.

Run the procedure using these representatives as query coordinates. Branch over all $2^n$ answers, passing only their first $r$ positions to the procedure. At the terminal assignments add the default coordinate on every used prefix row. Pad to exactly $k$ queries on distinct representatives from $E$, always allowing all answers. There are enough default coordinates and at most $2v$ required coordinates. This gives $2^{nk}$ pairwise conflicting maps on $C$. For every nonhomogeneous block use all assignments on $k$ strings containing a triple of mixed first-difference parities. These members cannot be uniform, and hence cannot provide false witnesses via their backwards readings.

Take the union over the blocks. Every uniform member uses actual representatives of points of $E$ for its own parity. In a purported solution, answers projected to $[r]$ meet the provisional test on the original terminal assignment. In detail, the second-case answers on a prefix row agree because they agree even on its entire $h$-class. The last bullet supplies projected witnesses in $E$. If an advancing answer misses the tested initial segment, it also misses $[d]$. On that row the default input $B$ must advance, since $h>k>d$ and $B_h$ ends at $h$. The common advancing trace dominates $B_h$ and misses $[d]$, hence equals $B_h$. This gives a witness in $E$ in this case too. Restrict off padding. This contradicts forced failure.

We therefore obtain the required prefix block and adaptive answers. [Recovering the windows](Stopping.md#recovering-the-windows) now gives $L_d$. This proof does not need a common coloring that takes every value on every large homogeneous set, which would be impossible by finite game determinacy. The readout changes with the splitting parity.

This is a paper argument. The extra prefix-reuse argument is the first step to audit independently of the array version.

