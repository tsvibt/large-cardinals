> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-forests-and-tree-colors, commit 06de7bb6ba94, path jobs/2026-12-31-dd-forests-and-tree-colors/Left-edge.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6; two reports) for the theorem, over PA, using published facts on Laver tables (Dougherty and Jech). DD ⇒ LT stays open. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-dd-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md), for that claim only.

# Moving the rewrite to the left edge

Use [the two color tests](Trees.md), with one change. Test (D) in contexts of the form
$$
C[t]=(\cdots((t v_1)v_2)\cdots v_d).
$$
The requirement is $C[x(yz)]\sim C[(xy)(xz)]$ whenever both fit, including $d=0$. Test (E) is unchanged. One can even restrict each $v_i$ to be a left comb $g_j$, where $g_1=g$ and $g_{j+1}=g_j g$.

**Theorem.** The resulting principle is equivalent over PA to LT. The same holds if all contexts are allowed. This uses a finite table recognition argument directly on colors. It gives no implication from DD alone to LT.

The contrasting right-edge statement follows from the DD construction, since prefixing a tree by any fixed tree acts on its color by a function. Here one must be able to append right arguments to a rewrite. No compatibility with arbitrary replacement of equal colors on the left is assumed.

## Classical facts and the forward construction

Use tags $1,\ldots,N=2^n$ with $N$ representing zero. In the classical table $\star$, row $N$ is the identity and for $i<N$,
$$
i\star 1=i+1,\qquad i\star(j+1)=(i\star j)\star(i+1),\qquad i\star j>i.
$$
Rows cycle from the first entry with power-of-two period, reaching $N$ exactly at multiples of the period. Projection to lower levels is reduction modulo the smaller size. The table is left-distributive. See [Dougherty and Jech, `3, Proposition 3.2 and the proof of Theorem 3.1′](https://arxiv.org/pdf/math/9209202#page=9). These finite table facts are the only classical input.

Evaluate trees at tag 1 and use the valuation $v_2$ as color with $v_2(N)=n=\infty$. Test (D) holds in every context. For $v_2(j)=r<n$, project to size $2^{r+1}$. There $j$ projects to $2^r$. If $v_2(i)>r$, multiplication by $i$ fixes this projected tag. Otherwise the projected row has period at most $2^r$, since its period is a power of two smaller than the table size. It gives zero. Thus the color stays $r$ in the first case and rises in the second. A right argument of color $\infty$ stays there. This proves (E).

LT says that the periods of row 1 are unbounded. Every already attained ordinary color on a fixed tree persists at higher levels by projection. If the right comb so far has ordinary color $r$, choose a higher level with first-row period greater than $2^r$. The next comb still has ordinary color because the current tag is not a multiple of that period. Finite induction yields any requested survival.

## Converse

Fix $s\ge2$ colors $0,\ldots,s-1$ with last color $\infty=s-1$. For each cutoff $r$ write $u\equiv_r v$ if every allowed continuation $C$ gives the same **capped** color $\min(r,|C[u]|)=\min(r,|C[v]|)$. We initially suppress a finite length budget on the continuations. The last section accounts for it.

**Erasure.** If $|t|\ge r$ then $tu\equiv_r u$. For the empty continuation this follows from (E) and nondecrease, proved from the root tests. If $v$ is the first appended argument, the two permitted rewrites give
$$
t(uv)\equiv_r (tu)(tv)\equiv_r ((tu)t)((tu)v).
$$
The element $(tu)t$ has color at least $r$. With one fewer argument left, erase $t$ on the left and $(tu)t$ on the right by induction. Thus $uv$ and $(tu)v$ agree under the remaining continuation. This is the only place where reaching down a left edge is essential to the erasure proof.

**First returns.** Let $m$ be the first $i\ge1$ with $|g_i|\ge r$. At $r=0$ we have $m=1$. Pass from $r$ to $r+1$ for $r<s-1$. If $|g_m|>r$, the first index stays $m$. Otherwise put $y=g_m$, of color $r$. We have
$$
y g_i\equiv_{r+1}g_{m+i}\qquad (1\le i\le m).
$$
It is literal equality at $i=1$. For $i<m$, write $u=y g_i$. Its color is $|g_i|<r$ by (E), so $|u y|\ge r+1$. Then
$$
y g_{i+1}\equiv_{r+1}u(yg)\equiv_{r+1}(u y)(u g)
\equiv_{r+1}u g\equiv_{r+1}g_{m+i+1}.
$$
The last step appends the single argument $g$ to the induction hypothesis. Thus the intermediate colors after $m$ are below $r$, and the last is at least $r+1$ because $|yy|>r$. The first index doubles. In particular the first occurrence of the last color among the left combs is at $N=2^n$ for some $n\le s-1$. Since $r_k$ is ordinary and the generator has least color, $N>1$.

**Rows.** At the final cutoff write $\equiv$ for $\equiv_{s-1}$. For all $1\le i,j\le N$,
$$
g_i g_j\equiv g_{i\star j}.
$$
Row $N$ follows by erasure. Descend on $i$, and within a row ascend on $j$. Column 1 is literal for $i<N$. The induction is
$$
g_i g_{j+1}\equiv (g_i g_j)g_{i+1}
\equiv g_{i\star j}g_{i+1}
\equiv g_{(i\star j)\star(i+1)}.
$$
The middle step appends one left comb. The last step uses an earlier row since $i\star j>i$. This identifies the classical table on left combs in the precise sense needed. It never assumes that same-colored trees are interchangeable in left arguments.

**Period.** Starting at $j_0=1$ let $j_{i+1}=1\star j_i$. By the prefix congruence from the root tests, $r_i\sim g_{j_i}$ implies $r_{i+1}=g r_i\sim g g_{j_i}\sim g_{j_{i+1}}$. The first $k+1$ comb colors are strictly increasing because they are ordinary and the generator has least color. Hence the $k$ outputs $j_1,\ldots,j_k$ of the first row are distinct. Its period is at least $k$, which suffices for LT. No formula for the spacing between used colors is necessary.

## Finite budget

Here are explicit margins to interpret the preceding proof for a coloring of finite depth. Set $Q=2^{s-1}$, $D=4(Q+1)^2+k+5$ and take the available tree depth at least $10D+10s+20$. Use only appended arguments $g_j$ with $j\le Q$ and lists of length at most $D$. For cutoff $r$ and budget $d\le D$, equality of capped colors for **all** these lists of length $\le d$ is a transitive comparison. Appending one such argument costs one unit of budget. Direct uses of (D) hold with the full budget when the displayed terms fit with those continuations.

* In erasure the induction at budget $d$ uses two erasures at budget $d-1$. In each child the maximum starting depth, counting also $Q$, increases by at most two. The displayed intermediate terms add at most three to the starting depth before continuations. Initial erasures in the applications start below $2Q+5$. So depth $2Q+5+3D+4$ suffices for their trees. The larger stated bound covers the extra $2s+6$ levels for nondecrease and prefix congruence.
* Each doubling argument starts afresh at the full budget and costs at most $Q$ appends. Only the empty-continuation color consequences pass to the next cutoff. In the row argument there are at most $Q^2$ induction entries, each costing at most one unit beyond the maximum prior cost. Thus all required comparisons hold at least at budget zero.
* The final right-comb induction needs depths at most $k+Q+2$ plus the prefix congruence buffer. The proof works with one finite coloring. In particular the strengthened question also reduces back to $\Pi^0_2$.

## Possible next comparison

Over PA the DD-to-LT implication would follow if arbitrary survival with the two root tests yielded arbitrary survival with the rewrite on the leftmost path and left combs as the attached arguments. One may change all colors, the size of the palette and the trees' evaluations. The proof bounds the needed continuations as a function of the **output** palette. A bound solely in terms of the desired survival, independent of palette size, would be a different assertion. No such bound is proved here.
