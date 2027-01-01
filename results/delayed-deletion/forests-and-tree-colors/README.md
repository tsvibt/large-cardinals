> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-forests-and-tree-colors, commit 06de7bb6ba94, path jobs/2026-12-31-dd-forests-and-tree-colors/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6; two reports) for the equivalences stated in this file, over PA. The left-edge rows of the table use published facts on Laver tables (Dougherty and Jech). DD ⇒ LT stays open. Changes at import: 2 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-dd-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md), for that claim only.

# Delayed Deletion as a question about forests

31 December 2026 · Paper proofs for review · Finite checks in [check.py](check.py)

Take a family of rooted forests on one finite vertex set, with their sets of roots nested by inclusion. A parent map takes a vertex to its parent, fixing roots.

> **For every two members $A,B$, the parent map of $A$ must send some member of the family to $B$, taking roots to roots and directed edges to directed edges. Can such families have arbitrarily large height?**

Edges point from child to parent. There are no loop edges, so an edge cannot collapse to a point. The map need not be onto. The two members may coincide. Height is the maximum distance to a root over all vertices and members.

This is **equivalent to DD**, with height $>k$ corresponding to $k$ surviving passes. The order on all positions, the first deletion rule and the special starter disappear. Nestedness involves just the sets of roots. Below, the same result holds for cycles of arbitrary lengths.

## A second question with a way of changing the strength

Write $xy$ for joining two ordered binary trees below a new root. Use one leaf symbol $g$. For every $k$ choose a finite ordered palette with last color $\infty$, so that for every depth the trees through that depth can be colored with

$$
c(xy)=c(y)\quad\Longleftrightarrow\quad c(x)>c(y)\ \text{or}\ c(y)=\infty,
\qquad
c(x(yz))=c((xy)(xz)).
$$

Require $r_k$ to have ordinary color, where $r_0=g$ and $r_{i+1}=g r_i$. Take depths at least $k$. Test rules whenever all displayed trees fit. Each depth may use its own coloring.

| Where the distributive rewrite must preserve the color of the whole tree | Result over PA |
|---|---|
| At the root | DD |
| Anywhere on the path to the rightmost leaf | DD |
| Anywhere on the path to the leftmost leaf | LT |
| Anywhere in the tree | LT |

LT is unbounded first-row periods in the classical Laver tables. Whether DD implies LT over PA remains open in this work. The leftmost path already suffices for LT even when the right siblings along that path are all left combs.

* [Tree colors](Trees.md) proves the first two rows, eliminates the order as an optional extra, and reduces the $\Pi^0_3$ presentation back to a $\Pi^0_2$ finite multiplication-table question.
* [The left edge](Left-edge.md) proves the last two rows with a finite depth estimate. It explains the open reversal as a question about reassignment of colors.
* [Monoids](Monoids.md) gives a third question. Can nilpotent elements have arbitrarily large index in finite monoids with zero, linearly ordered idempotents and the single rule $xab=xa\Rightarrow\exists c\,(ca=ab\land xc=x)$? It also gives a formulation via point stabilizers.

All equivalences here are finite arguments intended over PA. None has been Lean-checked. No priority claim is intended. Earlier references include the [DD handoff](../laver-reversal-attempts/DD-research-handoff.md) and the [earlier recognition theorem for a coherent successor](../laver-reversal-attempts/dd-successor.md). The tree argument needs neither a coherent successor on the original board nor left-distributive choices of answers there.

## DD and the forest theorem

At width $s>0$ a mask $A$ enumerates a subset of $[0,s)$ in increasing order, padding by $s$ on missing inputs, including $s$. Equivalently $A$ is an endomap of $[0,s]$ fixing $s$, strictly increasing until it reaches $s$ and constant thereafter. Let $d(A)$ be the first omitted position, equivalently the first moved point, with default $s$. Composition is right to left. A board is complete if for every $A,B$ on it some $C$ on it satisfies

$$
CA=AB,\qquad d(C)=A(d(B)).
$$

DD at $k$ asks for a complete board with some $H$ satisfying $d(H)=0$ and $H^k(0)<s$. DD asks for this for all $k$.

### From masks to forests

On list lengths $0,\ldots,s$ use the parent map

$$
a(j)=\#\{i<s:A(i)<j\}.
$$

It counts the ones in the first $j$ bits. Its increments are zero or one, it satisfies $a(j)\le j$, and its fixed points are exactly $[0,d(A)]$. Thus the edges $j\to a(j)$ at moved points form a rooted forest. The count satisfies

$$
a(j)\le i\ \Longleftrightarrow\ j\le A(i).
$$

In particular the length map of $AB$ is $ba$. A DD response gives

$$
ac=ba,\qquad \operatorname{Fix}(c)=a^{-1}\operatorname{Fix}(b).
\tag{1}
$$

These are exactly the requirements for $a$ to send the forest of $c$ to that of $b$ preserving roots and edges. Commutation maps an edge to the intended parent pair and the fixed-set condition prevents collapse. Conversely the root and edge requirements imply both equations, including at roots.

For a starter $H$, the only root of $h$ is 0 and $h^k(s)>0$ by the count equivalence. Its height exceeds $k$. For example the starter $01101$ gives the parent list $(0,0,1,2,2,3)$ and path $5\to3\to2\to1\to0$.

### Allowing cycles

Allow any self-maps of a finite set $X$. Write $P(a)$ for the periodic points of $a$, equivalently the eventual image $a^m(X)$ for large $m$. Assume these sets are nested. Require for every $a,b$ some member $c$ with

$$
ac=ba,\qquad P(c)=a^{-1}P(b).
\tag{2}
$$

The forward inclusion follows from commutation. Ask for a map $h$ with some point still outside $P(h)$ after $k$ steps. Forests give this with all cycles trivial. We show that even this allowance of arbitrary cycles implies DD.

Let $\mathcal L$ be the chain of the periodic sets together with $X$. Define $A(F)=a^{-1}F$ on this chain, which is possible by (2).

1. **Every $a$ preserves every $F$ forward.** For $F=P(f)$ start with $u_0=a$ and choose $f u_{i+1}=u_i f$ by (2). Then $f^m u_m=a f^m$. For large $m$, $a(F)\subseteq F$. In particular $F\subseteq A(F)$.
2. **First move.** If $F\subsetneq P(a)$, the permutation of $P(a)$ induced by $a$ maps $F$ onto itself. Thus $A(F)\cap P(a)=F$ and nestedness gives $A(F)=F$. If $P(a)\subseteq F\subsetneq X$, a point outside $F$ eventually enters it. Its last step before entry proves $F\subsetneq A(F)$. Hence the first move of $A$ is $P(a)$, with $X$ as marker.
3. **Strict until saturation.** Let $F\subsetneq G$ and $A(G)\ne X$. Write $G=P(b)$ and take $a(x)\notin G$. Since $b^{-1}F=F$ by step 2, for large $m$ the point $b^m a(x)$ belongs to $G\setminus F$. With $ac=ba$ we have $b^m a(x)=a c^m(x)$, displaying a point in $A(G)\setminus A(F)$.
4. **Board.** Taking inverse images in (2) gives $CA=AB$ and step 2 gives $d(C)=A(d(B))$. Keep maps with $P(a)\supseteq P(h)$ and restrict the chain to $[P(h),X]$. By step 1 these maps preserve the interval and every needed response remains available. Now $H^k(P(h))\ne X$ by the transient assumption. Renumber the chain from zero.

This proves the equivalence. One can demand the more specific linearly ordered forest witnesses, including a tall member with just one root.

### What the conditions buy

If loops at roots are allowed as images of edges, one path of any height answers its own challenge by its parent map. If all root sets are required to be identical, (1) gives $a^{-1}F=F$ for the common set $F$, so every vertex is a root. Incomparable root sets can occur under (1) alone, for instance by disjoint unions of families with independent componentwise choices. We have no reduction from the completely unordered version.

Run `python3 check.py` in this directory with assertions enabled. See [checks](Checks.md) for scope and counts. The code only tests finite constructions.
