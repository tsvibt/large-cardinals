> **Provenance.** Imported 2026-12-31. Source: branch cardinals/virtual-woodin-partial-swaps, commit ac280d448445, path jobs/2026-12-31-virtual-woodin-partial-swaps/symmetric.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Unordered triples suffice

A finite, positive gadget for [Substitution](graph.md) and [Partial Swaps](virtual.md). It also works in [Intervals of partial maps](families.md). The proof needs no extra intervals or named constants. This is a paper argument.

Make every actual pair in a matching, together with its label, one **unordered** three-element edge. For increasing partial maps use $\{x,f_b(x),b\}$ where defined. Let $H(x,y,z)$ mean that two entries agree or that their set is an edge. Use $H$ for legality of a triple, irrespective of order.

For each letter $a$ form its link on earlier letters by taking the pairs $x,y<a$ with $\{x,y,a\}$ an edge. In the matching problem this is a matching. For an increasing partial map its maximum degree is at most two, because each point has at most one image and one preimage. These bounds suffice. With the order available one recovers the directed swaps by taking the largest entry as label. In the partial map case the smaller of the two remaining entries is the input.

## 1. Tags

Use 53 increasing tag letters, each with link support above every preceding tag. Thus the supports are pairwise disjoint. These can be selected from early jump families in the highest interval. In the original matching formulation take records $b_i,b_{i+1}$, then a starting member in $X_{i+2}$, and request coverage of $b_i$ at that stage. A responding label $p$ in $X_{i+3}$ moves $b_i$ and has every link endpoint at least $b_i$. Therefore $p>b_i$ belongs to the highest interval. Start the next choice at record $b_{i+4}$, above $p$ and all endpoints of its link. This needs only a constant number of spare stages. For interval rows start from an endpoint of the family interval instead. In a standard-stage union these choices use ordinary finite indices.

All tags lie in one fixed early stage. For later moves in their own interval they are below the critical point. For every other interval they are old parameters above it, fixed by the allowed action. The provision for mixing these parameters with moving letters in a single word is useful here.

For $x\ne y$ at most five tags $p$ satisfy $H(x,y,p)$. Two may be $x,y$. Among tags strictly above $\max(x,y)$, at most one has $x,y$ in its support. Among lower tags different from both, at most two are linked to $\min(x,y)$ at $\max(x,y)$. In particular conjunction against any six distinct tags expresses equality.

## 2. A shared-variable disjunction

To express $x=y\lor z=w$, introduce one variable $u_p$ and one $v_p$ for every tag. Require
$$
 H(x,y,u_p),\qquad H(z,w,v_p).
$$
For every ordered pair of distinct tags $p,q$ introduce a private $b_{pq}$ and require, writing $b=b_{pq}$,
$$
 H(p,q,b),\qquad H(u_p,p,b),\qquad H(v_q,q,b).
$$
If $x=y$, take $u_p=p$, $v_p=z$ and $b_{pq}=q$. If $z=w$, take $u_p=x$, $v_p=p$ and $b_{pq}=p$. In both cases the same choices of the shared variables work for all pairs.

Suppose both equalities fail. Remove all tags satisfying either $H(x,y,p)$ or $H(z,w,p)$. At least 43 tags survive. Every $u_p$ and $v_q$ avoids every surviving tag. Retain $s\ge22$ tags on which $u_p<p$ always holds or $u_p>p$ always holds. For each unordered pair choose the orientation $(p,q)$ such that $u_p$ and $q$ are on the **same** side of $p$. This is possible by the common sign. Count these oriented pairs.

* If $b=p$ then $H(v_q,q,p)$ implies $v_q>\max(p,q)$. Indeed the link at the larger tag cannot meet the smaller one. The link at $v_q$ then contains $\{p,q\}$. At most two such $p$ are possible per $q$.
* If $b=q$, the same argument gives at most two such $q$ per $p$ using the link at $u_p$.
* Otherwise $b>\max(p,q)$ and its link contains $\{p,q\}$. If $u_p<b$, it would also contain $\{p,u_p\}$, impossible because $q$ and $u_p$ are distinct and on the same side of $p$. There is at most one link neighbor on each side, by the matching property or by injectivity and upward motion of a partial increasing map. Thus either $u_p=b$ or $u_p>b$ with $\{p,b\}$ in its link. This gives at most three possible $b$ per $p$, and at most two $q$ per such $b$.

Thus at most $10s$ pairs can have witnesses. But $\binom{s}{2}>10s$ for $s\ge22$, a contradiction. Sharing $u_p$ and $v_q$ across the pairs is essential to this count.

## 3. Consequence

With matching links the proof works with just 18 tags. At most four are excluded for one inequality, leaving $s\ge10$ after both. The sign thinning is unnecessary since a matching has degree one, so any orientation of the pairs works. The three cases give at most $s+s+2s=4s$ pairs, again less than $\binom{s}{2}$.

This supplies the positive disjunction of two equalities without any orientation in the graph. The trick
$$ H(a,x,t)\quad\land\quad(t=y\lor s=r) $$
expresses $H(a,x,y)\lor s=r$. The transition-chain construction of [§4](graph.md#4-realizing-the-heads) now applies with $H$ throughout, retaining only unordered legal triples. No test of order is needed in this gadget. The order is read by the greedy operation through the earlier-head comparison. Accordingly the original lower interpretation applies with $H$ as its primitive hypergraph relation and directed application recovered using order. The upper construction may use any chosen rule of adjacency on triples preserved by restriction. The partial-map version requires no change to the preloaded collections.

This obtains the same proposed upper and lower bounds by the original arguments. The positive gadget itself only supplies equality, disjunction and tests of $H$. Recovering the orientation of a genuine edge requires order, available in later gates of the greedy interpretation.
