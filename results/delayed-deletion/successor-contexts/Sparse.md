> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-successor-contexts, commit 4bffeea187e7, path jobs/2026-12-31-dd-successor-contexts/Sparse.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A last-row test with only one history in view

Use the definitions in [README.md](README.md). This is a refinement of the [last-set argument in `1A](../orbits-and-extraction/DD-paths.md). It allows different answers on different branches, and a mask produced on one branch never has to answer challenges from a sibling branch. There is no fixed operation on names in the first theorem.

## 1. The construction

Fix a board, a starter $h$, and a power $N=2^n\ge2$. Use classical tags $1,\ldots,N$ and write $\star$ for $\star_N$. Start with the history $[(1,h)]$. For each history with last entry $(i,a)$, do the following for each **strictly earlier** entry $(j,b)$ in it. At the root alone also use the root itself as the second entry.

* If $i\star j=N$, do nothing.
* Otherwise choose one DD answer $c$ to $a,b$ and extend this history by $(i\star j,c)$ on its own branch.

Keep the parent history. The construction is always finite, since a new tag strictly exceeds $i$, and the branch repeatedly choosing the root reaches $N-1$. Define
$$
B=\min\{a(0):\text{some history ends in }(N-1,a)\}.
$$
All occurrences of a tag may carry different masks.

**History theorem.** If $h^k(0)<B$, then $J_1^k(0)<n$, so the classical first-row period at level $n$ is at least $2^k$. The theorem applies to every choice of the answers above.

Thus it would suffice to force $B>h^k(0)$ for arbitrarily large $k$, allowing the starter, board, choices and level to vary. The converse follows by using the classical actions, for which $B=n$ because $J_{N-1}$ is empty. This is a finite reformulation of the remaining problem. No lower bound on the optimized $B$ for arbitrary DD witnesses follows just from the theorem.

## 2. Why the single last-row test works

Clip all masks at $B$ and use it as marker. This preserves the two DD equations by inflationarity and the definition of the first move. All last-row masks are now empty. In the proof, write $s$ for the clipped marker.

For tags define $i\cdot j$ to be the cyclic predecessor of $i\star(j+1)$, with successor also cyclic. The following identities are useful.
$$
(i\cdot j)\star t=i\star(j\star t),\qquad
i\cdot j=(i\star j)\cdot i,\qquad
i\cdot j\ge i\quad (i<N).
$$
For the first identity, the case $t=1$ is the definition. Induct by replacing $t$ by $t\star 1$ and applying left distributivity twice. For the second, the rows have the same action by left distributivity and are distinguished by their first entry. The inequality follows from strict increase above the row index in a nonidentity row. The first identity gives $J_{i\cdot j}=J_iJ_j$.

For every pair selected for consideration in a history, including the skipped pairs, prove both assertions below.

1. If $i\star j=N$ then $a(d(b))=s$. In this case $ab=a$ because $b$ fixes every input below $d(b)$.
2. There is an extension of the **same history**, possibly by zero steps, ending at $(i\cdot j,ab)$.

Induct in decreasing order of $i$ and, for fixed $i$, increasing order of $j$, universally over histories. For $w=i\star j<N$ extend by the chosen answer $(w,c)$. The old last entry is now a strict ancestor. Use assertion 2 for the pair $(w,i)$ to reach $(w\cdot i,ca)=(i\cdot j,ab)$.

If $w=N$ and $j=1$, then $i=N-1$, so the claim follows from clipping. If $w=N$ and $j>1$, the earlier $(j,b)$ arose from two entries $(t,x),(u,y)$ on the present branch with $u\le t<j$, $t\star u=j$ and $d(b)=x(d(y))$. Apply assertion 2 to $(i,t)$, obtaining a continuation ending in $(i\cdot t,ax)$. **The entry $(u,y)$ is still present on that branch.** Since
$$
(i\cdot t)\star u=i\star j=N,
$$
assertion 1 for this new pair gives $a(d(b))=(ax)(d(y))=s$. This appeal is earlier in the induction since $i\cdot t\ge i$ and $u<j$. In both zero cases $i\cdot j=N\cdot i=i$ and the current history itself proves assertion 2.

Starting at the root, apply assertion 2 repeatedly with the root as right argument. For each $t\ge1$ some history ends with a mask $h^t$ under a tag $i$ with $J_i=J_1^t$. If $J_1^k(0)=n$ then $i=N-1$ because $J_i(0)=v(i+1)$ for $i<N$. Its actual mask is empty, contradicting $h^k(0)<B$ before clipping. This proves the theorem.

Equivalently one can require all the skipped zero tests on the original board. The proof shows that for any fixed tree of choices their minimum, $\min a(d(b))$ over skipped pairs, is **exactly** $B$. The reverse inequality uses the challenge from the root at every occurrence of tag $N-1$.

## 3. A smaller set of one-way tests suffices

Here is a connection to the [one-way contraction criterion](README.md). Return to an algebra with a selected answer for each pair of names, in which terminals act as left identities. We can now take $N$ to be a specified power of two and assume only $g_N\in E$, with no minimality hypothesis.

Allow the right argument to be the current term itself as well as earlier entries for this part. Build a finite set of terms from $g$ as follows. From $x$ extend to $x*y$ for any $y$ obtained by taking zero or more left children of $x$, provided $[x*y]_N<N$. Call such an $x$ live. Write $y\preceq x$ for the left-child relation just described, including equality, and $y\prec x$ for its strict version. All these terms have strictly increasing classical tags along the construction, hence depth less than $N$.

For each live $x$ and each $v\preceq u\prec x$ use **just the offset**
$$
j=N-[x*(u*v)]_N .
$$
Assume
$$
P_j((x*u)*(x*v))\ \Longrightarrow\ P_j(x*(u*v)). \tag{A}
$$
There is no restriction on the tags of the auxiliary products inside (A). No other contractions are assumed.

**Claim.** These hypotheses imply $B=s$ in the history theorem for the choices induced by the algebra.

Call a live $x$ with tag $i$ certified if $P_{N-i}(x)$. For every certified $x$ we prove
$$
P_{N-[x*y]_N}(x*y)
$$
whenever $y\preceq x$ or $y=u*v$ with $v\preceq u\prec x$. Descend on $i$ and, within that induction, induct on the size of $y$. For $y=g$ this is certification itself. Every composite $y$ in the indicated domain is of the form $u*v$ just specified, by construction even when $y=x$.

Apply the inner induction to $x*u$ and $x*v$. If $[x*u]_N=N$, its value is terminal, so $(x*u)*(x*v)$ has the required test by the one for $x*v$. Otherwise $x*u$ is live and certified, with larger tag. The right argument $x*v$ qualifies for the outer induction since $v\preceq x\prec x*u$. Hence $(x*u)*(x*v)$ has the required test in this case too. Classical left distributivity gives exactly the offset $j$ in (A). Contract to finish the induction.

The root is certified by $g_N\in E$. Thus every live term is certified, by induction on its construction. For a term of tag $N-1$ this says its successor is terminal, precisely that its mask has first entry $s$. Restrict to the histories of Section 1 to conclude.

The history theorem requires no coherence across different terms. Condition (A) is an alternative route to the last-row property when one does have a term evaluation. Neither argument proves the needed last-row lower bound from DD.

## 4. What the finite examples distinguish

At width nine the 116-mask board in [Checks.md](Checks.md) admits all the history choices at level 5, even with the same mask for each tag and all self-challenges included. At level 4 it passes all zero tests along the particular history always extending against the root, while the history theorem excludes success on all branches since $h^3(0)<9$ and $J_1^3(0)=4$ at that level. Thus checking only that one history loses information. The failure of a single assignment per tag at levels 6–9 leaves open what can be achieved by branching choices there.
