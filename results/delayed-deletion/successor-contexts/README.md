> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-successor-contexts, commit 4bffeea187e7, path jobs/2026-12-31-dd-successor-contexts/README.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# How much of a left-edge rewrite is needed for DD to imply LT?

31 December 2026 · Research note · Paper proofs and finite checks

**Status.** I did not prove DD implies LT. I obtained a smaller sufficient condition, its converse, and a sharp unconditional calculation of the first four steps of that condition. The fifth step reveals a necessary split in the successor operation. With three surviving passes in normalized coordinates, the fifth step just for generator triples and a return together require **two names for the same mask with different successor masks**. [The split theorem](Split.md) gives the proof. Conversely, if any return path exists on a normalized board closed under cuts, this single extra name suffices to keep a shortest return and pass the fifth test for all generator triples. The sixth test forces a second split. [The history theorem](Sparse.md) gives a separate reduction testing just the last nonzero row of a branching construction.

## The comparison

A width-$s$ mask lists the positions of its ones in increasing order from index zero and returns $s$ on all missing inputs, including $s$. Write $d(a)$ for the first moved input, with default $s$. Use juxtaposition of masks for composition. A complete family provides an answer $c$ for each ordered pair $a,b$ satisfying
$$
ca=ab,\qquad d(c)=a(d(b)).
$$
DD asks for arbitrarily large $k$ with a finite complete family containing $h$ with $d(h)=0$ and $h^k(0)<s$. LT asks whether the periods of row 1 of the classical Laver tables are unbounded. The comparison theory here is PA.

A **choice of answers** below may use names. Formally take a finite set $A$, a binary operation $*$, a generator $g$ and a map $\pi$ to masks of the same width such that $\pi(x*y)$ answers $\pi(x),\pi(y)$ and $\pi(g)=h$. A board with one answer selected for each pair supplies this immediately. Allowing extra names is important in the reverse direction.

Write $E=\{x:\pi(x)=\mathrm{id}\}$ and call these elements terminal. We may arrange that each terminal element acts as a left identity on names, since the required answer has precisely the right operand's mask. We use this convention in the sufficient condition. In fact it suffices that left multiplication by a terminal element preserve every positive terminal test below. Write
$$
Sx=x*g,\qquad g_1=g,\qquad g_{i+1}=Sg_i,\qquad
P_j(x)\ \Longleftrightarrow\ S^j x\in E.
$$
Thus $S$ appends a single leaf on the right. Superscripts on $S$ denote iteration. For triples use
$$
L=x*(y*z),\qquad D=(x*y)*(x*z).
$$

### Recognition theorem

Suppose the left combs $g_i$ reach $E$, first at $m$. Assume, for all triples, that
$$
\boxed{\quad P_j(D)\ \Longrightarrow\ P_j(L)\qquad(0\le j\le m-2).\quad} \tag{C}
$$

Then $m=2^n$ and the classical table of size $m$ has first-row period at least $2^k$ if $h^k(0)<s$.

So it suffices to obtain, for unbounded survival, a return of the left comb and this **one-way terminal test**. Neither arbitrary right siblings after the rewrite nor equality of the two resulting colors is assumed. Nor is the return time specified in advance. At a power of two $m$ only the test on occurrences used in the product induction below is needed. For example, for $m\ge4$ the maximum needed offset in that induction is $m-2$.

Conversely the classical tables with their usual actions supply the two conditions under LT. The unbounded version of the criterion is therefore equivalent to LT over PA. The theorem does not establish either missing uniform assertion for arbitrary DD boards. Even the first return can fail for arbitrary choices, as shown by an eight-cycle in [Checks.md](Checks.md). See [the DD calculation](First-tests.md) for the part that is automatic, including the exact obstruction at offset five.

## Proof

### Classical table notation

Use tags $1,\ldots,N$ with $N=2^n$ representing zero, product $\star_N$, and $[t]_N$ the evaluation of a binary term at tag 1. Row $N$ is the identity. For $i<N$,
$$
i\star_N 1=i+1,\qquad i\star_N j>i.
$$
The table is left-distributive. Reduction modulo a smaller power of two is a homomorphism. Row periods are powers of two and a nonidentity row has period dividing $N/2$. Zeros in a row occur at the multiples of its period. These finite facts are in [Dougherty and Jech, Section 3](https://arxiv.org/pdf/math/9209202#page=9). All tag products below are in genuine power-of-two tables, even while the actual return time is still unknown.

Write $v(i)$ for the two-adic valuation capped at $n$. Row $i$ induces a mask $J_i$ on $0,\ldots,n$ by $J_i(v(j))=v(i\star_N j)$. To see well-definedness, test divisibility of the output by each $2^r$ by projection. The row period at level $r$ divides the input exactly in the zero case, so the answer depends only on $v(j)$. As each projected period stays the same or doubles at the next level, consecutive visible inputs of $J_i$ have strictly increasing outputs. The first move is $v(i)$, by projecting at level $v(j)+1$ and distinguishing the identity row there. Left distributivity gives $J_{i\star_N j}J_i=J_iJ_j$. In particular row 1 has period $2^{\ell}$ where $\ell$ is the number of visible outputs of $J_1$.

In the selected DD algebra write $\langle t\rangle$ for evaluation at $g$. Below $t$ in a terminal test denotes this evaluation.

### The key induction on a final block

Let $N=2R$ be any power of two at least 2. Assume (C) at offsets $0,\ldots,N-2$. Call a term $x$ admissible at $i$ if
$$
[x]_R=i\bmod R,\qquad P_{N-i}(x),\qquad 1\le i<N ,
$$
where residue zero is written $R$. For $R=1$ the residue condition is automatic. This is just a pair of numerical tests. It allows multiple admissible indices and says nothing about earlier hits.

**Lemma.** If $x$ is admissible at $i$, then for every term $y$,
$$
P_{N-w}(x*y),\qquad w=i\star_N [y]_N. \tag{1}
$$
Moreover $[x*y]_R=w\bmod R$. Hence the product is admissible at $w$ if $w<N$, and terminal otherwise.

**Proof.** The residue statement follows from projection, independently of the terminal calculation. Descend on $i$, and within a row induct on the syntax of $y$. The induction on $i$ is uniform in the left term. For $y=g$, $w=i+1$ and appending one leaf gives the test by definition.

For $y=u*v$ let $a=i\star_N[u]_N$ and $b=i\star_N[v]_N$. The induction for the two smaller trees gives the assertions about $x*u,x*v$. Left distributivity in the classical table gives $w=a\star_N b$. If $a=N$, the left operand $x*u$ is terminal, hence $(x*u)*(x*v)$ has the required test by the one for $x*v$. Otherwise $a>i$, so the already proved row $a$ applies to $x*u$ with right argument $x*v$. Its output tag is $a\star_N[x*v]_N=a\star_N b$, since $[x*v]_R=b\bmod R$ and the period of row $a$ divides $R$. Thus in either case $P_{N-w}((x*u)*(x*v))$ holds. Now contract by (C) at exactly that offset. Since $w>i$, it is at most $N-2$. This proves (1).

The useful feature of the proof is the lower-level residue. The right argument of the recursive call can be an arbitrary tree, not a chosen representative of a row. This avoids substituting a same-colored term into a left argument.

### Why the first return must be a power of two

All $g_i$ of odd index have first move 0, and all of even index have positive first move. Indeed $d(\pi(Sx))=\pi(x)(0)$, which is zero exactly when $d(\pi(x))>0$. Thus $m$ is even.

If it is not a power of two, take $R=2^{v_2(m)}$, $N=2R$, and $b=m-N$. Then $b$ is an odd multiple of $R$ and $b\ge2$. For $t\ge1$ write $u_t$ for the representative of $t\bmod N$ in $1,\ldots,N$. I claim
$$
P_{N-u_t}(g_b*g_t). \tag{2}
$$
For $t=1$ this uses $g_b*g=g_{b+1}$ and the return at $m$. For every $t$, $[g_b*g_t]_R=u_t\bmod R$ since $g_b$ evaluates to the identity row modulo $R$. If $u_t<N$, apply (1) to $g_b*g_t$ and the right argument $g_{b+1}$. The latter has residue 1 modulo $R$, so the output tag is $u_t+1$. If $u_t=N$, the left factor is terminal and $g_{b+1}$ has the required test for tag 1. In both cases contract
$$
(g_b*g_t)*(g_b*g)\quad\longmapsto\quad g_b*(g_t*g).
$$
This proves (2). The extra offset $N-1$ used at a restart is allowed because $m\ge N+2$.

Now put $i=b-1$. Since $u_b=R$, (2) gives $P_R(g_b*g_b)$. Contracting once gives $P_R(g_i*g_2)$. This last term has residue zero modulo $R$: $g_i$ has tag $R-1$ there and the period of row $R-1$ is 1. Thus it is admissible at $R$. Apply (1) with right argument $g_b$. Row $R$ at level $N$ has period dividing $R$ and $b$ is a multiple of $R$, so $(g_i*g_2)*g_b$ is terminal. Contract once more to get $g_i*g_3\in E$.

But $g_3$ and $g$ both have first move zero. Thus $g_i*g_3$ has the same first move as $g_i*g=g_b$. The latter is nonterminal since $b<m$. This contradiction proves the claim.

More locally, a first return $m$ which is not a power of two forces a failed contraction at some offset at most $2^{1+v_2(m)}-1$, even if $m$ is much larger. This uses a translated final block, as in [the earlier reset calculation](../orbits-and-extraction/DD-paths.md), with only one-way tests in place of exact product degrees.

### Extracting the period

Apply (1) with $N=m$ and $x=g$, admissible at 1. In fact every term $t$ of classical tag $u$ satisfies $P_{N-u}(t)$. Induct on its syntax. The generator is the first return assertion. At a product use (1) if the left tag is below $N$, since the left operand has the required test and residue by induction and projection. Otherwise the terminal left operand acts as identity. In particular
$$
[t]_N=N\quad\Longrightarrow\quad\langle t\rangle\in E. \tag{3}
$$

For $r_0=g,\ r_{i+1}=g*r_i$ we have $d(\pi(\langle r_i\rangle))=h^i(0)$. Thus $r_k$ is nonterminal if the starter survives $k$ passes. By (3) its classical tag is nonzero, so $J_1^k(0)<n$. There are at least $k$ visible inputs in row 1's mask, giving the claimed period bound.

Conversely LT supplies arbitrarily many classical passes. Once a comb has ordinary valuation $r$, that valuation persists at higher levels, and choosing the first-row period greater than $2^r$ keeps the next comb ordinary. Taking the classical tags as names gives a first return at $N$, the terminal left identity, and equality in every distributive test.

All inductions use finite objects or first-order induction on coded terms and numbers. No compatible infinite family of choices is obtained by compactness. This is a paper argument over PA, not a Lean formalization.

## A constraint on using the criterion

In a single coherent evaluation, (3) already forces classical actions on the represented first moves. If $v([u]_N)\le v([v]_N)$ but the first move of $u$ is strictly greater than that of $v$, repeatedly prefix $v$ by $u$. Its ordinary first move stays fixed, while the classical valuation rises to $n$. This violates (3). Thus first moves are a monotone function $\phi$ of classical valuations, with $\phi(n)=s$. Equal values at different levels below saturation are impossible: an element of the higher level would both fix and move the shared point. The action equation on these marks follows by taking the first move of a product. This is the same rigidity phenomenon as in [the earlier labeling argument](../laver-reversal-attempts/dd-versus-laver-tables.md).

Consequently the apparently weak test is strong globally. Demanding it for all terms without changing the original board runs into the known width-nine obstruction. [First-tests.md](First-tests.md) shows that the first several offsets have direct DD proofs. [Sparse.md](Sparse.md) isolates a version needing far fewer tests and no global assignments. [Checks.md](Checks.md) describes reproduction.
