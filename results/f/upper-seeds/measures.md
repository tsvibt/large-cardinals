> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-upper-seeds/measures.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# One old representative above a family indexed by every subset of the open rank

Use [Chains][C], including the well-founded Mitchell order $p\triangleleft q$ and the representation
$$
 A_F(q)=\{X\subseteq a:\{\xi<a:X\cap\xi\in F(\xi)\}\in q\}.
$$
This operation is defined when $F(\xi)$ is a normal measure on $\xi$ for $q$-almost every $\xi$. All normal measures are nonprincipal. Let $a$ be supercompact and fix the old family $B_a$ of [the setup][O]. Write $S_t=\mathcal P(V_t)$ and $s(t)$ for the first inaccessible $u>t$ with $V_t\prec V_u$ when it exists.

Fix an old list $\vec X=(X_j:j<a)$ of subsets of $a$. Take **any** normal measure $\lambda$ on $a$ projecting from supercompactness at $|V_{s(a)+\omega}|$ and write $P=\{j<a:X_j\in\lambda\}$. The list can be the one in [Decisions][D], so $P$ codes $B_\lambda$. All the old constructions below are uniform in $\lambda$, even though $P$ may be new.

## 1. A family of tests of size up to $2^a$

A local table $G$ assigns to each $\xi<a$ a function $G_\xi:S_\xi\to V_a$. Suppose the tagged code is old. For arbitrary $x\in S_a$ put
$$
                    G[x](\xi)=G_\xi(x\cap V_\xi).
$$
A second old table $L$ with values zero and one gives the sets
$$
                 Z[x]=\{\xi<a:L_\xi(x\cap V_\xi)=1\}.
$$
Each section of either table at an old $x$ has an old code. There is no oldness requirement on the indices considered below.

**Proposition.** There is an old code of $F:a\to V_a$ such that $m=A_F(\lambda)$ is defined, projects from supercompactness at all heights in $[a,s(a))$, and has the following properties.

* It agrees with $\lambda$ on all $X_j$ and on all $Z[x]$ simultaneously.
* For **every** $x\in S_a$ such that $A_{G[x]}(\lambda)$ is defined, $A_{G[x]}(m)$ is defined and
  $$
                             A_{G[x]}(m)=A_{G[x]}(\lambda).
  $$

In particular $m$ is strictly above all these predecessors and strictly below $\lambda$. The conclusion also holds for at most $a$ tables given by one old code, by carrying the table index $j<\xi$ at stage $\xi$.

**Proof.** At an inaccessible $\xi<a$ with $s(\xi)<a$ require a local normal measure $n$ on $\xi$ to project to all the specified heights below $s(\xi)$ and to satisfy
$$
       X_j\cap\xi\in n\iff \xi\in X_j\quad(j<\xi).
$$
For each $y\in S_\xi$ form the earlier section $G^\xi[y]$ of length $\xi$ using $G_\eta(y\cap V_\eta)$ at $\eta<\xi$. Define $Z^\xi[y]$ by the analogous rule. Impose
$$
  Z^\xi[y]\in n\iff L_\xi(y)=1,\qquad
  A_{G^\xi[y]}(n)=G_\xi(y)\quad
                     \text{if }G_\xi(y)\text{ is a normal measure on }\xi,
$$
including definedness in the second requirement. Use the first successful $n$ under an old well-order of $V_a$ for $F(\xi)$, with empty defaults. This is an old construction by higher definability.

Take a supercompactness ultrapower $j:V\to N$ with the given closure projecting to $\lambda$. In the moved construction at $a$ **every** $y\in S_a^N=S_a$ equals $j(y)\cap V_a$. Hence the earlier section at this index is exactly $G[y]$, and the current value is
$$
                  j(G)_a(y)=j(G[y])(a).
$$
The earlier values are fixed since they lie in $V_a$. If the current value is normal on $a$, projection shows that $G[y](\xi)$ is normal on $\xi$ almost everywhere for $\lambda$. Testing each $U\subseteq a$ at $j(U)\cap a=U$ shows that the current value equals $A_{G[y]}(\lambda)$. Conversely definedness of this last operation implies normality of the current value. The bit test at $y$ is exactly $Z[y]\in\lambda$. These are pointwise identities for all $y$ in the actual set $S_a$. They cover even indices which were never in the old family.

Now $\lambda$ belongs to $N$, and $N$ correctly computes the projection requirements below $s(a)$ by closure. Thus $\lambda$ itself is a candidate at stage $a$. The first successful choice $j(F)(a)$ is $A_F(\lambda)$ by the same projection calculation and has all the required properties. $\square$

## 2. Arbitrary well-founded comparisons on the indices

Fix a first-order definition over $V_{s(a)}$ from $a,P$ and finitely many old predicates, giving a set $I\subseteq S_a$ and a well-founded relation $\prec$ on $I$. No well-order of $I$ is required. There is a **single old local table** $K$ such that for $x\in I$,
$$
  m_x=A_{K[x]}(\lambda)\quad\text{is defined},\qquad
             A_{K[y]}(m_x)=m_y\qquad(y\prec x).
$$
Every $m_x$ has the same projection and agreement conclusions as $m$ in §1, including the two optional tables $G,L$. In particular each comparison is strict in the Mitchell order. Old $x$ give old representatives.

At the local stage $\xi$ of §1 evaluate the defining formula in $V_{s(\xi)}$ using
$$
       P^\xi=\{j<\xi:\xi\in X_j\}
$$
and the old predicate parameters restricted to $V_\xi$. Skip the stage if the resulting data fail to give a well-founded relation on a subset of $S_\xi$. At a successful stage use well-founded recursion on that relation. For each local index $x$ impose all the candidate requirements of §1 and, for each local predecessor $y$, require that $K_\xi(y)$ be a normal measure on $\xi$ and that
$$
                  A_{K^\xi[y]}(n)=K_\xi(y)
$$
be defined. The earlier section $K^\xi[y]$ is already available from the earlier stages, and the right side from the inner recursion. Choose the first successful measure as before and use empty defaults on failures and for unused indices. All these operations, including the checks of satisfaction in smaller ranks, define an old tagged table.

In the moved construction at $a$ the intended relation is recovered, since the local predicate is $P$ and $j(d)\cap V_a=d$ for every old predicate parameter $d$. The rank and the full set $S_a$ are correct there. Induct on $\prec$ at this one stage. For each earlier success $y$, the calculation of §1 gives
$$
             j(K)_a(y)=j(K[y])(a)=A_{K[y]}(\lambda).
$$
Thus $\lambda$ is still a candidate at every index. This proves the theorem.

One can append a **common strict upper bound with an old representative** even if all of $S_a$ was used for indices. Apply §1 to the completed table $K$, using it as $G$. Include any original tables as additional requirements. The resulting measure $m_*$ is strictly below $\lambda$ and
$$
                         A_{K[x]}(m_*)=m_x\qquad(x\in I).
$$
Alternatively one may use finite tags on the indices to add a last point within the recursion.

For example, compare all codes of well-orders of subsets of $V_a$ by strict order type. The available types are exactly the ordinals below $a^+$. Choosing one code of each type externally gives a chain of length $a^+$ below one old-represented $m_*$. Its representatives need not be old throughout. The same comparison applies to finite tuples of codes by lexicographic order.

## 3. The rank seen using only old representatives

Use the relation $R$ from [Chains §4][C] on measures giving the fixed answer $P$, so that $p\mathrel R q$ means $p=A_F(q)$ for an old representative $F$. Let
$$
   \beta=\sup\{\operatorname{otp}(u):u\in B_a
            \text{ codes a well-order of a subset of }V_a\}.
$$
The old order types form an initial segment with no last member. Restricting an old order at any element uses a parameter in $V_a$, and appending a point is an old definable operation. Hence the old types are exactly the ordinals below $\beta$.

In §2 compare finite **nonempty** tuples of well-order codes first by length and then lexicographically by their order types, the first coordinate most significant. Finite tagging preserves oldness and allows each index to be a subset of $V_a$. Restrict attention to old indices. There is one such tuple for each tuple of ordinals below $\beta$. Selecting one per tuple gives an $R$-chain of order type
$$
                        \sum_{0<n<\omega}\beta^n=\beta^\omega .
$$
The chain itself is chosen externally. Each predecessor comparison is witnessed by the old representative of the earlier tuple. The last point $m_*$ and the step to $\lambda$ therefore give
$$
                \beta^\omega\le \operatorname{rank}_R(m_*)
                        <\operatorname{rank}_R(\lambda)<a^+ .
$$
The last inequality is the size argument of [Chains §4][C]. More generally the rank of $m_*$ is at least the rank of the relation of §2 restricted to its old indices, by well-founded induction.

## 4. What one old table cannot predict

For the old $F$ in §1 form the old set $X_F$ by the recursion
$$
                    \xi\in X_F\iff X_F\cap\xi\notin F(\xi).
$$
Then $X_F\in m$ iff $X_F\notin\lambda$. Thus no output $Z[x]$, even for an external $x$, agrees with $X_F$ modulo the common null ideal of the normal measures projecting to every height below $s(a)$. Indeed both $m$ and $\lambda$ are in this class, agree on $Z[x]$, and disagree on $X_F$. Also no $G[x]$ represents $m$ below $\lambda$, since §1 would give $A_{G[x]}(m)=m$.

For the specific choices of [One row][R], the set of correct guesses $S(Q)=\{\xi\text{ eligible}:D_\xi=Q\cap V_\xi\}$ is itself an output of such an old bit table, with $Q$ arbitrary. One can use all these tests simultaneously. For the answer $Q=B_\lambda$ the construction keeps $S(Q)$ large throughout all the chains. The omitted test $X_F$ need not be a set of correct guesses. This argument has not produced an old unbounded subset of $S(Q)$.

[C]: ../comparison-codes/chains.md
[D]: ../lift-barriers/decisions.md
[R]: ../comparison-codes/rows.md
[O]: ../rank-and-extensions/factor.md
