> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/spectrum.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Full arrays from distinct critical points at one fixed pair

28 December 2026 · Paper proof · [Variable prefixes][V] · [Single maps][S]

## 1. Statement

Work in ZFC. All ranks are full in the model doing the calculation. A map for an inaccessible triple $p<b<c$ is an elementary
$$
 u:V_r\longrightarrow V_s,\qquad b<r<c<s,\qquad
 V_r,V_s\models\mathrm{ZFC},\qquad
 \operatorname{crit}(u)=p,\quad u(p)=b,\quad u(b)=c.
$$
Write $D^-(p,b,c)$ if, for each $t<b$, some such map has $u(t)<r$. Write $P_w(p,b,c)$ for the existence of a family of maps for the triple with sources cofinal in $c$ and one common value at $w<b$, and $P(p,b,c)$ for $\forall w<b\ P_w(p,b,c)$. Use $P(p,b,c;d)$ to impose $s<d$ on the maps.

For fixed inaccessible $b<c$, let $A(n;b,c)$ be the assertion [V §2][V] with **the final two marks fixed**. Thus there are $n\ge2$ increasing inaccessible marks ending in $b,c$, with $P$ for every triple and target heights strictly below the next mark after its endpoint whenever there is one.

Let $K(b,c)=\{p<b:D^-(p,b,c)\}$. For $p\in K(b,c)$ put
$$
 \begin{aligned}
 m(p,t;b,c)&=\min\{s:\exists u:V_r\longrightarrow V_s
       \text{ a map for }(p,b,c),\ V_r\prec V_c,\ u(t)<r\},\\
 C(p;b,c)&=\sup_{t<b}m(p,t;b,c),\\
 \mathcal C(b,c)&=\{C(p;b,c):p<b,\ D^-(p,b,c)\}.
 \end{aligned}                                                       \tag{1}
$$
The minima exist by §2. All these are set-theoretic definitions using satisfaction for sets. The spectrum $\mathcal C(b,c)$ counts distinct values, with no multiplicity for different critical points.

**Theorem.** For every pair of inaccessible $b<c$ and every finite $n\ge2$,
$$
                  A(n;b,c)\quad\Longleftrightarrow\quad
                  |K(b,c)|\ge n-2\quad\Longleftrightarrow\quad |\mathcal C(b,c)|\ge n-2.\tag{2}
$$
Only **distinct critical points at the same two images** are needed. No agreement is imposed between the maps at different critical points. The height function $p\mapsto C(p;b,c)$ is injective. In fact a given increasing list of critical points from $K(b,c)$ works as the entire earlier part of the array exactly when their $C$ values are strictly increasing.

In particular $A(n)$ is equivalent to **some** inaccessible pair with at least $n-2$ distinct critical points. For $\forall n\ A(n)$ the pair may depend on $n$. A fixed pair with an infinite spectrum is sufficient for that scheme, and (2) alone makes no assertion that such a common pair can be found from the scheme. Combining (2) with [V, Theorem 2][V] gives F when the finite cardinalities are unbounded. This characterizes the sufficient rank hypotheses, without claiming necessity for the finite algebras.

## 2. Four facts on the rank maps

### 2.1. Cuts and the equivalence $D^-\leftrightarrow P$

The following argument is the cut and failure-bound method of [S §4.1][S], applied separately at each input. Fix $D^-(p,b,c)$ and any threshold below $b$. Take $p<t_0<t_1<b$ above that threshold with $V_{t_i}\prec V_b$. Such heights are cofinal by closing under witness-rank bounds in the inaccessible $V_b$. Choose a map $j$ with $j(t_1)<r_j$. Let
$$
 R_i=j(t_i),\qquad D_i=j(R_i),\qquad U=j|V_{R_1}.
$$
Then $b<R_0<R_1<r_j<c<D_0<D_1$, $V_{R_i}\prec V_c$, and $U:V_{R_1}\to V_{D_1}$ is elementary. All four ranks satisfy ZFC by elementarity and relativization. Thus $U$ qualifies in (1) for every $t<t_1$. This proves existence of the minima.

In $V_c$ choose $g:b\to b$ as follows. For any inaccessible $q<p$ and $w<p$ for which $P_w(q,p,b)$ fails there, and any map $v$ for that triple there, require
$$
                          r_v<g(v(w)).
$$
For each candidate image value, sources of maps for a failing pair at that image are bounded in $b$, since otherwise Collection would give the family. There are at most $p$ pairs and $b$ is regular. The bound therefore exists. Choose the cuts above so that $t_0>g(w)$ for the particular $w<b$ now requested at $(p,b,c)$. The assertion about $g$ holds in $V_{R_1}\prec V_c$ and transfers by $U$. If $P_w(p,b,c)$ fails in $V_{D_1}$, apply the transferred assertion to $H=j|V_{R_0}$, whose graph is in $V_{D_1}$ since $D_0<D_1$. It gives
$$
                  R_0<U(g)(H(w))=j(g(w))<R_0 .
$$
Consequently $P_w(p,b,c)$ holds in $V_{D_1}$ and hence externally. This proves $P$ by varying $w$. Conversely choose the source above the witness family's fixed image of $t$ to obtain $D^-$. The equivalence is uniform and applies internally to full ZFC ranks. For inaccessible $d>c$, $P(p,b,c;d)$ is equivalent to $V_d\models D^-(p,b,c)$, since all maps with target height below $d$ are in $V_d$ and witnesses can be collected there.

### 2.2. What a target rank sees

Let $V_s$ be a full ZFC rank with $s>c$. Then
$$
 V_s\models D^-(q,b,c)
 \quad\Longleftrightarrow\quad
 D^-(q,b,c)\text{ holds externally and }C(q;b,c)<s.                   \tag{3}
$$
In the forward direction apply the cut lemma internally. Each internal minimum equals its external counterpart. Any smaller witness would have target height below $s$, so its graph would lie in $V_s$ and all tests, including $V_r\prec V_c$, are absolute there. Replacement in $V_s$ puts the supremum strictly below $s$, and it agrees with the external supremum. In the reverse direction every minimum in (1) is below $s$, and the witnessing graph lies in $V_s$. Thus
$$
                        \mathcal C^{V_s}(b,c)=\mathcal C(b,c)\cap s.   \tag{4}
$$
The strict inequality in (3) holds even for a singular ZFC height $s$.

### 2.3. Separating the heights

Fix $p\in K(b,c)$. The minimum $m(p,t;b,c)$ is nondecreasing in $t$ and never reaches $C(p;b,c)$. Indeed, given $t<b$, choose $q>\max(t,p)$ with $V_q\prec V_b$ and $q<b$. Let $u:V_r\to V_s$ realize the minimum at $q$. Since $u(q)<r$, restrict $u$ to
$$
                     V_{u(q)}\longrightarrow V_{u(u(q))}.
$$
The source is elementary in $V_c$ by transfer of $V_q\prec V_b$. This qualifies at $t$ with target strictly below $s$. In particular $C(p;b,c)$ has cofinality $b$ by regularity of $b$. The rank at this height cannot satisfy ZFC, since it contains witnesses for every $t$ and would contradict (3).

Now take $p<q$ in $K(b,c)$. Write $C_p=C(p;b,c)$ and $C_q=C(q;b,c)$. We claim
$$
 C_p\le C_q\quad\Longrightarrow\quad
 V_c\models D^-(p,q,b)\quad\Longrightarrow\quad
 C_p<m(q,0;b,c)\le C_q.                                               \tag{5}
$$
Suppose $C_p\le C_q$. There is a qualifying map $u:V_r\to V_s$ at $q$ with $s>m(p,q;b,c)$, since this last minimum is strictly below $C_p$. Thus $V_s$ sees a map for $(p,b,c)$ reaching past its value at $q$. In particular for **each** $t<q$ it sees such a map reaching past its value at $t$. Transfer this last assertion back, one $t$ at a time. The parameters $p,t$ are fixed, while $q,b$ go to $b,c$. We get the required witnesses for $(p,q,b)$ inside $V_r$ and hence inside $V_c$. We did not transfer a statement with $q$ as a fixed parameter.

Conversely, if $V_c\models D^-(p,q,b)$, take a map $u:V_r\to V_s$ realizing $m(q,0;b,c)$. By $V_r\prec V_c$ its source sees $D^-(p,q,b)$. Thus $V_s$ sees $D^-(p,b,c)$, giving the strict inequality by (3). This proves (5). In particular equal values are impossible, and $|K(b,c)|=|\mathcal C(b,c)|$.

### 2.4. Raising only the last point

Suppose $D^-(p,b,c)$. For any finite list of pairs $i<j\le p$ with
$$
                         V_c\models D^-(i,j,b)                       \tag{6}
$$
we have $D^-(i,j,c)$ externally. The case $j=p$ matters because a map of critical point $p$ would move that parameter.

To obtain a higher critical point, use §2.1 with $w=0$, so that $V_{D_1}\models P_0(p,b,c)$. Let $X=\{q<p:V_{R_1}\models P_0(q,p,b)\}$. By elementarity $p\in U(X)$. The set $X$ is unbounded in $p$, since otherwise its image would be bounded strictly below $p$. Hence $U(X)$ is unbounded in $b$. Take $p<t<b$ in $U(X)$. We get a family for $(t,b,c)$ with sources cofinal in $c$ and target heights below $D_1$.

For every instance of (6), Collection in $V_c$ gives a set of maps witnessing the assertion for all inputs. Choose $k$ from this last family with source above the ranks of all those sets and the parameters. Its source rank sees (6), since it contains the witnesses and all tests on the individual witnesses are absolute. Apply $k$, which fixes every $i,j$ in the list and sends $b$ to $c$. Its full target rank therefore sees $D^-(i,j,c)$. Existing witnesses give the same assertion externally.

## 3. Proof of the characterization

**Forward.** Take any two marks $i<j<b$ in the array. Each gives $D^-$ at $(i,b,c)$ or $(j,b,c)$ by §2.1. We also have $V_c\models D^-(i,j,b)$ since the maps there are bounded by the next mark $c$. Let $u:V_r\to V_s$ realize $m(j,0;b,c)$. The condition $V_r\prec V_c$ ensures that $V_r$ sees $D^-(i,j,b)$ even when the original witnesses did not fit in $V_r$. Transfer this assertion by $u$, which fixes $i$ and sends $j,b$ to $b,c$. Apply (3) to get
$$
                   C(i;b,c)<m(j,0;b,c)\le C(j;b,c).
$$
Thus the $n-2$ earlier marks give distinct heights.

**Reverse.** Induct on $n$. The case $n=2$ is empty. For $n\ge3$ choose $n-2$ distinct heights and let $C(p;b,c)$ be the greatest of the chosen values. Choose a map $u:V_r\to V_s$ qualifying in (1) at $p$ with target height above the other chosen values. This is possible by the supremum definition, and for $n=3$ any qualifying map works. By (4),
$$
                           V_s\models |\mathcal C(b,c)|\ge n-3.
$$
Transfer the **existential assertion** of $n-3$ distinct values back by $u$, then use $V_r\prec V_c$. This yields
$$
                           V_c\models |\mathcal C(p,b)|\ge n-3.
$$
We do not pull back the original smaller critical points individually. They need not belong to the range of $u$.

By induction inside $V_c$ there is an array $A(n-1;p,b)$ there. Append $c$.

* All earlier triples still work, with the previously terminal triples now having their target heights below $c$. This follows from fullness and the internal witnesses.
* The pair $(p,b)$ at $c$ has $D^-$ by choice of $p$.
* If $i<p$ is an earlier mark, $V_c\models D^-(i,p,b)$. Use $V_r\prec V_c$ and $u$ to obtain $V_s\models D^-(i,b,c)$ and thus the same externally.
* Every pair $i<j\le p$ in the earlier list satisfies (6), so §2.4 gives $D^-(i,j,c)$.

Convert the new terminal assertions to $P$ by §2.1. This completes the induction. For a single internal induction in ZFC, take the induction statement to include its relativizations to all full ZFC ranks, using set satisfaction. In the relativized step the smaller rank $V_c$ is among those covered by the preceding induction hypothesis. Thus no appeal to reflection for ZFC within itself is needed.

**Keeping a specified list.** Suppose $p_0<\cdots<p_{n-3}$ in $K(b,c)$ have strictly increasing heights. In the reverse induction take $p=p_{n-3}$. Now each earlier $p_i$ is fixed by $u$, and the chosen $V_s$ computes all the earlier heights correctly by (3). Transfer the assertion that these particular points have strictly increasing heights, then apply the specified-list induction hypothesis inside $V_c$. This gives exactly the requested earlier list in the construction. Necessity was proved in the forward direction.

If $K(b,c)$ is infinite, it has a strictly increasing $\omega$-sequence on which the heights also increase. Apply infinite Ramsey to the pairwise comparison of the distinct heights and exclude an infinite descending sequence of ordinals. Every finite subsequence followed by $b,c$ therefore gives an array. This does not identify the finite algebras on different subsequences.

**When the critical points can be kept.** In fact if $K(b,c)$ is bounded in $b$, *every* increasing sublist works. For suppose $p<q$ but $C_q<C_p$. Choose a qualifying $u:V_r\to V_s$ at $p$ with $s>C_q$. Then $q\in K^{V_s}(b,c)=u(K^{V_r}(p,b))$. A bounded subset of $p$ would be fixed, so $K^{V_r}(p,b)$ is unbounded in $p$. Thus $K^{V_s}(b,c)$ is unbounded in $b$, and $K(b,c)$ contains it. Also $V_r\prec V_c$ gives unboundedly many points at $(p,b)$ inside $V_c$. In particular that rank satisfies the uniform array theory. This handles an inversion of the heights without having to thin the list.

## 4. Promoting one test to a full family

There is a useful single-map version of the comparison. It needs no assumption of $D^-$ at the outset.

Fix **one** map $u:V_r\to V_s$ for $(q,b,c)$. For each inaccessible $p<q$, the following assertions are equivalent.

1. Some map $v$ for $(p,b,c)$ satisfies $v(q)<r_v$ and $s_v\le s$.
2. $V_r\models D^-(p,q,b)$.
3. $V_s\models D^-(p,b,c)$.

For $1\Rightarrow 2$, first note that $V_q\prec V_b$. Indeed $u$ takes $V_q$ to $V_b$ and fixes $V_q$ pointwise. Thus even in the equality case $s_v=s$ we can cut $v$ down to
$$
                 v|V_{v(q)}:V_{v(q)}\to V_{v(v(q))}.
$$
Its source is elementary in $V_c$ by transfer of $V_q\prec V_b$. Its target is a ZFC rank by relativization, and the height is strictly below $s$. The two required images are retained since $v(q)>b$. The cut belongs to $V_s$ and reaches past the image of every $t<q$. For each such $t$ separately pull back the existence of a map reaching past its image of $t$ by $u$, which fixes $p,t$. This proves 2. Statements 2 and 3 are equivalent by $u$, and 3 supplies 1 by taking the test at $q$ inside $V_s$.

In particular suppose $m$ different $p<q$ pass test 1 for the same $u$. Then **both** $V_r$ and $V_s$ satisfy the array assertion $A(m+2)$ by §3, with final pairs $(q,b)$ and $(b,c)$ respectively. The tests require no maps on the other triples, no agreement of any two maps and no variable family of maps. If $D^-(q,b,c)$ holds as well, then $K(b,c)$ contains all $m+1$ points, giving $A(m+3;b,c)$ externally.

For clarity one can turn this into two comparisons of hypotheses. Write $B(m)$ for the existence of such a single $u$ and $m$ tests as in 1. Then
$$
                 A(m+3)\ \Longrightarrow\ B(m)
                 \Longrightarrow\ \exists r\ (V_r\models\mathrm{ZFC}+A(m+2)).
$$
For the first arrow take $q$ to be the last mark before $b,c$ and a qualifying $u$ as in (1) with $V_r\prec V_c$. Each earlier $p$ satisfies 2 by the bounded targets of the original array. For the second use the preceding paragraph. Thus unbounded finite $m$ in this single-map condition suffice for F. This does not lower the strength of the uniform array scheme. At a fixed pair $b,c$, the version of $B(m)$ at that pair with the extra condition $D^-(q,b,c)$ is equivalent to $A(m+3;b,c)$.

For [the one-map arrays $I(n)$][S], list the selected maps for $(p,b,c)$ at the final two marks in increasing order of $p$. For $p<q$ in the list the selection condition gives $v_p(q)<r_{v_p}$ since $q<h_b$. Thus a nondecreasing subsequence of target heights of length $d\ge1$ gives $V_c\models A(d+1)$, by choosing its last map as $u$ and using the rank $V_r$ above. Here $r<c$, so the array persists in $V_c$. At a least possible $D^-$ endpoint $c$ the target heights of any such $I(n)$ list must therefore be strictly decreasing. The same holds when there is no $D^-$ endpoint below $c$.

## 5. A consequence for the least endpoint

Suppose $c$ is the least possible last point of any $D^-$ triple. For every $b<c$ with nonempty spectrum, there is exactly one critical point in $K(b,c)$. In fact if a map $u$ qualifying in (1) at $p$ had target height above the unique spectrum value, (4) would give a nonempty spectrum in its target. Transfer back and use $V_r\prec V_c$ to obtain $D^-$ at a triple ending at $b<c$, a contradiction. Thus even one qualifying target high enough to see a whole $D^-$ family at the current endpoint cannot be presumed at a minimal endpoint.

The noncrossing construction uses a different feature. It raises the target to cover each prescribed bounded set of inputs separately. It has no need to cover the entire spectrum in one such target.

[V]: ../variable-prefixes/README.md
[S]: ../variable-prefixes/single-maps.md
