> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/crossing.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# A crossing forces a lower full array

28 December 2026 · Paper proof · [Single-map arrays][I] · [Critical points and single tests][K] · [Noncrossing construction][N]

## 1. Results

Let $A(n)$ be the [cofinal rank-array hypothesis][V], and $I(n)$ the [single-map hypothesis][I]. All ranks are full, calculated in the universe in which the assertion is made. Uniformly for finite $n\ge 2$,
$$
 I(n+2)\quad\Longrightarrow\quad
 \exists c\ \big(c\text{ inaccessible and }V_c\models\mathrm{ZFC}+A(n)\big).
 \tag{1}
$$
In fact $c$ can be the last mark. Already the selected maps for the two possible second marks **immediately before the last mark** suffice. In particular the two recursive unions of axioms considered in [I §3.3][I] imply one another by uniform proof transformations. Their arithmetic reflection principles are equivalent over PA.

The obstruction to a crossing is local. Suppose five marks $p<q<t<b<c$ are present. Require the pairs $(p,t),(q,b),(t,b)$, where a required pair gets a map at every later mark as in $I$. Then $V_c$ satisfies $A(3)$, equivalently the existence of a $D^-$ triple. The pair $(t,b)$ can even be replaced by an increasing path from $t$ to $b$. Thus at the **least possible endpoint** of $D^-$ the scope of [the noncrossing construction][N] is exact for rank arrays including the consecutive pairs. The obstruction does not apply directly to finite tables.

## 2. Inputs and the single-test argument

A map for inaccessibles $a<b<c$ is elementary
$$
 u:V_{r_u}\to V_{s_u},\qquad b<r_u<c<s_u,\qquad
 V_{r_u},V_{s_u}\models\mathrm{ZFC},\qquad
 \operatorname{crit}(u)=a,\quad u(a)=b,\quad u(b)=c.
$$
Say $u$ reaches $z<b$ if $u(z)<r_u$. In $I$ there are finitely many increasing inaccessible marks. For each required first pair $(a,b)$ and each later mark $c$ there is a selected map for $(a,b,c)$. We use only two consequences of [I §2 (3)][I].

* Every selected map reaches every mark strictly below its second mark. Indeed it reaches the cutoff $h_b$ above all of them.
* The target height of any selected map is less than the source height of every selected map ending at a later mark. Indeed if $c$ precedes $d$, then $s_u<\ell_{c_{\rm next}}\le\ell_d<r_v$ for $u$ ending at $c$ and $v$ ending at $d$.

No substructure condition is used for this direction. All assertions about individual maps with a specified source and target are absolute in full ZFC ranks containing the graphs and the two rank structures.

Write $K(b,c)$ for the set of inaccessibles $p<b$ such that $D^-(p,b,c)$ holds, meaning that for each $z<b$ some map for $(p,b,c)$ reaches $z$. Use [K §§2–3][K] in the following form. Having $d$ distinct members in $K(b,c)$ yields $A(d+2;b,c)$, the cofinal array with final two marks $b,c$. This comparison can be applied inside any full ZFC rank.

Here is [K §4][K] in the direction needed. Suppose $p<q<b<c$, $u$ is a map for $(q,b,c)$ and $v$ a map for $(p,b,c)$ reaching $q$, with $s_v\le s_u$. Then
$$
 V_{r_u}\models D^-(p,q,b),\qquad V_{s_u}\models D^-(p,b,c).
 \tag{2}
$$
Indeed $V_q\prec V_b$ by restricting $u$, which fixes $V_q$ pointwise. Thus
$$
 v|V_{v(q)}:V_{v(q)}\longrightarrow V_{v(v(q))}
$$
is a map for $(p,b,c)$ inside $V_{s_u}$. Its source is elementary in $V_c$ by transfer of $V_q\prec V_b$, its target satisfies ZFC by relativization, and its graph belongs to $V_{s_u}$ since $v(v(q))<s_v\le s_u$. It reaches every $z<q$. Pull the existence of a map reaching $z$ back through $u$ **for each $z<q$ separately**, fixing $p,z$ and replacing $b,c$ by $q,b$. This gives the first assertion in (2). Transfer that whole assertion forward by $u$ to obtain the second. There is no requirement that $u$ be an element of its own target.

## 3. The crossing calculation

Use $p<q<t<b<c$ as above. First suppose the following three maps are selected:
$$
 A:(p,t,b),\qquad B:(t,b,c),\qquad C:(q,b,c).
$$
By §2, $A$ reaches $q$, $C$ reaches $t$, and $s_A<r_B$. Hence the graph $A$ belongs to $V_{r_B}$, and by elementarity
$$
   B(A):(p,b,c),\qquad s_{B(A)}=B(s_A)<s_B.
$$
Here $B(A)$ is the elementary image of the **whole graph**. It reaches $q$ since $B$ fixes $p,q$ and
$$
                    B(A)(q)=B(A(q))<B(r_A)=r_{B(A)} .
$$

There are two cases, exhausting all possible orders of the target heights.

* If $s_C\le s_B$, apply (2) to $v=C$ and $u=B$. Then $V_{r_B}\models D^-(q,t,b)$ and $V_{s_B}\models q\in K(b,c)$.
* If $s_C>s_B$, apply (2) to $v=B(A)$ and $u=C$. Then $V_{r_C}\models D^-(p,q,b)$ and $V_{s_C}\models p\in K(b,c)$.

In both cases the source rank is below $c$, so $V_c$ sees a $D^-$ triple by upward absoluteness. Also at least one of $p,q$ belongs to $K(b,c)$ inside the taller target. The strict decrease in the second case puts the transported graph below the very map that promotes it.

**Path version.** Let $p=u_0<u_1=t<\cdots<u_k=b<u_{k+1}=c$ with $k\ge2$ and $p<q<t$. Require all pairs $(u_i,u_{i+1})$ for $0\le i<k$ and the pair $(q,b)$. Use $A_i$ for the selected map on $(u_i,u_{i+1},u_{i+2})$. Set $T_0=A_0$ and
$$
                        T_i=A_i(T_{i-1})\quad (1\le i<k).
$$
At step $i$ the preceding target height is at most $s_{A_{i-1}}<r_{A_i}$. The image graph is a map for $(p,u_{i+1},u_{i+2})$ reaching $q$, with target height below $s_{A_i}$, by exactly the same calculation. At the final step compare $C$ with $B=A_{k-1}$, which has critical point $u_{k-1}$. Now $C$ reaches $u_{k-1}$. Use $T_{k-1}$ in place of $B(A)$ in the second case. The same conclusions follow, with $u_{k-1}$ replacing $t$ in the first case. No requirement on the map reaching its *own* critical point has been added beyond the original rank conditions.

**Exact scope at a least endpoint.** Suppose $c$ is the least endpoint of any $D^-$ triple and $D^-(\kappa,\lambda,c)$. Consider any finite ordered graph on $N\ge3$ marks including all consecutive edges. Discard edges into the last mark since these have no later endpoint. If the remaining graph is noncrossing, [N §§3–6][N] gives the requested $I$ configuration with first mark $\kappa$ and final marks $\lambda,c$. Conversely, any crossing $(p,t),(q,b)$ with $p<q<t<b$ has an increasing path from $t$ to $b$ using the consecutive edges. Apply the path calculation at last mark $c$. This gives a $D^-$ triple with endpoint strictly below $c$, a contradiction. Thus existence of the rank configuration with those final marks is equivalent to noncrossing of the remaining graph. This is a statement about this rank construction only.

## 4. Counting many simultaneous crossings

Fix final marks $b,c$. Form an auxiliary undirected graph on the earlier marks by putting an edge $\{p,q\}$ for $p<q$ whenever there is a required edge $(p,t)$ with $q<t<b$, a required increasing path from $t$ to $b$, and a required edge $(q,b)$. Let $d$ be the minimum number of vertices meeting all the auxiliary edges. Suppose there is at least one required pair ending at $b$.

Choose a selected map $U$ for $(j,b,c)$ whose target height is greatest among all selected maps with these last two marks, letting $j$ vary. Every auxiliary edge has an endpoint in $K^{V_{s_U}}(b,c)$ by §3 and upward absoluteness. The finite graph and its vertex cover calculation are absolute, so
$$
 V_{s_U}\models |K(b,c)|\ge d,\qquad
 V_{r_U}\models |K(j,b)|\ge d.
$$
The latter follows by transferring just the cardinality assertion through $U$. We never require the individual critical points of a vertex cover to be in its range. Consequently $V_{s_U}$ satisfies $A(d+2;b,c)$ and $V_{r_U}$ satisfies $A(d+2;j,b)$. Since $r_U<c$, $V_c$ satisfies $A(d+2)$ as well. The existing witnesses to the cofinal array persist, including the target bounds at all nonfinal marks.

For (1), use $n+2$ marks with $b,c$ last and $t$ immediately before $b$. It suffices to require all pairs into $b$ and all pairs into $t$. On the $n-1$ marks before $t$ the auxiliary graph is complete, since for every $p<q<t$ the edges $(p,t),(q,b),(t,b)$ are available. A vertex cover of this clique has size at least $n-2$. This proves (1), including $n=2$ where the required count is zero. For another application take $d$ disjoint triples $p_i<q_i<t_i$ below $b$ and require only $(p_i,t_i),(q_i,b),(t_i,b)$ for each $i$. Already the $d$ disjoint auxiliary edges give $A(d+2)$ in $V_c$.

## 5. The recursive unions

Let $S=\mathrm{ZFC}+\{A(n):n\in\mathbb N\}$ and $J=\mathrm{ZFC}+\{I(n):n\in\mathbb N\}$. The argument above proves uniformly in ZFC that $I(n+2)\to A(n)$ for $n\ge2$, using upward absoluteness. The smaller cases are immediate by taking sublists. Conversely [I §§3.2–3.3][I] proves $A(n)\to I(n)$ uniformly, with vacuous small cases handled directly. Therefore the recursive unions prove exactly the same theorems. The corresponding single universal assertions are also equivalent in ZFC.

For arithmetic reflection let $R$ denote uniform arithmetic $\Sigma^0_1$ reflection as in [I §3.3][I]. In each direction replace each occurrence of a requested extra axiom by the fixed uniform derivation instantiated at the relevant numeral and the translated axiom. For $J$ proving the $S$ axioms the index increases by two, with a fixed small-index clause. These syntactic operations are primitive recursive with correctness provable in PA. Thus
$$
                    \mathrm{PA}\vdash R(S)\ \longleftrightarrow\ R(J).
$$
This does not identify the fixed-index theories. In particular [I §3.3][I] still separates $R(\mathrm{ZFC}+A(n))$ from $R(\mathrm{ZFC}+I(n))$ at the same $n\ge3$ under its stated consistency assumption.

The new comparison has no implication from F to either rank theory. In order to improve the uniform upper bound via a construction at $D^-$, some hypothesis used in the crossing calculation must be avoided if the configuration is kept at the least endpoint. In particular just thinning the selected maps or rearranging their target heights cannot do it. The calculation and the cited earlier rank proofs are paper arguments without Lean verification.

[I]: ../../variable-prefixes/single-maps.md
[V]: ../../variable-prefixes/README.md
[K]: ../spectrum.md
[N]: ../noncrossing.md
