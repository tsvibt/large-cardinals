> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-upper-seeds/multiple.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A common function for two coverings

Use [the comparison calculation][E]. Fix the original $H:B_a\to B_b$ with $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$, $a$ supercompact. Assume **failure of $W(r,a)$** throughout. Old predicates at an endpoint $t$ are the members of $B_t$. The covering hypotheses include short tagged sequence closure and higher definability, and allow a second covering with the same endpoints to hit a prescribed member of $B_b$. A finite tuple can be combined by tags.

The output is a single old function $Q:b\to a$ and actual normal measures at $b$ which read off different indices of $Q$. No function $b\to a$ in the range of $H$ can do this. A second covering $J$ hitting $Q$ instead gives a partition at $a$ whose induced measure on the indices is exactly the normal measure derived from $J$. All indices and all subsets of its critical point are handled at once.

## 1. Choosing the comparisons before the second covering

Use the old tagged sequence $D=(D_\eta:\eta<a)$ from [Decisions, §1][D], with empty defaults. On eligible lengths it is a counterexample at $(r,\eta)$ belonging to every normal fine $r$-complete measure on $\mathcal P_r(\eta)$. Write $D'=H(D)$ for the moved sequence. Put
$$
 z_\delta=h\,''\delta,\qquad
 Y_\delta=\{\theta<b:z_\delta\in D'_\theta\}\quad(\delta<a).
$$
The **entire list** of $Y_\delta$ is old at $b$. The graph of $h$ belongs to $V_b$ by the bound on its size and regularity of $b$, so the list is definable using $h,a,D'$.

For an inaccessible $t$ let $R_t=V_{t^+}$, where the height is the next cardinal. Write $\mathcal D_t$ for the normal measures on $t$ projected from supercompactness at $|V_{t^++\omega}|$. Choose any external bijection $d:a\to B_a$, so $d\in V_b$. Let $T$ be the set of inaccessible $\xi\in(r,a)$ for which $\mathcal D_\xi$ is nonempty and an elementary map
$$
             w:R_\xi\to R_a,\qquad
             \operatorname{crit}(w)=\xi,\quad w(\xi)=a
$$
hits $D$ and every $d(j)$ with $j<\xi$. The code of $D$ is one predicate. We make no oldness assumption on $T$ at $a$.

For $\xi\in T$ fix a comparison to $b$ as in [E, §§6 and 10][E]. In detail, the tuple of $D$ and the first $\xi$ terms of $d$ is old at $a$. Transfer existence of $w$ hitting its entries by higher truth for $H$. The resulting map $t_\xi:R_{h(\xi)}\to R_b$ has critical point $h(\xi)$ and takes it to $b$. Put
$$
                e_\xi=t_\xi\circ (h|R_\xi):R_\xi\to R_b .
$$
Then $e_\xi(r)=a$, $e_\xi(\xi)=b$, and for $P=D$ or $P=d(j)$ with $j<\xi$,
$$
                    e_\xi(P\cap V_\xi)=H(P).                       \tag{1}
$$
Indeed the upper map hits $H(P)$, whose preimage is $H(P)\cap V_{h(\xi)}=h(P\cap V_\xi)$ by fixation of the open rank.

For **every** $n\in\mathcal D_\xi$ set
$$
                     \tau_{\xi,n}=e_\xi(n).
$$
These are actual normal measures on $b$ by correctness of the two full ranks for the measure tests. We will use
$$
                              Y_\xi\in\tau_{\xi,n}.                 \tag{2}
$$
Here each column can use its own lower measure, without a common predecessor calculation.

To prove (2), form
$$
 P_{\xi,n}=\{y\in\mathcal P_r(\xi):
                       \{\eta<\xi:y\in D_\eta\}\in n\}.
$$
This belongs to every normal fine $r$-complete measure on $\mathcal P_r(\xi)$. First, $W(r,\xi)$ fails by $w$ fixing $r$ and sending $\xi$ to $a$. For $n$-almost every $\eta<\xi$, $W(r,\eta)$ also fails, by testing at $\xi$ in the normal ultrapower, which computes $V_{\xi+1}$ correctly. The supercompactness requirement in eligibility holds below $\xi$ by supercompactness of $r$. Thus the local families have the required measure property $n$-almost everywhere. In the longer ultrapower witnessing $n\in\mathcal D_\xi$, the value of the moved truncated sequence at index $\xi$ is exactly $P_{\xi,n}$, by testing each $y$ which is fixed. This ultrapower contains every normal fine measure under consideration and computes its defining tests correctly by the closure bound. This is the same argument as [Decisions, §4][D] at the smaller height.

Use in particular the normal fine measure on $\mathcal P_r(\xi)$ testing at $h\,''\xi$ under $h$. This test is defined on every subset by $\xi<a$, and the pointwise image gives fineness and normality. We get $z_\xi\in h(P_{\xi,n})$. As $z_\xi\in V_{h(\xi)}$ by regularity of $h(\xi)>a$, it is fixed by $t_\xi$, so $z_\xi\in e_\xi(P_{\xi,n})$. Apply (1) to the local definition of $P_{\xi,n}$ to obtain (2).

## 2. A single upper function

For each $\xi\in T$ and $n\in\mathcal D_\xi$ the set
$$
                     \{\delta<a:Y_\delta\in\tau_{\xi,n}\}
$$
is nonstationary. Indeed intersect all the chosen sides of the $Y_\delta$ in $\tau_{\xi,n}$, with the moved eligible lengths and the tail above $\sup h\,''a$. The intersection is nonempty by $b$-completeness and the eligibility calculation of [Decisions][D]. At a resulting $\theta$, the displayed set is exactly $\{\delta:z_\delta\in D'_\theta\}$. An excluding test for this counterexample on $h\,''a$ gives a club of rejected lengths.

At each $\xi$ there are fewer than $a$ possible $n$, so intersect the excluding clubs over these $n$. Diagonally intersect the resulting clubs over $\xi$, obtaining a club $C$ of $a$. Delete an initial segment through $r$. We have simultaneously
$$
 \delta\in C,\quad \xi\in T,\quad \xi<\delta,\quad n\in\mathcal D_\xi
              \quad\Longrightarrow\quad Y_\delta\notin\tau_{\xi,n}.
$$
Let $Q(\theta)$ be the supremum of $\{\delta\in C:\theta\in Y_\delta\}$, with default $0$ for the empty or unbounded set. This graph is old at $b$ since $C\in V_b$. By (2) and $b$-completeness,
$$
             \{\theta<b:Q(\theta)=\xi\}\in\tau_{\xi,n}
                         \quad(\xi\in C\cap T,\ n\in\mathcal D_\xi).        \tag{3}
$$
In fact the accepted set on $C$ has maximum $\xi$ almost everywhere.

For comparison, take any $F:b\to a$ in the range of $H$. By higher truth $F=H(f)$ for an old $f:a\to r$. For all sufficiently large $\xi\in T$, (1) gives $F=e_\xi(f|\xi)$. Every $n\in\mathcal D_\xi$ makes $f|\xi$ constant with a value below $r$, by $\xi$-completeness. Since $e_\xi$ fixes that value,
$$
            \{\theta<b:F(\theta)<r\}\in\tau_{\xi,n}
                 \quad\text{for every such }\xi,n .                         \tag{4}
$$
Hence $Q$ differs almost everywhere from each such $F$ on all sufficiently late columns with $\xi\in C\cap T$. The next section shows there are unboundedly many such columns.

## 3. Hitting the distinguishing function

Choose a second covering $J:B_a\to B_b$ hitting $Q$, $d$, $D$, $C$, $T$ and $r$ together, and write $j=J|V_a$, $s=\operatorname{crit}(j)$, $j(s)=a$. The listed parameters other than $Q$ belong to $V_b$. We can also hit the entire list of $Y_\delta$ and $h$. The critical point can be required to lie in **any prescribed club of $a$**, by hitting that club as well. Indeed any club hit has a club preimage in $s$, agreeing with it below $s$. Thus $s$ belongs to the club. Also $r<s$ since every ordinal below $a$ hit by $j$ is below $s$.

In particular $s\in C$. We have $s\in T$ as well. The map $j|R_s:R_s\to R_a$ hits $D$ and each $d(i)$ for $i<s$. For the latter use the preimage of the entire bijection, evaluating at the fixed index $i$. The individual preimages lie in $R_s$ by rank. Moreover the [trace argument][R] gives supercompactness of $s$ and shows that the derived measure
$$
                      \nu_j=\{A\subseteq s:s\in j(A)\}
$$
belongs to $\mathcal D_s$. Indeed take the trace against a normal fine measure on $\mathcal P_a(\Lambda)$ for $\Lambda$ sufficiently large. On projecting to $s$ the tested sets at the moved small points have intersection with $a$ equal to $s$ almost everywhere, by fineness and $a$-completeness on the upper side.

Write $J(q)=Q$, so $q:a\to s$ is old by the choice of $J$ and higher truth. For $\xi\in C\cap T$, $n\in\mathcal D_\xi$, define the ultrafilter on the algebra of old subsets of $a$ by
$$
       X\in\mathcal U_{\xi,n}\quad\Longleftrightarrow\quad
                                      J(X)\in\tau_{\xi,n}.
$$
It is complete under intersections of ambient lists of fewer than $s$ members, by short tagged sequence closure and fixation of the index. Formula (3) gives the full projection identity
$$
      q^{-1}[A]\in\mathcal U_{\xi,n}\quad\Longleftrightarrow\quad
                         \xi\in j(A)\qquad(A\subseteq s).             \tag{5}
$$
Here $A\in V_a$, and the inverse image is old by definability. Thus the same $q$ reads all the seed measures of $j$ at indices in $C\cap T$. In particular
$$
                         q_*\mathcal U_{s,n}=\nu_j
                                  \qquad(n\in\mathcal D_s).
$$
The projection ranges over **all** subsets of $s$. Hence $\mathcal U_{s,n}$ cannot be extended to an $a$-complete ultrafilter on $a$. Already the complements of the $s$ fibers of this one old function belong to it and have empty intersection.

There is a corresponding positive approximation statement. For every list of fewer than $s$ old test sets, the decisions of $\mathcal U_{s,n}$ on that list can be matched by an actual normal measure on $a$. Form the intersection of the chosen sides, which is old. Its $J$-image belongs to $\tau_{s,n}$. Higher truth transfers the existence of a normal measure containing that intersection back to $a$. Thus the threshold $s$ in this assertion is exact.

## 4. Simultaneous decisions via the first covering

There is also an identity on the indexing family that the second covering hit. Let $\bar d$ be the preimage of $d$, and write $\bar B=\operatorname{ran}(\bar d)$, so $j(\bar B)=B_a$. Include in the targets of $J$ the short tagged code of $\langle H(d(i)):i<a\rangle$, old at $b$ since $a<b$. Its preimage is an old tagged tuple of length $s$. Taking its entries along the bijection $\bar d$ gives a map $K:\bar B\to B_a$ satisfying
$$
                     J(K(A))=H(j(A))\qquad(A\in\bar B).
$$
For $A\in\bar B$ with $A\subseteq s$ the predicate $j(A)$ occurs among the first $s$ entries of $d$, and $j(A)\cap s=A$. Consequently
$$
          K(A)\in\mathcal U_{s,n}
          \quad\Longleftrightarrow\quad H(j(A))\in e_s(n)
          \quad\Longleftrightarrow\quad A\in n .                         \tag{6}
$$
The second equivalence uses (1) at $s$ and elementarity on the full rank. Also $K(A)\subseteq a$ by higher truth. The identities (5) and (6) concern the same ultrafilter. Its projection by $q$ stays equal to $\nu_j$ while its decisions via $K$ realize any $n\in\mathcal D_s$ on the smaller algebra. For $n=\nu_j$ the two answers agree on every input in that algebra.

This distinguishes the two covering ranges and identifies an explicit obstruction to matching the pulled back decisions by one normal measure. We have not obtained a contradiction from that distinction. In particular $Q$ is old at $b$ but (3)–(4) prohibit its being hit by the first covering under the failure assumption.

## 5. Allowing bounded parameters as well

The separation in (4) holds in a stronger form. Let $\sigma=\sup h\,''a$. Consider any $F:b\to a$ definable over the designated higher rank at $b$ from $b,B_b$, finitely many $H$-images and any additional parameters in $V_\sigma$. There is a bound $\beta_F<a$ with
$$
                \{\theta<b:F(\theta)<\beta_F\}\in\tau_{\xi,n}
$$
for every sufficiently large $\xi\in T$ and all $n\in\mathcal D_\xi$. Consequently $Q$ is outside this whole definable closure.

**Proof.** Combine the extra parameters into $u\in V_{h(\gamma)}$ for some $\gamma<a$. Apply the defining formula on the lower side with its lower parameters, treating the extra parameter $v\in V_\gamma$ as a variable. Use the unique resulting function $a\to r$ when there is one, and the constant zero function otherwise. The resulting family $L$ has an old code of triples $(v,\eta,\alpha)$ by definable closure. In $H(L)$ the entry at $u$ is precisely $F$.

At all sufficiently large $\xi\in T$ with $\xi>\gamma$ the comparison satisfies (1) for $L$. For each $n\in\mathcal D_\xi$ there is a single $g_{\xi,n}:V_\gamma\to r$ giving the simultaneous constant values of the functions of $L$ restricted to $\xi$, on an $n$-large set. There are $|V_\gamma|<\xi$ functions, each with fewer than $\xi$ possible values. This graph belongs to $V_\xi$. Transfer the simultaneous assertion by $e_\xi$, which acts on the graph by $h$. Thus the almost constant value of $F$ is $h(g_{\xi,n})(u)$. Since there are fewer than $a$ functions $V_\gamma\to r$, all possible values so obtained are bounded below $a$. $\square$

In particular the graph of $h$ cannot itself be recovered from those parameters under the failure assumption. Indeed $Q$ was defined using $h$, an $H$-image and the club $C\subseteq a$, with $a,C\in V_\sigma$. The graph of $h$ has rank $\sigma$, whereas its individual bounded restrictions lie in $V_\sigma$.

## 6. Keeping a whole list of earlier decisions fixed

There is a consequence allowing the covering used for the construction to vary. Assume failure for the original pair, so $W(a,b)$ fails by higher truth. For **every** covering of the same endpoints the corresponding lower reflection statement therefore fails as well.

Let $A\subseteq b$ be old and belong to some measure in $\mathcal D_b$. Take any external list $(F_i:i<\kappa)$ of old functions $b\to a$ with $\kappa<b$. Then there exist an old $Q:b\to a$, a set $I\subseteq a$ belonging to a normal measure on $a$, a single list of ordinals $(\alpha_i:i<\kappa)$ below $a$, and measures $\tau_\xi\in\mathcal D_b$ for $\xi\in I$ with
$$
 \{\theta\in A:Q(\theta)=\xi\ \land (\forall i<\kappa)\ F_i(\theta)=\alpha_i\}\in\tau_\xi .
$$
Thus one can vary this particular comparison index over a stationary set while keeping all those values and the membership in $A$ fixed.

**Proof.** The tagged list is old at $b$ by short sequence closure. Choose a covering hitting its code and $A$, and use $H,h,r$ for this covering during the proof. The preimages are a tagged list $L$ of functions $a\to r$ of length $\gamma<a$ with $h(\gamma)=\kappa$, and an old $A_0\subseteq a$ belonging to some $m\in\mathcal D_a$. All the measure tests transfer by higher truth. Repeat the construction of §§1–2 for this covering with two changes.

First, for the maps $w,t_\xi,e_\xi$ use the larger ranks
$$
         R^+_u=V_{\Lambda_u+\omega},\qquad
         \Lambda_u=|V_{u^++\omega}|.
$$
These ranks correctly compute the classes $\mathcal D_u$. In particular they contain all witnessing measures and all the graphs required in the projection and normality tests. This ensures $e_\xi(n)\in\mathcal D_b$ whenever $n\in\mathcal D_\xi$. Everything defining the larger rank comparisons is still below the designated inaccessible heights for higher truth.

Second, restrict lengths to those admitting some $n\in\mathcal D_\xi$ with $A_0\cap\xi\in n$. We verify that these lengths with the required $w$ and the parameters of §1 belong to a common normal measure on $a$. Choose a supercompactness ultrapower $k:V\to N$ at an index at least $|R^+_a|$. Closure gives the correct rank $R^+_a$ and $k|R^+_a\in N$. For rank correctness one can induct on the ranks using the size bound on earlier levels. The graph is obtained using the same size bound. This graph witnesses the required comparison at index $a$ of the moved definition, hitting $k(D)$ and $k(d)\,''a$. The original $m\in\mathcal D_a$ is present in $N$ with its projection witness and contains $k(A_0)\cap a=A_0$. This proves the assertion for the normal projection of the ultrapower.

Pass to lengths $\xi>\gamma$ sufficiently large for (1) to apply to both $L$ and $A_0$, and intersect with the club $C$ of §2 from this construction. For each length pick one such $n_\xi$. Set $\tau_\xi=e_\xi(n_\xi)$. By (1) it contains $A$, and (3) gives the required value of $Q$. As in §5, on one $n_\xi$-large set the lower restricted list has a joint profile $g_\xi:\gamma\to r$, and the upper joint profile on a $\tau_\xi$-large set is $h(g_\xi)$. There are fewer than $a$ possibilities for $g_\xi$, regardless of the size of $\kappa$ below $b$. Completeness of the normal projection on $a$ fixes one of them on a large set $I$, proving the claim. $\square$

Applying this to characteristic functions preserves any prescribed list of fewer than $b$ old membership decisions consistent with a member of $\mathcal D_b$. To see this, take $A$ to be the intersection of the chosen sides. It is old and still belongs to that measure. The old fibers of $Q$ inside $A$ then give $a$ pairwise disjoint sets, each positive for the same class of normal measures.

[E]: ../comparison-codes/edges.md
[D]: ../lift-barriers/decisions.md
[R]: ../selector-lists/reflection.md
