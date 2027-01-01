> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/noncrossing.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Full-domain triples on every noncrossing graph from $D^-$

28 December 2026 · Paper proof · [Single maps][S] · [Variable prefixes][V]

## 1. Result

Work in ZFC. As in [S §2][S], a **map for** $(a,b,c)$, where $a<b<c$ are inaccessible, is elementary
$$
 u:V_{r_u}\longrightarrow V_{s_u},\qquad
 b<r_u<c<s_u,\quad V_{r_u},V_{s_u}\models\mathrm{ZFC},
 \quad \operatorname{crit}(u)=a,\quad u(a)=b,\quad u(b)=c .
$$
All ranks are full. The hypothesis $D^-$ of [V §8][V] fixes one triple $(\kappa,\lambda,\nu)$ of inaccessibles and asks that for every $t<\lambda$ there be a map $j$ for this triple with $j(t)<r_j$. No agreement among the maps is assumed.

An ordered graph has its vertices in a finite linear order. Call it noncrossing if it has no two edges $(i,k),(j,l)$ with $i<j<k<l$. Define $F_G$ exactly as F on marks indexed by the vertices of $G$, requiring a row for a triple only when the **first two** indices are an edge. There is no restriction on subsequent indices. In full, take a finite nonempty algebra with
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z)
$$
in which $x\preceq y$ iff $L_x^3(y)=e$ is a total preorder, $L_x y=x*y$. Write $\delta x$ for the corresponding level and $x(\delta y)=\delta(x*y)$. Choose the specified increasing list of levels below $\delta e$. For each required $a<b<c$ there must be a row $x$ with $\delta x=a$, $x(a)=b$, $x(b)=c$. For every later mark $d$ a row for that triple must send **every realized level below $c$** below $d$. One row per triple suffices.

**Theorem.** ZFC proves
$$
 D^-\quad\Longrightarrow\quad \forall G\ (G\text{ finite noncrossing}\ \Longrightarrow\ F_G).
$$
In fact the maps and cutoffs of [S §2][S] can be supplied for every required triple at once. At a fixed $D^-$ triple the last two marks of the rank construction can be taken to be $\lambda,\nu$, with the graph drawn on all marks except the last. All the graph tests share one sufficiently high target cut. No minimization of $\nu$ is needed.

This extends the consecutive-pair argument [S §4][S] to fans, arbitrarily nested arcs and arbitrary triangulations in the indicated order. It gives the entire four-mark rank configuration $I(4)$ by taking a triangle and a final mark. A crossing first appears in the rank configuration on five marks. For the finite interval tests the first crossing has **six** marks, since the fifth can serve as the endpoint and the sixth as the bound. Different graphs can give different tables.

## 2. Rank cuts and two transfer rules

Write $P_w(a,b,c)$ for the existence of a family of maps for $(a,b,c)$ whose source heights are cofinal in $c$ and whose values at $w<b$ are all the same. As usual, fix the ambient ZFC rank in which the assertion is made. Existing families persist upwards through larger full ZFC ranks, by absoluteness of the bounded tests, including set satisfaction.

We recall the variable-cut argument of [S §§4.1 and 4.4][S] to make the quantifiers explicit. In $V_\nu$ choose $g:\lambda\to\lambda$ such that whenever $p<\kappa$ is inaccessible, $w<\kappa$ and $P_w(p,\kappa,\lambda)$ fails in that rank, every corresponding map $v$ there satisfies
$$
                         r_v<g(v(w)).
$$
For each fixed $\gamma<\lambda$ the failing pairs have bounded source heights at image $\gamma$, by Collection and Choice. There are at most $\kappa$ pairs. Take a common strict bound by regularity of $\lambda$.

Given a threshold $\tau<\lambda$, a cut consists of
$$
 \kappa,\tau<t_0<t_1<\lambda,\qquad V_{t_i}\prec V_\lambda,
 \qquad j(t_1)<r_j
$$
for a $D^-$ map $j$. The two inequalities on the left mean $\max(\kappa,\tau)<t_0$. Such cuts exist by closing under witness-rank bounds for the formulas and the bounded parameter ranks in $V_\lambda$, then using $D^-$. Put
$$
 R_i=j(t_i),\qquad D_i=j(R_i),\qquad
 U=j|V_{R_1}:V_{R_1}\longrightarrow V_{D_1}.
$$
We have $\lambda<R_0<R_1<r_j<\nu<D_0<D_1$, $V_{R_i}\prec V_\nu$, and all four cut ranks satisfy ZFC. Here and below restrictions are obtained by relativization. The smaller graph $H=j|V_{R_0}$ is in $V_{D_1}$ and has target $V_{D_0}$.

For every $w<\lambda$ with $g(w)<t_0$,
$$
                        V_{D_1}\models P_w(\kappa,\lambda,\nu).       \tag{1}
$$
Indeed the assertion about $g$ holds in $V_{R_1}$ and transfers by $U$. In case of failure it would apply to $H$ at $w$, giving
$$
                  R_0<U(g)(H(w))=j(g(w))<R_0 .
$$

Let $\mu=\{B\subseteq\kappa:\kappa\in U(B)\}$ and $W=U(\mu)$. These are normal measures on $\kappa,\lambda$ respectively. The source and target have the requisite power sets and sequences. Use the following two rules for fixed formulas, also allowing any finite graph code as a fixed parameter.

* If $V_{D_1}\models\Theta(\kappa,\lambda,\nu)$ then
$$
        \{z<\lambda:V_{D_1}\models\Theta(z,\lambda,\nu)\}\in W.       \tag{2}
$$
  Form $X=\{z<\kappa: V_{R_1}\models\Theta(z,\kappa,\lambda)\}$. The displayed set is $U(X)$, and $\kappa\in U(X)$ gives $X\in\mu$. This rule will include a universal quantifier over earlier histories **inside** $\Theta$.
* For each $p\in V_\lambda$ and any fixed formula $\varphi$, one has
$$
 \{z<\lambda: V_\nu\models\varphi(z,\lambda,p)\}\in W
 \quad\Longleftrightarrow\quad V_{D_1}\models\varphi(\lambda,\nu,p). \tag{3}
$$
  For $p\in V_\kappa$, the set $B_p=\{z<\kappa: V_\lambda\models\varphi(z,\kappa,p)\}$ belongs to $\mu$ iff $V_\nu\models\varphi(\kappa,\lambda,p)$ by applying $U$ and using fixation of $p$. This last statement is equivalent to $V_{R_1}\models\varphi(\kappa,\lambda,p)$. Hence the equivalence between membership in $\mu$ and the formula in the ambient universe holds universally on $V_\kappa$ in $V_{R_1}$. Transfer that universal statement by $U$. This proves (3) even for parameters above $\kappa$.

**Keeping old witnesses while raising the threshold.** For fixed $\tau$ take a cut with the *least possible* $D_1$ among all cuts at that threshold. Existence of the minimum uses only definability and one ordinal witness. Every cut at a larger threshold then has target height at least this large. Thus previously chosen histories and families from the least target persist in all the later targets. We only transfer witnesses upwards this way. General truth in a smaller target is not being asserted in the larger one.

## 3. Histories with prescribed incoming edges

A history is a finite ordered graph of inaccessible marks. At each mark $d$ choose limit ordinals $\ell_d<h_d<d$ with $\ell_d$ above the previous mark and the rank of the entire preceding history. For every edge $(a,b)$ and later mark $c$, store

* a family $\mathcal U_{ab,c}$ witnessing $P_{h_b}(a,b,c)$ with common value $\gamma_{ab,c}<\ell_c$,
* a selected member $u$ with $\ell_c<r_u$ and $\sup u\,''b<h_c$.

Require for **every** member $u$ and each intervening mark $b<d<c$ that some $X\prec V_{s_u}$ contain $u\,''V_b$ pointwise, $d$ and $c$, and satisfy $\sup(X\cap d)<\ell_d$. Dependence on $d$ is allowed. Such witnesses need not be stored. They lie in any full ZFC rank containing the member and its target. In particular validity of an existing history is absolute upwards. For each stage after the first, the bound on the preceding history implies $s_u<\ell_d$ for each map used at a preceding stage. Adding finitely many edge indices to a history at a boundary does not affect these requirements, since the cutoffs are limit ordinals. Equivalently encode the history as successive records with only incoming edges stored at each vertex.

A parameter $p$ consists of an old history and a specified subset of its vertices to be joined to **the next point**. Whenever this point is appended use exactly these incoming edges. The old data are retained literally. All further edges are specified separately.

Use the formula $\varphi(z,\xi,p)$ saying that the old history can be extended first by $z$ with those incoming edges, the result belonging to $V_\xi$, and then by $\xi$ with **no** incoming edges. Thus all earlier edges, including the edges into $z$, must have the required families ending at $\xi$. The last point has no further point in this assertion, so omitting incoming edges there carries no cost in maps.

For a graph $G$ on $0,\ldots,m$ with $m\ge1$, let $\Psi_G(z,\xi,\zeta,p)$ mean that the history extends by
$$
                   z=z_0<z_1<\cdots<z_m=\xi<\zeta
$$
with the prescribed old edges into $z$, exactly $G$ on $z_0,\ldots,z_m$, and no other added edges. In particular there are no edges from old vertices to $z_i$ for $i>0$. Require the history through $\xi$ to belong to $V_\zeta$. Every preceding edge has a family at $\zeta$. All these are fixed formulas of set theory with finite codes. The expression $V_\zeta\models\varphi$ uses satisfaction for a set.

The induction assertion for $G$ is that some $\tau_G<\lambda$ works for **every** cut above that threshold, in the sense
$$
 V_{D_1}\models
 \forall p\in V_\kappa\ 
 \bigl((V_\nu\models\varphi(\kappa,\lambda,p))
                \Longrightarrow\Psi_G(\kappa,\lambda,\nu,p)\bigr).   \tag{4}
$$
The main point is that prescribed edges into the first vertex of a graph need not be noncrossing with one another or with any previously stored edges. The antecedent has already paid for those.

## 4. The initial interval

First take $G$ to be two vertices with no edge. Choose the least-target cut at threshold $g(0)+1$. By (1) and (2) there is an unbounded set $T\subset(\kappa,\lambda)$ of inaccessibles $t$ with $P_0(t,\lambda,\nu)$ in this target. Their witnessing families persist for every cut at larger thresholds.

Fix any such cut and a parameter $p$ in (4) with true antecedent. In $V_\nu$ choose a witnessing history through $\kappa,\lambda$. Choose $t\in T$ above $\kappa$ and every common value $\gamma_{ab,\lambda}$ for edges already ending in maps at $\lambda$. Raise $\ell_\lambda$ past $t$, reselect the representatives at $\lambda$ with higher source heights, and then raise $h_\lambda$ above the finitely many corresponding suprema. This is possible by regularity of $\lambda$ and takes place in $V_\nu$. No edge with second point $\lambda$ is being used.

In $V_{D_1}$ choose a map $k$ for $(t,\lambda,\nu)$ with source rank high enough to contain this whole history through $\lambda$ and all subsets required for the following thinning. Each old edge $(a,b)$ has $b\le\kappa<t$. For each $u$ in $\mathcal U_{ab,\lambda}$ take $X\prec V_{s_u}$ of size $b$ containing $u\,''V_b$ pointwise and containing $t,\lambda$. This uses $|V_b|=b$. Its supremum in $t$ is below $t$ by regularity. Thin to a fixed supremum $\rho<t$ retaining cofinally many source heights, since $t<\lambda$ and $\lambda$ is regular. The choices and thinning can be made in $V_\nu$ before choosing $k$, with $r_k$ then taken above all the data. Retain the original unthinned family for the old stage.

Apply $k$ to each thinned family **as a set**. This supplies a family with cofinal source heights in $\nu$, common value still $\gamma_{ab,\lambda}$ at $h_b$ by fixation below $t$, and all old intervening-mark tests. At the new intervening mark $k(t)=\lambda$ the substructure witnesses have supremum $\rho<t<\ell_\lambda$, the endpoint is $k(\lambda)=\nu$, and the mark $b$ is fixed. All the tests transfer inside the full ranks of $k$ and are valid in $V_{D_1}$. Finally choose $\ell_\nu$ above the old history and the common values, select the finitely many representatives with taller sources, and choose $h_\nu$ above their suprema. This proves (4) for the initial interval.

## 5. Two operations on graphs

### 5.1. Add the outer edge

Assume (4) for $G$ and add the edge $(0,m)$ if absent. Choose the least-target cut at threshold $\tau_G$. For every applicable $p\in V_\kappa$ choose an extension witnessing (4) there. The antecedent depends only on $V_\nu$, so its truth for a given $p$ is unchanged in all future cuts. The choices can be made externally in sets. Let $h_\lambda(p)$ be the cutoff in the chosen history. There are at most $|V_\kappa|=\kappa$ values. Choose a larger threshold below $\lambda$ above all $g(h_\lambda(p))$, by regularity.

For any cut above this threshold, all the chosen histories are in $V_{D_1}$ by the least-target observation. Formula (1) supplies a family for $(\kappa,\lambda,\nu)$ at the **unchanged** $h_\lambda(p)$. There is no mark between $\lambda$ and $\nu$. Insert the edge into $\lambda$ and use this family at $\nu$. The history through $\lambda$ is still in $V_\nu$. Raise $\ell_\nu$ as necessary above that history and all common values, reselect at $\nu$ from every family and raise $h_\nu$ as necessary. These are the only cutoffs that change. There is no later stage. This gives (4) for the augmented graph.

### 5.2. Concatenate at a shared vertex

Suppose (4) holds for $G,H$. Let $G\cdot H$ identify the last vertex of $G$ with the first vertex of $H$, with other vertices in order and no additional edges. Use any cut at the maximum of the two thresholds or higher. In its $V_{D_1}$ we have both universal statements
$$
\begin{aligned}
 \forall p\in V_\kappa\quad
 (V_\nu\models\varphi(\kappa,\lambda,p))&\Longrightarrow
                       \Psi_G(\kappa,\lambda,\nu,p),\\
 \forall q\in V_\kappa\quad
 (V_\nu\models\varphi(\kappa,\lambda,q))&\Longrightarrow
                       \Psi_H(\kappa,\lambda,\nu,q).
\end{aligned}
$$
Apply (2) to the **whole second statement**. Thus for $W$-many $z<\lambda$ we have in $V_{D_1}$
$$
 \forall q\in V_z\quad (V_\nu\models\varphi(z,\lambda,q))
                       \Longrightarrow \Psi_H(z,\lambda,\nu,q).      \tag{5}
$$

Fix $p$ satisfying the first antecedent. Take the extension by $G$ and remove its final two points $\lambda,\nu$. The retained history includes $\kappa$ and every earlier vertex of $G$ except its last. Let $q$ consist of this history with the incoming edges of the deleted $\lambda$ recorded as the prescription. We have $q\in V_\lambda$ by the history rank requirement at $\lambda$, and
$$
                          V_{D_1}\models\varphi(\lambda,\nu,q)
$$
using the two deleted stages themselves. Rule (3) gives $W$-many $z$ such that $V_\nu\models\varphi(z,\lambda,q)$. Intersect with (5) and the final segment on which $q\in V_z$. For such a $z$ use $\Psi_H(z,\lambda,\nu,q)$. The vertex $z$ receives precisely the old incoming edges of the final vertex of $G$ and is the first vertex of $H$. The history through $\lambda$ belongs to $V_\nu$, and the entire extended history is in $V_{D_1}$, as required.

The new history is allowed to replace **both** deleted stages. Nothing asserts that a previously fixed family at $\lambda$ survives moving the intervening vertex. This freedom is what makes concatenation compatible with the rank and substructure inequalities.

### 5.3. Exact graph scope

Starting from the two-vertex empty interval, these operations generate all noncrossing graphs on at least two vertices. Both operations preserve noncrossing. Conversely, remove the outer edge temporarily, if present. On $0,\ldots,m$ with $m\ge2$, let $i$ be the greatest neighbor of $0$ in the remaining graph, or $1$ if there is none. Then $0<i<m$. No edge can run from strictly before $i$ to strictly after $i$. Such an edge from $0$ would contradict maximality, and one from an interior point would cross $(0,i)$. Thus the graph splits at $i$ as a concatenation of shorter intervals. Use induction, and restore the outer edge if needed.

The induction can be carried out with one formula taking a finite graph code as parameter. Therefore it is uniform in the finite length. There are countably many graphs, so one may bound their least thresholds together below $\lambda$ and take a single cut working for every graph.

## 6. Extraction and remaining issue

For $n\ge3$ apply (4) to the graph on the first $n-1$ vertices, deleting edges into the very last vertex of the original graph since they cannot serve as first pairs of triples. The empty parameter with no incoming edges has true antecedent, witnessed by the two marks $\kappa,\lambda$ with no edges. This yields a history ending in $\lambda,\nu$ for the desired graph, with first point $\kappa$. Use the selected maps in that history. All hypotheses of [S §3.1][S] hold for the required triples. That proof takes just the selected rows, the identity and the marked cuts. Its rank estimate treats each selected row individually at every mark and its product estimate uses the algebra generated by precisely those rows. There is no appeal to a missing triple. It therefore gives $F_G$. With fewer than three marks a chain of cuts already suffices.

**All bare triples can be included.** Adjoin the consecutive edges to any noncrossing graph, which preserves noncrossing. The resulting table has every consecutive triple. By [the consecutive-triple calculation][B] this gives all bare triples. Indeed if rows $x,y$ give $a\to b\to c$ and $b\to c\to d$, the rows $y*x,(y*y)*x$ give $a\to c\to d$ and $a\to b\to d$ by transport. Induct on the span between first and third marks, taking an intermediate mark strictly between the first two or the last two. Only pairs among the first $n-2$ marks can require an interval test. In particular a triangle on the first three marks together with consecutive edges suffices for $F(5)$. This observation makes no claim of an interval estimate on an extra row produced by transport.

For instance, the two operations supply arbitrarily long paths together with **all** edges from the first point, or a chain of triangles sharing vertices, or arbitrary nested intervals. They exclude the pair $(0,2),(1,3)$. The issue in moving beyond this result can be seen directly in (5). The retained prefix can prescribe all edges into the new point $z$, but it cannot demand another edge from that same prefix into a vertex strictly after $z$. The outer-edge argument can add such a requirement only from its own first point to its last. Consequently this result leaves the unrestricted implication $D^-\Rightarrow F$ open. It gives no new lower bound and has not been checked in Lean.

[S]: ../variable-prefixes/single-maps.md
[V]: ../variable-prefixes/README.md
[B]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
