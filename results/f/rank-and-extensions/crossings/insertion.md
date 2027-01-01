> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/insertion.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Arbitrarily long noncrossing tails after a fixed complete prefix

28 December 2026 · Paper proof · [Array comparison][K] · [Noncrossing graphs][N] · [Crossing obstruction](crossing.md)

## 1. Statement and reflection comparison

Use $A(n)$ for the [cofinal rank arrays][V] and $I(n)$ for the [single-map arrays][I]. For a finite ordered graph $G$ let $I_G$ impose the same conditions as $I$ on its ordered list of marks, requiring a map for a triple precisely when its first two marks are an edge. Edges into the very last mark are irrelevant. A graph is noncrossing if it has no two edges $(p,t),(q,b)$ with $p<q<t<b$.

For $k\ge0$ let $\Gamma_k$ be a single assertion quantifying over all finite ordered graphs on $N\ge k+3$ vertices. Require $I_G$ whenever the edges left **after removing the first $k$ vertices and the very last vertex** are noncrossing. Equivalently, require the first $k$ marks to be connected to all later marks, including one another, and prescribe any noncrossing graph on the remaining marks before the last. Dropping some required edges costs nothing. Different graphs can have different witnesses.

**Theorem.** ZFC proves uniformly for $k\ge0$
$$
 \begin{aligned}
 A(k+3)&\Longrightarrow
    \exists D\ (V_D\models\mathrm{ZFC}+\Gamma_k),\\
 \Gamma_k&\Longrightarrow I(k+4),\\
 I(k+4)&\Longrightarrow
    \exists c\ (c\text{ inaccessible and }V_c\models\mathrm{ZFC}+A(k+2)).
 \end{aligned}                                                         \tag{1}
$$
The second implication takes a triangle on the three vertices before the last after deleting the first $k$. The third is [the crossing theorem §4](crossing.md). We prove the first. In particular for $n\ge3$ we get
$$
   A(n)\Longrightarrow \exists D\ (V_D\models\mathrm{ZFC}+I(n+1)).
 \tag{2}
$$
In the case of (2) the new mark can be inserted between the third-last and second-last marks of a given $A(n)$ array, retaining every original mark.

For a sentence $E$ write $T_E=\mathrm{ZFC}+E$ and $R$ for uniform arithmetic $\Sigma^0_1$ reflection. For each fixed $k$ we get over PA
$$
 R(T_{A(k+3)})\ \Longrightarrow\ R(T_{\Gamma_k})
 \Longrightarrow\ R(T_{I(k+4)})\ \Longrightarrow\ R(T_{A(k+2)}).
 \tag{3}
$$
The first and third implications are strict when their respective left theories are consistent. No strictness is claimed for the middle implication. In particular $R(T_{I(n+1)})$ lies strictly between $R(T_{A(n)})$ and $R(T_{A(n-1)})$ for $n\ge3$, assuming consistency of $T_{A(n)}$.

Indeed a fixed proof of the asserted transitive rank model gives a proof of reflection for the smaller theory by set satisfaction, soundness of the proof calculus and correctness of arithmetic in that rank. To transfer reflection in PA one can also translate proofs by the ZFC derivation of the smaller axiom, which follows from the rank model by upward absoluteness of the witnesses. For $\Gamma_k$ every finite graph is in the full rank and each existing witness persists. If the reverse reflection implication held over PA in either rank-model step then the stronger theory would prove its own consistency, contrary to the second incompleteness theorem. These are fixed-index comparisons. The [equivalence for the two recursive unions](crossing.md) is compatible with (3).

## 2. Rank maps and cuts

A map for inaccessible $a<b<c$ is elementary
$$
 u:V_{r_u}\longrightarrow V_{s_u},\quad b<r_u<c<s_u,\quad
 V_{r_u},V_{s_u}\models\mathrm{ZFC},\quad
 \operatorname{crit}(u)=a,\quad u(a)=b,\quad u(b)=c.
$$
Use full ranks and set satisfaction. For $w<b$ let $P_w(a,b,c)$ say there is a family of such maps with sources cofinal in $c$ and a common value at $w$. Let $P$ require all $P_w$, and $D^-(a,b,c)$ require that for each $w<b$ some map $u$ has $u(w)<r_u$. We use $P\leftrightarrow D^-$ in ZFC and in any full ZFC rank by [K §2.1][K]. The forward direction alone follows by choosing a source above the family's common value.

Fix an $A(k+3)$ array with marks
$$
                  \vec a=(a_0,\ldots,a_{k-1}),\quad
                  \kappa<\lambda<\nu ,
$$
where all members of $\vec a$ are below $\kappa$. Thus every marked triple satisfies $P$, with targets required below the next mark after its endpoint if there is one. In particular $D^-(\kappa,\lambda,\nu)$ holds and
$$
            V_\nu\models D^-(a_i,\kappa,\lambda)\qquad(i<k).           \tag{4}
$$
For (4), maps of target height below $\nu$ belong to that rank, and the individual map tests are absolute.

We recall the cut facts of [N §2][N] and the precise uses of parameters. In $V_\nu$ choose $g:\lambda\to\lambda$ such that whenever $p<\kappa$ is inaccessible and $w<\kappa$ with $P_w(p,\kappa,\lambda)$ false there, every corresponding map $v$ there satisfies $r_v<g(v(w))$. For a fixed value $v(w)$ each failing pair has bounded sources, by Collection. There are at most $\kappa$ pairs, so regularity gives $g$.

For threshold $\tau<\lambda$, take
$$
 \max(\kappa,\tau)<t_0<t_1<\lambda,\qquad V_{t_i}\prec V_\lambda,
 \qquad j(t_1)<r_j
$$
for a map $j$ for $(\kappa,\lambda,\nu)$. Such cuts exist by cofinality of elementary cuts in the inaccessible $V_\lambda$ and $D^-$. Put
$$
 R_i=j(t_i),\quad D_i=j(R_i),\quad R=R_1,\quad D=D_1,\quad
 U=j|V_R:V_R\to V_D.
$$
We have $\lambda<R_0<R<r_j<\nu<D_0<D$, $V_{R_i}\prec V_\nu$ and all these cut ranks satisfy ZFC. For $g(w)<t_0$ we have
$$
                   V_D\models P_w(\kappa,\lambda,\nu).                \tag{5}
$$
Otherwise the bound for $g$, transferred from $V_R$ by $U$, applies to $H=j|V_{R_0}$ in $V_D$ at $w$, giving $R_0<U(g)(H(w))=j(g(w))<R_0$.

**Fixed initial marks.** The key extra resource at every cut is
$$
                 V_D\models P(a_i,\lambda,\nu)\qquad(i<k).            \tag{6}
$$
Indeed $V_R\prec V_\nu$ gives (4) in $V_R$ and $U$ fixes all the $a_i$. Transfer (4) and use $D^-\Rightarrow P$ inside $V_D$. In particular the input to a family in (6) can be chosen after the rest of the construction.

Let $\mu=\{B\subseteq\kappa:\kappa\in U(B)\}$ and $W=U(\mu)$. These are normal measures on $\kappa$ and $\lambda$, since the ranks are full and include all required subsets and sequences. For fixed formulas use the two rules
$$
 V_D\models\Theta(\kappa,\lambda,\nu,\vec a)
 \Longrightarrow
 \{z<\lambda:V_D\models\Theta(z,\lambda,\nu,\vec a)\}\in W,           \tag{7}
$$
$$
 \{z<\lambda:V_\nu\models\varphi(z,\lambda,p)\}\in W
 \Longleftrightarrow\ V_D\models\varphi(\lambda,\nu,p)
                   \qquad(p\in V_\lambda).                          \tag{8}
$$
For (7) take $X=\{z<\kappa:V_R\models\Theta(z,\kappa,\lambda,\vec a)\}$. Since $U(\vec a)=\vec a$, we have $\kappa\in U(X)$, so $X\in\mu$ and $U(X)\in W$. Finite graph codes are fixed as well. For (8) first take $p\in V_\kappa$ and $B_p=\{z<\kappa:V_\lambda\models\varphi(z,\kappa,p)\}$. Then $B_p\in\mu$ iff $V_\nu\models\varphi(\kappa,\lambda,p)$, by $U(p)=p$ and $\kappa\in U(B_p)$. The latter truth is the same in $V_R$. Transfer the resulting universal assertion on $p\in V_\kappa$ in $V_R$ by $U$, obtaining (8) even when $p$ has rank above $\kappa$. The low-parameter formula in (7) will quantify over all histories, while the parameter in (8) can be a particular long history.

At any fixed threshold there is a cut of least target height $D$. Every cut for a higher threshold has target height at least that high, so witnesses from the least target persist by upward absoluteness. No general preservation of truth between those target ranks is needed.

## 3. Histories

As in [N §3][N], a history consists of a finite ordered graph of inaccessible marks and the following data. At each mark $d$ take limit ordinals $\ell_d<h_d<d$ with $\ell_d$ above the preceding mark and the rank of the whole preceding history. For each edge $(a,b)$ and every mark $c>b$ store a family $\mathcal U_{ab,c}$ witnessing $P_{h_b}(a,b,c)$ with common value $\gamma_{ab,c}<\ell_c$. Store also a member $u$ with
$$
                         \ell_c<r_u,\qquad \sup u\,''b<h_c.
$$
Require that for **every** member $v$ and intervening mark $b<d<c$ there exist
$$
 X\prec V_{s_v},\qquad v\,''V_b\subseteq X,\qquad d,c\in X,\qquad
                       \sup(X\cap d)<\ell_d.                          \tag{9}
$$
The substructures can depend on $d$ and need not be stored. These conditions are upward absolute between full ZFC ranks containing the history. The histories can be coded by successive records containing only incoming edges. Adding an incoming edge to the last point of a prefix changes its code by at most finite rank overhead, or one can raise the next cutoff when reselecting representatives there. The selected maps alone witness $I_G$ since all earlier targets are bounded by the next cutoff.

**Initial history.** There is such a history through $\vec a,\kappa$ belonging to $V_\lambda$ which extends through $\lambda$ inside $V_\nu$, with all edges from $\vec a$ to all later marks. Here is the verification, since having the history below the next mark is important. For each triple ending at $c\le\lambda$ and each input, a cofinal family can be chosen with rank below the next original mark $c^+$, where $\lambda^+=\nu$ in this notation. Indeed select one map per demanded source bound, with targets below $c^+$ as given by $A(k+3)$. The selected set has size at most $c$ and bounded rank below the inaccessible $c^+$. For each member and each intervening mark $d$ take an elementary substructure as in (9) of size $b$ by downward Löwenheim–Skolem, initially imposing no cutoff bound. This uses $|V_b|=b$. For each family thin to a single value of $\sup(X\cap d)$ at each intervening mark in turn. Each value is below $d$ by regularity, and $d<c$, so some value retains cofinal sources. The finitely many thinnings are compatible.

Process the marks from left to right. At $d$, a family whose second mark is below $d$ and endpoint is at least $d$ has already been prepared at its second mark. Choose $\ell_d$ above the previous history, the preceding mark, the thinned suprema at $d$, and the fixed images for all families ending there. Select representatives ending at $d$ with source higher than $\ell_d$, then choose $h_d$ above $\ell_d$ and their finitely many suprema. All these choices fit below $d$ by regularity. Now prepare the families whose second mark is $d$, using the input $h_d$ and the thinning just described. Only the families ending at a mark are stored at that mark. This proves the initial assertion with the required rank bounds.

**Induction assertion.** Let $p$ consist of a history beginning with $\vec a$ as universal initial vertices and a prescription of incoming edges from that history into the next vertex. The prescription includes all of $\vec a$. In the following formulas every new mark gets incoming edges from all members of $\vec a$ by default. At the very last mark, edges with no later endpoint can be freely added or omitted. All further incoming edges must be as specified.

Let $\varphi(z,\xi,p)$ say that the history extends by $z$ with its prescribed incoming edges, the extended history belonging to $V_\xi$, and then by $\xi$ with just the default incoming edges. The fixed list $\vec a$ can be included in $p$. For a graph $G$ on $0,\ldots,m$ with $m\ge1$, let $\Psi_G(z,\xi,\zeta,p)$ assert an extension by
$$
                      z=z_0<z_1<\cdots<z_m=\xi<\zeta
$$
with the prescription into $z$, the graph $G$ on $z_0,\ldots,z_m$, and only the default remaining edges. Require the history through $\xi$ to be in $V_\zeta$. In particular every edge into $\xi$, including each default edge, now requires a family ending at $\zeta$.

For each noncrossing $G$ we show that a threshold $\tau_G<\lambda$ suffices for **all** cuts at or above it to satisfy
$$
 V_D\models\forall p\in V_\kappa\quad
 \big((V_\nu\models\varphi(\kappa,\lambda,p))
          \ \Longrightarrow\ \Psi_G(\kappa,\lambda,\nu,p)\big).        \tag{10}
$$
Only parameters of the prescribed form are tested, with the same fixed $\vec a$. All these formulas are fixed first-order formulas with finite graph codes, so (7) applies to the entire universal assertion.

## 4. Proof by recursion on the graph

**Two vertices without an edge.** Take a least-target cut at threshold $g(0)+1$. By (5) and (7) there is an unbounded set of inaccessible $t\in(\kappa,\lambda)$ such that $P_0(t,\lambda,\nu)$ holds in this target. These witnesses persist at every later threshold.

Fix a cut at or above this threshold and an applicable $p$ with true antecedent in (10). Choose a witnessing history through $\kappa,\lambda$ in $V_\nu$. Choose one of the above $t$ above $\kappa$ and all the finitely many common values $\gamma_{ab,\lambda}$. Raise $\ell_\lambda$ above $t$, reselect representatives ending at $\lambda$ with higher sources, and raise $h_\lambda$ above their suprema. All this can be done inside $V_\nu$. No family whose second mark is $\lambda$ has yet been selected.

For every old edge $(a,b)$ with $b\le\kappa$, thin its family ending at $\lambda$ to a common bound $\rho<t$ for the suprema of elementary substructures at $t$, using exactly the argument for (9). Indeed $b<t<\lambda$, so both regularity estimates apply. This auxiliary thinning can be performed inside $V_\nu$ without changing the stored family at $\lambda$. Choose a map $v$ for $(t,\lambda,\nu)$ in $V_D$ with source high enough to contain all the data, including the thinned families. This uses $P_0(t,\lambda,\nu)$. The tests of these actual witnesses are absolute to the source rank, taking its height above all required data.

Apply $v$ to the thinned families **as sets**. The images of $a,b,h_b$ and $\gamma_{ab,\lambda}$ are unchanged since all are below $t$. The image families have cofinal sources in $\nu$ and satisfy the same previously imposed substructure tests. The new intervening mark $\lambda=v(t)$ has bound $\rho<t<\ell_\lambda$ since $v(\rho)=\rho$. This supplies the required families at $\nu$ for all edges into marks at most $\kappa$.

Now for each $i<k$ use (6) in $V_D$ at the newly chosen input $h_\lambda$. This supplies the remaining families, for $(a_i,\lambda,\nu)$, with no intervening mark. Choose $\ell_\nu$ above the preceding history and all the common values, select the representatives, and take $h_\nu$ above their suprema. All choices are in $V_D$. This proves the base of (10).

**Adding the outer edge.** Suppose (10) holds for $G$ and add the edge $(0,m)$. In a least-target cut at threshold $\tau_G$ choose a witness for each applicable $p\in V_\kappa$. The antecedent is evaluated in the same $V_\nu$ at every cut. These choices have at most $\kappa$ different cutoffs $h_\lambda(p)$. Raise the threshold above all $g(h_\lambda(p))$, using regularity. The original histories persist. At every new cut, (5) supplies the family for $(\kappa,\lambda,\nu)$ at the unchanged $h_\lambda(p)$. Add the edge at $\lambda$, retaining all default edges, and raise $\ell_\nu$, reselect representatives and raise $h_\nu$ as needed. This supplies (10) for the new graph.

**Concatenation.** Suppose (10) holds for $G,H$ and identify the last vertex of $G$ with the first of $H$. Take any cut above both thresholds. Applying (7) to the whole assertion (10) for $H$, with $\vec a$ fixed, gives for $W$-many $z<\lambda$ the assertion in $V_D$
$$
 \forall q\in V_z\quad
  \big((V_\nu\models\varphi(z,\lambda,q))
          \ \Longrightarrow\ \Psi_H(z,\lambda,\nu,q)\big).
$$
For an applicable $p$ use $G$ and remove the last two stages $\lambda,\nu$. Let $q$ be the retained history with the incoming edges of $\lambda$ prescribed at its next vertex, including the default edges. The rank bound at $\lambda$ gives $q\in V_\lambda$. The two deleted stages witness $V_D\models\varphi(\lambda,\nu,q)$, so (8) gives $W$-many $z$ with $V_\nu\models\varphi(z,\lambda,q)$. Intersect with the previous set and the final segment on which $q\in V_z$. The resulting $\Psi_H$ extension at $z$ gives exactly the concatenation, retaining the default edges also at vertices strictly later than $z$. Both deleted stages may be replaced.

These operations generate every finite noncrossing graph with at least two vertices. To see this, remove the outer edge if present. On $0,\ldots,m$ with $m\ge2$ take the greatest remaining neighbor $i$ of $0$, or $1$ if there is none. No edge joins a point strictly before $i$ to one strictly after $i$, by maximality or by crossing $(0,i)$. Split at $i$ and use induction on the shorter intervals, then restore the outer edge. This completes (10).

## 5. One rank for all graphs

Bound all the thresholds together below $\lambda$ by regularity and countability of the finite graph codes. Take a single cut at this bound. Apply (10) with $p$ the initial history through $\vec a$ prescribing all its incoming edges into $\kappa$. Section 3 supplies the antecedent. For $k=0$ use the empty history. We obtain all the graph configurations with first $k$ marks $\vec a$, next mark $\kappa$, and final marks $\lambda,\nu$ in this same $V_D$. The selected maps and witnesses are tested there, and the finite graph codes are the same in the full rank. Thus $V_D\models\Gamma_k$. This proves (1).

The result limits the benefit of relaxing the requirement on the tail while keeping an arbitrarily large complete initial part. Even the triangle case already gives the crossing bound at the preceding index. It does not identify the strength of F itself. All arguments here are on paper and rely on the cited rank and arithmetic comparisons.

[I]: ../../variable-prefixes/single-maps.md
[V]: ../../variable-prefixes/README.md
[K]: ../spectrum.md
[N]: ../noncrossing.md
