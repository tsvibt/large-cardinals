> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/local-maps.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# The obstruction uses only the realized levels

28 December 2026 · Paper proof · [Rank crossing](crossing.md) · [Closure under products](products.md)

## 1. Why weaken the representation

Could one evade the crossing calculation by omitting generators, taking products with unmarked intermediate levels, or letting the full target ranks of different generators overlap? The following test uses only a few evaluations of rows of the final table. It does not require agreement of the supporting maps away from those evaluations.

In ZFC let $F_{\rm loc}(N)$ be $F(N)$ with the extra condition below. Recall that F uses a finite nonempty left-distributive algebra with $e*x=x$, $x*e=e$, and total preorder $x\le y$ iff $L_x^3(y)=e$ where $L_x(y)=x*y$. The quotient levels are denoted $\delta(x)$ and $x(\delta(y))=\delta(x*y)$. The ordinary levels are those strictly below $\delta(e)$. For $N$ increasing ordinary marks each triple $a<b<c$ has a row with
$$
                \delta(x)=a,\qquad x(a)=b,\qquad x(b)=c .
$$
For each further mark $d$ some such row must send **all** realized levels below $c$ below $d$. We may use the nearest further mark.

Identify the ordinary levels in order with any increasing list of ordinals. The extra condition is that for every triple with a further mark there is a row meeting the nearest-bound test that also has the following property. For each realized $a\le w<c$ there is an elementary map
$$
 E_w:V_{w+\omega}\longrightarrow V_{x(w)+\omega},\qquad
 \operatorname{crit}(E_w)=a,\qquad
 E_w(i)=x(i)\quad(i\le w\text{ realized}).                              \tag{1}
$$
Here $V_\alpha$ denotes the full rank. The two heights in (1) need not satisfy ZFC. The witnesses may depend on $w$ and need not agree even on their common rank domains, except for the specified actions and critical point. We assume no inaccessibility of any label, and no embedding hypothesis on triples ending at the very last mark. This is a set-theoretic strengthening of the finite problem.

**Theorem.** For $N\ge6$,
$$
 F_{\rm loc}(N)\quad\Longrightarrow\quad
 \exists c\ (c\text{ inaccessible and }V_c\models\mathrm{ZFC}+A(N-3)).
                                                                         \tag{2}
$$
Here $c$ may be taken to be the penultimate mark and $A$ is the [cofinal-array hypothesis][V]. Conversely $I(N)$ implies $F_{\rm loc}(N)$ by [the one-map construction][I] and [the product theorem, §3](products.md). For that implication just the chosen generators already suffice. The product theorem shows why the lower comparison applies even if the final interval witnesses are complicated products of rank-map generators.

## 2. The three tests at a crossing

Take marks $p<q<t<b<c<d$. We need only the interval rows
$$
              X:p\to t\to b,\qquad Y:t\to b\to c,\qquad Z:q\to b\to c
$$
with bounds $c,d,d$ respectively. All first five marks are inaccessible. Indeed for a trajectory $a\mapsto b'\mapsto c'$ use (1) at $w=b'$. Its critical point is inaccessible and both images are inaccessible, by [the full-rank argument in §3](products.md). This argument uses only the specified critical point and the action on $a,b'$. In detail the critical point is a limit above $\omega$, and all of $V_a$ is fixed pointwise. Any cofinal map from a smaller rank to $a$ would be in the domain and would retain its values and domain while the claimed supremum changed. This excludes singularity and failure of strong limit by Choice. Both source and target have enough ranks to compute inaccessibility at the displayed ordinals, so elementarity gives the claim. In the same way an inaccessible realized $w$ is sent to an inaccessible $x(w)$ whenever we use (1). The tested rows are strictly increasing on the realized inputs in their tested intervals, by (1) at the larger input and fixation below the first move.

Now put
$$
 h=X(q),\quad l=X(h),\quad m=Y(l),\qquad
 f=Z(t),\quad g=Z(f).
$$
The inequalities are
$$
               t<h<b<l<c<m<d,\qquad b<f<c<g<d .
$$
For instance $h$ is realized by a product, so $X$ is obliged to act at $h$ and $l$ is realized too. Then $Y$ must act at $l$. All five new ordinals are inaccessible. Apply (1) at $h,l,f$ and denote the three maps by $A^+,B^+,C^+$. Restricting to the indicated ranks gives
$$
 A:V_h\to V_l,\qquad B:V_l\to V_m,\qquad C:V_f\to V_g.
$$
These are maps for $(p,t,b),(t,b,c),(q,b,c)$ in the sense of [the rank crossing](crossing.md). Since $A$ has graph in $V_{l+\omega}$, we can use the whole graph
$$
                B^+(A): V_{B(h)}\longrightarrow V_m.
$$
It is a map for $(p,b,c)$, including the required height inequalities by $t<h<b$. To justify this use of $B^+$, elementarity of $A$ between the two set structures is absolute in $V_{l+\omega}$. One can compute the satisfaction test formula by formula using finite assignments (the relevant set domains have limit inaccessible height). The graphs, assignments and satisfaction relations fit within a fixed finite rank increment above $l$. The corresponding target facts are absolute in $V_{m+\omega}$.

The equalities $A(q)=h$ and $C(t)=f$ place both tests **at** their new source heights. In particular neither graph need reach the indicated point in the strict sense of [the earlier single-test lemma][K]. We give the argument for this boundary case next.

## 3. Comparing heights including equality

Suppose $a<z<b<c$ are inaccessible. Take maps $u,v$ for $(z,b,c),(a,b,c)$ respectively, between full ZFC ranks as in [K §1][K]. Suppose
$$
              s_v\le s_u,\qquad v(i)<r_v\quad\text{for every }i<z.
$$
Then
$$
              V_{r_u}\models D^-(a,z,b),\qquad
              V_{s_u}\models D^-(a,b,c).                               \tag{3}
$$
Indeed $V_z\prec V_b$ by $u$. Given $i<z$, choose $\max(a,i)<j<z$ with $V_j\prec V_z$. Such $j$ are cofinal by closing small ranks under witness bounds in the inaccessible $V_z$. Thus $V_j\prec V_b$ and $v(j)<r_v$. Restrict $v$ to
$$
                       V_{v(j)}\to V_{v(v(j))}.
$$
This is a map for $(a,b,c)$ reaching $i$. The source is elementary in $V_c$ by transfer, the target satisfies ZFC by relativization, and $v(v(j))<s_v\le s_u$. Its graph therefore belongs to $V_{s_u}$. Transfer the existence of such a map back by $u$ separately for each $i<z$, using fixation of $a,i$. This gives the first assertion of (3), and transferring the full statement forward gives the second.

Write $K(b,c)=\{a<b:D^-(a,b,c)\}$, where $D^-$ means that for each input below $b$ some map reaches that input. Return to §2.

* If $g\le m$, apply (3) to $u=B,v=C$ at $z=t$, since $C(t)=f$. This puts $q$ in $K(b,c)$ inside $V_m$.
* If $m<g$, apply (3) to $u=C,v=B^+(A)$ at $z=q$. Indeed $B^+(A)(q)=B(h)$ since $B$ fixes $q$. This puts $p$ in $K(b,c)$ inside $V_g$.

Either way the smaller source in (3) is below $c$, so $V_c$ already sees a $D^-$ triple. The calculation uses neither the substructure bounds of $I$ nor a source taller than every earlier target. The extra $\omega$ in (1) lets the source contain an earlier graph at the exact height of its target.

## 4. Counting and consequences

Fix the last four marks $t<b<c<d$ of $F_{\rm loc}(N)$. For every $p<q<t$ among the marks perform §2. Among the resulting finitely many $B,C$ choose one $U$ with greatest target height, and let its critical point be $j$. All these maps have the same two images $b,c$. Upward absoluteness of the existing witnesses gives
$$
            V_{s_U}\models |K(b,c)|\ge N-5.
$$
Indeed every pair in the list of $N-4$ marks below $t$ has at least one endpoint in this set, leaving at most one omission. Transfer the **count** by $U$ to obtain $V_{r_U}\models |K(j,b)|\ge N-5$. By [K §§2–3][K] that rank satisfies $A(N-3;j,b)$. Since $r_U<c$, its witnesses remain valid in $V_c$. This proves (2).

The same calculation handles a directed path in place of $(t,b)$. Let $p=u_0<u_1=t<\cdots<u_k=b<u_{k+1}=c<d$, with $p<q<t$. Use rows on each consecutive triple of the path, with the next mark as bound or a smaller bound, and $Z:q\to b\to c$ as before. Begin with $X$ on $(p,t,u_2)$ and the map from §2 with target height $X^2(q)\in(u_2,u_3)$. Given the current target height $l'\in(u_{i+1},u_{i+2})$, it is an inaccessible realized level. Apply the row on $(u_i,u_{i+1},u_{i+2})$ at $l'$. Its image is realized, inaccessible, and in $(u_{i+2},u_{i+3})$, taking $u_{k+2}=d$. Apply the map with the extra $\omega$ levels to the preceding graph. The result is a map for $(p,u_{i+1},u_{i+2})$ sending $q$ to its source height, since the transporter fixes $q$. At the final step compare with $Z$ using $u_{k-1}$ in place of $t$ in the definition of $f$. This gives the same two alternatives as §3. Thus the vertex cover argument of [crossing.md §4](crossing.md) applies to such tested pairs as well, provided the required interval bounds and (1) are available.

For the scheme comparison let
$$
 \begin{aligned}
 S&=\mathrm{ZFC}+\{A(n):n\in\mathbb N\},\\
 J&=\mathrm{ZFC}+\{I(n):n\in\mathbb N\},\\
 L&=\mathrm{ZFC}+\{F_{\rm loc}(n):n\in\mathbb N\}.
 \end{aligned}
$$
These three theories prove the same theorems. The comparisons are uniform, with fixed finite index shifts. Small cases can be obtained by discarding marks, since the original nearest-bound test suffices for any larger bound. In particular
$$
                   \mathrm{PA}\vdash R(S)\leftrightarrow R(J)
                                            \leftrightarrow R(L)
$$
where the display denotes the pair of reflection equivalences, by primitive recursive replacement of axioms as in [crossing.md §5](crossing.md). ZFC also proves the equivalence of the three corresponding single universal assertions.

In particular, assuming consistency of $\mathrm{ZFC}+D^-$, that theory cannot even prove $F_{\rm loc}(6)$, since (2) would supply a rank model of itself. A proof of ordinary F from that theory using the old raw-tree algebra would have to escape the closure result [products.md](products.md) somewhere. For quotients see [the lifting lemma](quotients.md) and [the equational comparison](equations.md). The argument places no such restriction on arbitrary finite tables.

[V]: ../../variable-prefixes/README.md
[I]: ../../variable-prefixes/single-maps.md
[K]: ../spectrum.md
