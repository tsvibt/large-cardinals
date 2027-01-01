> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-one-column-referee.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Referee note on one-column copying

27 December 2026

**Verdict.** The new upper argument for the one-column principle $C$ survives my checks on paper. I used the tree construction in [the upper audit, U1–U2][U]. The argument requires no lower-bound interpretation. The proposed obstruction to deriving $C$ from $E_{\rm sch}$ is conditional on the earlier interpretation and forcing proofs. I did not independently reprove those imports.

Here $C$ asks for $n$ moves over the same increasing list $S_0,\dots,S_n$ of ordinary levels, in a finite left-distributive table with left identity and right zero $e$ and the total preorder $L_x^3(y)=e$. Starting at $w=S_n$, a row $P$ at $S_0$ must satisfy $w<P(S_0)$ and $P^2(w)<\infty$. For each $j=1,\ldots,n$ a competing row at $S_0$ must agree with $P$ through $S_{j-1}$ and take $P(S_{j-1})$ at most to $P(S_j)$. Update $w$ to $P^2(w)$. The rank conditions below are only proof devices.

## Checks on the upper bound

Write $B^-$ for inaccessible $\kappa<\lambda<\alpha<\nu<\beta$ with an elementary $u:V_\alpha\to V_\beta$ of critical point $\kappa$, $u(\kappa)=\lambda$, $u(\lambda)=\nu$, and $\theta=\sup u\,''\lambda<\alpha$.

**The central label.** For every $\gamma<\lambda$ one can close a larger rank below $\lambda$ under witnesses for all formulas over the set $V_\lambda$. Iterate the witness bounds countably often, using $|V_\zeta|<\lambda$ for $\zeta<\lambda$ and regularity. Thus cofinally many $V_\eta\prec V_\lambda$ transfer to $V_{u(\eta)}\prec V_\nu$ using set satisfaction. Their union gives $V_\theta\prec V_\nu$. Also $\theta>\lambda$ because $\kappa+1<\lambda$.

Choose $\theta<r<\alpha$ and $s=u(r)$. Then $\nu<s<\beta$ and $r<\nu$. The mask $u\,''r$ and child rule $y\mapsto u(y)$ give an actual tree of width $s$. Here are boundary details I checked.

* At width $t\le s$ let $q_t$ be the order type of the mask below $t$. Then $t\le u(q_t)$. For $t>\kappa$, equality $q_t=t$ would force $\lambda,\nu<t$ in turn, impossible since $q_t\le r<\nu$. The first move is $\kappa$ and its trajectory reaches the marker in at most three steps.
* For the proper prefixes the rule is $y\mapsto R_t u(y)$ on the trees of width $q_t$. Evaluation at $u(i)$ for $i<q_t$, first moves and mask intersections follow by elementarity and clipping. At $q_t$ both sides of the evaluation identity saturate. Products are preserved by elementarity and restriction. For $v<t$ the equality $R_v u(y)=R_v u(R_{q_v}y)$ follows from $v\le u(q_v)$, including $q_v=q_t$. Surjectivity supplies all inputs to the shorter rule. At $v\le\kappa$ each tree at width $v$ is fixed individually. The case $v=\kappa$ uses the bounded-tree argument in U2. This also gives the required raw children for the initial-segment masks at $\kappa<t\le\lambda$.
* The root over the well-founded children is well founded. It was constructed externally. Since $s<\beta$ the entire family of trees of width $s$ belongs to $V_\beta$ and agrees there by U1–U2. The target therefore contains the root even though the whole map $u$ need not belong to it.

**Transport.** For a marked triple $a<b<c$ require a tree $A$ of width strictly between $c$ and the next mark (only a lower bound for the final mark), with trajectory $a,b,c,\infty$. Require $\delta=\sup A\,''b$ to lie strictly between $b$ and $c$, with $V_\delta\prec V_c$ and ordinary outputs throughout $[0,\delta)$. These tests are absolute for witnesses inside an inaccessible rank. The central label satisfies them at $(\kappa,\lambda,\nu)$ with $\delta=\theta$.

For increasing lists of inaccessibles ending at $\kappa,\lambda$ in $V_\alpha$, append $\nu$ in $V_\beta$. Old widths are below $\alpha<\nu$. For old $p,q<\kappa$ apply $u$ to the witnesses for $(p,q,\lambda)$ and $(p,\kappa,\lambda)$ to cover $(p,q,\nu)$ and $(p,\lambda,\nu)$. For $(p,\kappa,\nu)$ use a second elementary $k:V_\alpha\to V_\sigma$ of critical point $\lambda$ with $k(\lambda)=\nu$ and inaccessible $\sigma<\beta$. Indeed, for each inaccessible $\kappa<\gamma<\lambda$, the restriction $u|V_\gamma$ and its target rank lie in $V_\alpha$ since $u(\gamma)<\theta<\alpha$. Transfer existence for every such $\gamma$ by $u$ and instantiate at $\alpha$ in $V_\beta$. The $k$-images are verified first in $V_\sigma$, then in $V_\beta$. Transfer existence of the enlarged list back by $u$, starting the induction with two marks. This uses one first-order predicate on lists.

**The potential gap at the unmarked input.** Take a fresh block $w<b<t<c<d<M_n<N_n<\cdots<M_1<N_1$ and use $A$ for $(S_0,b,c)$. Its properties give $A^2(x)<d$ for $x<b$. They do not ensure $A(t)<d$. In $V_c$ the tree for $(S_i,b,t)$ witnesses existence of a tree with trajectory $S_i,b,t_i,\infty$ for *some* $t_i>b$, since its width is below $c$. Only $S_i,b$ are parameters. Reflect to $V_\delta$ to obtain $t_i<\delta$ and a tree $Z_i$. Elementarity back up with these witnesses verifies legality in $V_c$, where the tree computation is absolute. This avoids assuming $\delta$ inaccessible. Now $A(t_i)<d$.

Pad to a common width. With $Y_i$ for $(c,M_i,N_i)$, the row $R_i=Y_i*(A*Z_i)$ starts at $A(S_i)$ and takes it to $M_i$, then to $Y_i(A(t_i))<N_i$. Put $D_i=R_1\cdots R_i$ in composition order, $D_0=1$, and transport $A$ by $D_i$ to get a single row $P_i$. Each $D_i$ fixes through $b$ and $P_iD_i=D_iA$. The nested bounds $N_i<M_{i-1}$ ensure visibility through $M_{i+1}$ for $i<n$ and through $d$ for $i=n$. Thus $P=P_n$ and $P_i$ agree through $S_i$, and for $i<n$,
$$
 P_i(P(S_i))=D_iA^2(S_i)<D_i M_{i+1}=P(S_{i+1}).
$$
Moreover $P^2(w)=D_n A^2(w)<N_1$, so the next block works. Adjoin cuts for the initial levels and take the finitely generated algebra of all chosen trees and $e$. Finiteness is U1. The three-step bound at first moves propagates under products by $(x*y)^3(d(x*y))=x(y^3(d(y)))$. Hence the preorder of the finite algebra really recovers the realized first moves. No assertion about every realized level below $c$ follows from this proof.

**Calibration.** The stronger hypothesis $B$ of the F upper draft additionally gives inside $V_\beta$ cofinally many inaccessible source heights below $\nu$ with maps having the same two images and a common restriction $h$ to $V_\lambda$. Regularity gives $\sup h\,''\lambda<\nu$. Choose a source height above that supremum. This proves $V_\beta\models\mathrm{ZFC}+B^-$. Consequently the sufficient theories separate in arithmetic reflection assuming consistency of the stronger one. This comparison alone does not separate $C$ from F.

## The obstruction for the scheme

Let $E_m=\mathrm{ZFC}+e(m)$, where $e(m)$ is the embedding assertion of the uniform reflection note, and $E_{\rm sch}=\bigcup_{m\ge1} E_m$ in the sense of taking all these axioms. Lower levels follow from higher levels.

The [two-copy argument][L] uses the entire earlier chain only through an upper bound $w$ on its coordinates. Monotonicity and $P^2(w)<\infty$ keep both copies visible, and the competing rows are precisely the required position witnesses. Starting with the same base one prepends an edge after copying. Copying twice gives the common continuation from the two anchors by edge composition. Truncating the list retains these estimates. I found no later use of arbitrary marked triples in the [graph and envelope construction][G]. This supports the proposed replacement of F by $C$ in that argument.

The Gödel step needs only **for each fixed standard $m$** a proof
$$
 \mathrm{ZFC}+C\vdash\operatorname{Con}(E_m).
$$
The proposed interpretation and fixed-level forcing argument would give this. Any one proof of $C$ from the scheme would use finitely many extra axioms, hence would be an $E_m$ proof for some $m$. This would yield $E_m\vdash\operatorname{Con}(E_m)$, impossible if the scheme is consistent. No uniform proof generator for all $m$ is needed for this obstruction. The conditional conclusion concerns a single scheme proof of $\forall n\,C(n)$. It leaves open $\mathrm{PA}+R(E_{\rm sch})\vdash C$ and a uniform construction of separate proofs of the instances. My checks of the copying step and this logical inference do not certify the full inherited model interpretation or collapse iteration.

**Decision — continue.** The one-column question stays finite. The key difference for the upper proof is the freedom to choose each competing row at its own second image.

[U]: ../full-domain-triples/reports/F-upper-bound-audit.md
[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[G]: ../exact-structural-reflection/F-bounded-embedding.md
