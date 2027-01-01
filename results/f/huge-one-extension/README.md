> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-huge-one-extension/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 9 links remapped; one heading renamed; one phrase in §4.1 made neutral. Not peer reviewed.

# What huge gives toward the one-extension proof of F

28 December 2026 · Paper arguments for review · [Criteria](../../../method/criteria.md) · [One-extension criterion][C]

## Results

I have no proof of F from huge or superhuge. Two results narrow the problem considerably.

* **Positive.** One huge cardinal gives both transfers in [C §5][C], with simultaneous agreement on one argument and value, for the full higher truth tests. It also gives a legal prefix and genuine rows extending that prefix to every length $a+\eta$ for $0<\eta<a$. These rows are internal to the required higher model. One longer row with the indicated support would finish the proof. Its mask would have to differ from the literal image of its domain by the huge embedding. Section 4 gives the precise missing statement. The transfer argument uses an ordinary normal measure in a huge ultrapower in place of the canonical model's club measure.
* **Obstruction.** The proposed way of obtaining that row from one longer **elementary rank embedding internal to a ZF model** is too strong. Even dropping both transfers, the map alone gives uniform arithmetic reflection for ZFC plus the [endpoint hypothesis $B_0$][V], hence for ZFC plus a proper class of superhuge cardinals. In ZFC the latter consequence already follows from [V §7.1][V]. The new issue is the choiceless case, since the criterion was designed for a canonical model of ZF. Sections 5–7 use two master conditions for the [Hu iteration][Hu] to keep a map up to a singular rank when recovering Choice.

Thus, assuming consistency, neither huge nor superhuge proves the literal sufficient hypothesis, even via a transitive set model of ZF containing the map. This gives **no lower bound on F**. The proof in §§2–4 is independent of forcing and of all the lower-bound drafts. Sections 5–7 rely on Hu §§15–16 but do not use the earlier interpretation from F. No formal verification or priority claim.

## 1. Finite statement and proof target

For every $k$ ask for a finite nonempty algebra with
$$
 e*x=x,\quad x*e=e,\quad x*(y*z)=(x*y)*(x*z).
$$
Write $L_x(y)=x*y$. Require $x\preceq y$ iff $L_x^3(y)=e$ to be a total preorder. Let $\delta(x)$ be the quotient level. Left translations are endomorphisms fixing $e$, so preserve the preorder and induce $x(\delta(y))=\delta(x*y)$. Mark $k$ distinct levels strictly below $\delta(e)$.

* For each increasing triple $p<q<t$ of marks require a row $x$ with $\delta(x)=p,\ x(p)=q,\ x(q)=t$.
* For each increasing quadruple $p<q<t<v$ of marks require some such row with $x(i)<v$ for **every realized level** $i<t$.

In the size-32 classical Laver table on residues, delete 1, mark valuation levels $0,1,2,4$, and use witnesses $17,13,3,2$ in lexicographic triple order. Row 17 passes the extra test. See the [upper audit][A]. Omitting the all-level test gives the [primitive recursive triple construction][P]. The work here is about how long a row can act before it saturates. No additional data enter the finite test.

Use the tree algebras $\mathcal L_s$ from [A §U1][A] and [C §5][C]. At width $s$ a label enumerates its mask in increasing order up to its length $\ell$, then returns the marker $s$. Its first move is $d$, default $s$ for $e$. For proper $y$ the product $y*t$ is the child of $y$ indexed by $R_{\ell(y)}t$, with $R$ denoting restriction. Raw trees carry no ambient width and are padded without changing the tree. Restriction clips actions at the new marker, and restriction and padding are homomorphisms. We use
$$
 (y*t)\circ y=y\circ t,\qquad d(y*t)=y(d(t)).
 \tag{1}
$$
The cut $P_p$ has length and first move $p$ and multiplies by restricting to $p$ and padding. Finitely generated subalgebras are finite by the well-founded child argument of A. For inaccessible $c$, all data at widths below $c$ belong to $V_c$, and each label at $c$ is padded from some smaller width.

## 2. Huge supplies both transfers

Take a huge embedding $j:V\to M$ with
$$
  \operatorname{crit}(j)=r,\qquad j(r)=a,\qquad j(a)=b,\qquad
  {}^aM\subseteq M.
$$
Use the definable ultrapower from a huge measure so all restrictions used here are sets. Let $M_2$ be the ultrapower inside $M$ by the image measure. There are two maps in play. The internal huge embedding of $M$ into $M_2$ has critical point $a$ and first image $b$. The external restriction $j|M:M\to M_2$ is elementary by relativization to the ultrapower definition and has critical point $r$. Write $M_t=V_t^M$.

In $V$, $a$ is measurable since the measure seen by $M$ still measures all subsets and sequences needed by $a$-closure. Similarly $M$ sees $b$ measurable. In particular $V_a=M_a$ and, internally to $M$, $M_b=(M_2)_b$. These rank agreements follow by induction using the inaccessible cardinal bounds and sequence closure. Put
$$
 \theta_0=a,\qquad \theta=j(\theta_0)=b,\qquad X=M_b,\qquad Y=(M_2)_{j(b)}.
$$
Here $b$ is inaccessible in $M$ and $j(b)$ is inaccessible in $M_2$ by the external restriction. Thus $X=Y_b$. This deliberately makes $X$ taller than in the original criterion. We will bound the widths actually used in $X$ in §4, without requiring the height of $X$ to lie below the common output.

**Coding the transfer.** Let $B\subseteq V_r$ code the satisfaction of $V_{\theta_0}$ with $r$ named on all finite tuples from $V_r$. Use codes consisting of a formula number and a tuple. Then $A=j(B)$ codes the corresponding truth in $X$ with $a$ named, and $j(A)$ codes it in $Y$ with $b$ named. For the last assertion use $j|M$ and absoluteness of satisfaction for set models. The graph
$$
                 h=j|V_a:M_a\to M_b
$$
belongs to $M$ by $a$-closure and the size of $V_a$. It is elementary for the structures with predicates $A,j(A)$ by $j|M$, since its action on $M_a$ is the same. Its rank is below $b$ in $M$ by regularity there. Thus $\sigma=\sup h\,''a<b$.

For $t<a$ form **in $V$** the set $D_t\subseteq r\times r$ of pairs $(p,m)$ such that some elementary
$$
        i:(V_r,\in,B)\to(V_a,\in,A)
$$
has critical point $p$, $i(p)=r$ and $i(m)=t$. Write $\vec D=\langle D_t:t<a\rangle$. For every $m<a$,
$$
        (r,m)\in j(\vec D)_{j(m)}=j(D_m)
 \tag{2}
$$
in $M$, witnessed by $h$. The distinction between the index $m$ of a color and the second coordinate $m$ of (2) is important. We do not claim that $(r,m)$ is the image of an element of $D_m$.

**A second critical point.** Fix a normal measure $U$ on $r$. For every $D\subseteq r\times r$ let $F_D(t)$ be the maximum of
$$
                 \{p<t:(p,t)\in D\}
$$
if this maximum exists, and 0 otherwise. On the nonzero ordinals this is regressive. Choose the unique $\lambda_D<r$ on which it concentrates, and write $S_D=\{t<r:F_D(t)=\lambda_D\}$. Then $j(S_D)\in j(U)$ and $j(F_D)$ is constantly $\lambda_D$ there. There are $2^r<a$ such sets. Their list belongs to $M$ by closure, so their intersection is measure one for $j(U)$ in $M$.

Also, the bounded fibers of $t\mapsto D_t$ are jointly bounded below $a$ by regularity and the same count of colors. Choose $m>r$ in the intersection above that bound. In (2) there must be $\rho$ with
$$
                 r<\rho<m,\qquad(\rho,m)\in j(D_m).
$$
Otherwise the maximum for the image formula at $m$ would be $r$, contradicting $j(F_{D_m})(m)=\lambda_{D_m}<r$. The use of all the colors before choosing $m$ avoids a dependence on the resulting $D_m$.

**Common output.** The fiber of $D_m$ is unbounded in $a$. Its image gives an unbounded set $Z\subset b$ in $M$ of $z$ with $j(\vec D)_z=j(D_m)$. Consequently for **every** $z\in Z$ there are maps in $M$
$$
\begin{gathered}
 f,g:Y_a\to Y_b,\qquad \operatorname{crit}(f)=r,\quad
 \operatorname{crit}(g)=\rho,\\
 f(r)=g(\rho)=a,\qquad f(m)=g(m)=z .
\end{gathered}
 \tag{3}
$$
Both maps are elementary on the open ranks, and for $i=f,g$ and every formula on parameters from $Y_a$,
$$
 X\models\psi(a,\vec x)\quad\Longleftrightarrow\quad
 Y\models\psi(b,i\vec x).
 \tag{4}
$$
This is predicate preservation for the codes above. The graphs belong to $M_2$ by its $b$-closure in $M$, and have rank below $b$, so belong to $Y$. The point $\rho$ is inaccessible by elementarity since $a$ is inaccessible in $Y_b$. In fact $z>f(\rho)$ and $f(\rho)$ is inaccessible above $a$ in $Y_b$. We can take $z>\sigma$ with any further fixed lower bound below $b$.

Only **one huge cardinal** was used. The normal measure concerns $r$, and the second ultrapower is the image construction in $M$.

## 3. Genuine rows beyond the first image

Here $a+\eta$ is ordinal addition. We need a counting fact that goes beyond the $a+1$ calculation in [the earlier filter construction §3][D].

### 3.1. The size of the tree algebra at $a+\eta$

**Lemma in ZFC.** If $a$ is inaccessible and $0\le\eta<a$, then
$$
                 |\mathcal L_{a+\eta}|=a .
 \tag{5}
$$
Moreover fewer than $a$ labels there have first move at least $a$.

Fix $s=a+\eta$. Call a label high if it fixes everything below $a$, including $e$ in this class. Every other label $t$ has length $p<a$. Indeed $R_a t$ is proper, and the part of the mask above or at $a$ has order type at most $\eta$. The sum of these two lengths is below $a$.

If $y$ is high then it fixes, by left multiplication, every padded label from $\mathcal L_a$. First $y*P_p=P_p$ for $p<a$. Its first move is $p$ by (1), and its product with itself is $e$ by distributivity. Hence its action at $p$ saturates by (1), and its mask is exactly the initial segment $p$. The initial-segment rule makes it the cut. For any $v$ padded from $\mathcal L_p$, apply $y$ to $P_p*v=v$. It follows that $y*v$ is padded from $p$, and restriction to $p$ gives $v$ because $R_p y=e$. This suffices since every label at $a$ is supported at some $p<a$.

Now prune a high tree by retaining just the children indexed by high arguments at its length, and continue in the same way. The retained children are high by (1). The pruned tree, with its masks, determines the full tree. To see this, compare two high roots with the same pruned data. By induction on the retained child trees their full high-indexed children agree. Thus the two left multiplications agree on high inputs by restriction. For a low input $t$ of length $p<a$, (1) evaluated at all $i\le p$ gives the entire mask of $y*t$, of length exactly $p$, since $y(i)=i$ there. For $v\in\mathcal L_p$ padded to $s$, its child is
$$
                    (y*t)*v=(y*t)*(y*v)=y*(t*v).
$$
The argument $t*v$ is a child of $t$. If high we already have agreement, and otherwise use well-founded induction on $t$. This proves equality of the whole output and recovers all the low-indexed children too. The identity case is singled out by its tag.

Induct on $\eta$ to count the high trees. At $\eta=0$ just the identity is high. For a proper high node the length is $a+\xi$ with $\xi<\eta$. The alphabet for the retained paths therefore has size less than $a$ by induction and regularity. Each high mask is fixed below $a$ and has fewer than $a$ possibilities on the rest by strong limit. A set of finite paths with these node labels has fewer than $a$ possible codes, again by strong limit. This proves the sharper assertion.

For low roots stop at high nodes, recording them as labels. There are fewer than $a$ children at each other node since its length is below $a$. Each such pruned tree has fewer than $a$ nodes by regularity, counting finite depths. The path alphabet has size at most $a$ by the bound at $a$, and low masks are sequences of length less than $a$ from $s$. Thus there are at most $a^{<a}=a$ codes. The cuts give the lower bound in (5).

### 3.2. Placing the rows in the correct model

Use the setting of §2. For each $0<\eta<a$ put $\ell=a+\eta$ and $s=j(\ell)=b+j(\eta)$. In particular $\ell<\theta$ and $s<j(\theta)$. In $Y$ there is a legal row $x_\eta$ of width $s$ given by
$$
                  A_{x_\eta}=j\,''\ell,\qquad
                  C_{x_\eta}(y)=j(y)\quad(y\in\mathcal L_\ell^M).
 \tag{6}
$$
The short domain algebra in $M$ equals the one in $M_2$ since $\ell<b$. By (5) in $M$ it has size $a$. The restrictions of $j$ to this set and to $\ell$ belong to $M$ by $a$-closure. Their values are in $M_2$ by $j|M$, and the graphs belong to $M_2$ by $b$-closure there as computed in $M$. For this last use enumerate their pairs in $M$, noting that each argument as well as each value belongs to $M_2$. All this data fits below the inaccessible $j(\theta)$ of $M_2$.

For legality use the prefix proof of [C §5.3][C]. In this application **only** the elementary action of $j|M$ on the smaller data is used. For $v\le s$ put $q_v=\operatorname{otp}(j\,''\ell\cap v)$. Then $v\le j(q_v)$, and for $v>r$ we have $q_v<v$, since equality would force $a,b<v$ and $q_v\le\ell<b$. Use the identity through $r$ and at larger widths the rule $y\mapsto R_vj(y)$ on $\mathcal L_{q_v}$. For $w<v$ compatibility is
$$
                   R_wR_vj(y)=R_wj(R_{q_w}y).
$$
All needed shorter algebras and restrictions in the source and target are computed in $M$ and $M_2$ respectively. A shorter input can be padded to $\ell$, so all these evaluations are available from the graph just obtained. The equation follows by first restricting to $j(q_w)$. Image points give the required child evaluation, first move and exact intersection by transfer and clipping. Products transfer by elementarity. Full prefixes and initial-segment masks work by fixation of the individual labels at $r$. The orbit $r,a,b$ crosses since $\ell<b$. Thus these are actual trees in $Y$, including their child rules.

For all these rows we get
$$
 d(x_\eta)=r,\quad x_\eta(r)=a,\quad x_\eta(a)=b,\quad
 R_a x_\eta=P_r,\qquad R_b x_\eta=T.
 \tag{7}
$$
Here $T$ is independent of $\eta$, with mask $h\,''a$ and children $y\mapsto h(y)$ on $\mathcal L_a$. Indeed every such $y$ is supported at some width $\xi<a$ and its image at $j(\xi)<\sigma$. Consequently $T$ is padded from width $z$ for any $z>\sigma$ below $b$.

## 4. Exactly what is missing

In the setting obtained from huge, one sufficient condition is the following single algebraic assertion for **one** $z\in Z$ above $\sigma$ and the bound $\chi$ defined below.
$$
 \exists s\in(b,j(\theta))\ \exists x\in\mathcal L_s^Y\quad
       R_bx=T,\qquad x(a)=b,\qquad z<\ell(x)<b .
 \tag{8}
$$
The notation means existence in $Y$. In particular, unboundedly many possible lengths below $b$ with this fixed prefix would more than suffice. Even $T$ can be replaced by any prefix padded from $z$ giving the trajectory, with $R_a x=P_r$. The proof never uses an elementary map for this last row once its algebraic properties are supplied.

For clarity, in [C §5.2][C] the assertion $W(n;r,a;m)$ has $n$ marks ending in $r,a$, a threshold $m_c$ between each noninitial mark $c$ and its predecessor, and $m_a=m$. Every triple ending at $t$ gets a witness row of length strictly between $m_t$ and $t$ at a width $s>t$. Require $s<m_v$ for the next mark $v$ if any. At each noninitial mark $c\le t$ require the row's prefix at $c$ padded from $m_c$. The formula Row for one terminal triple names its prefix $T_0$ and its endpoint threshold but omits the earlier prefix tests.

**The width bound $\chi$.** The parameters $r,a,m$ have already been fixed independently of $z$. In $M$, for each $n$ for which $X\models W(n;r,a;m)$, take the least ordinal below $b$ strictly bounding the widths of some witnessing array in $X$. Use 0 if the instance fails. By countable collection and regularity of $b$ in $M$ these ordinals have a common strict upper bound $\chi<b$. The test uses satisfaction in the set $X$. It presupposes no induction conclusion. Now choose $z\in Z$ above $\chi,\sigma$ as in (8) and take its maps.

Starting with two marks in $X$, at each step rechoose an old witnessing array of widths below $\chi$. Retain it in $Y$ and append $b$ with threshold $z$. Every old width is below $\chi<z$. For $(r,a,b)$ use (8). For $p,q<r$ use (4) on the individual Row assertions as follows.

| New triple | Old triple | Transfer |
|---|---|---|
| $(p,q,b)$ | $(p,q,a)$ | $f$ |
| $(p,a,b)$ | $(p,r,a)$ | $f$ |
| $(p,r,b)$ | $(p,r,a)$ | $g$ |

The old prefix $T_0$ belongs to $\mathcal L_m\subseteq Y_a$. For $i=f,g$ with critical point $\xi$, the new prefix $i(T_0)$ at $b$ restricts at $a$ to $i(R_\xi T_0)=R_\xi T_0$, supported at $\xi<m$. All prefixes through $r$ therefore have their old values. Apply (4) backwards by $f$ to the resulting $W(n+1;a,b;z)$. The induction and the finite extraction of [C §§5.4–5.5][C] follow, using common final width $b$ in $Y$ for the array from $X$. Indeed the image at $c$ of the entire generated algebra is padded from $m_c$ since all generator restrictions are, including the earlier rows by their strict width bound. Thus every realized first move below $c$ lies below $m_c$. This is where the length inequality in (8) matters.

The family (6) falls strictly short. Even the common output in (3) must exceed the inaccessible $f(\rho)>a$ and thus exceeds $a+a$. The height convention $X=Y_b$ does allow $j(\ell)<j(b)$ for $z<\ell<b$. This leaves room for the natural target width above $b$.

### 4.1. The literal long mask would itself cost too much

For the ordinary huge ultrapower in §2 there is a direct cardinality obstruction. Its normal measure concentrates on subsets of $a$ of order type $r$. The index set $I$ can therefore be taken of size $a$ by inaccessibility of $a$. Suppose $A\in M$ has $M$-cardinality below $b=j(a)$. Take a representative $F$ on $I$, altered on a null set to have $|F(t)|<a$ everywhere. If $j(i)\in A$ then $i\in\bigcup_{t\in I}F(t)$ by the ultrapower membership test. Consequently
$$
                 |\{i\in\mathrm{Ord}:j(i)\in A\}|\le a
$$
in $V$. For $z<\ell<b$ in (8), $\ell$ has cardinality greater than $a$ even in $V$. Indeed $\sigma\ge j(r^+)=(a^+)^M=a^+$ by $a$-closure. A mask of order type $\ell$ in $Y$ has $M$-cardinality less than $b$. It must therefore **omit some** $j(i)$ for $i<\ell$, even if allowed to contain extra points. This precludes any direct continuation that retains the entire image list.

There is a separate consistency argument for trying a different definable ultrapower with the same huge closure, not necessarily on such a small index set. Suppose $j\,''\ell\in M$ for some $\sigma\le\ell<b$. Then $j\,''\sigma\in M$ by increasing enumeration. I claim that $V_\sigma=M_\sigma$ and $j|V_\sigma\in M$.

Indeed the seed $j\,''\sigma$ gives closure under $\sigma$-sequences of elements of $M$. Given such a sequence, choose representatives for its terms in the set ultrapower in $V$ (bound their ranks first). Applying $j$ to the list of representative functions, taking the entries indexed by $j\,''\sigma$ in order and evaluating at the original ultrapower seed recovers the sequence in $M$. In $M$ the rank $M_\sigma$ is elementary in $M_b$ by the witness-rank argument of §5.1 applied to $j|V_a$ with target $M_b$. In particular $\sigma$ is a strong limit there and $M$ has $|M_\sigma|=\sigma$ since each lower rank has size below $\sigma$ by elementarity and Choice in $M_b$. By induction every subset of each of these lower ranks in $V$ belongs to $M$, using the closure just proved. This gives rank agreement. The same closure applied to the graph on an enumeration of that rank gives $j|V_\sigma\in M$.

Thus in $M$ we have a map of the $B_0$ kind from $M_\sigma$ to $M_{j(\sigma)}$. The source is a ZFC rank by elementarity in $M_b$, so $V_\sigma$ is a ZFC rank in $V$ as well, and the target is a ZFC rank by transfer. For the conclusion of §7.1 it suffices to work in $M$ itself. The resulting rank model of ZFC with a proper class of superhuge cardinals is an actual transitive set model in $V$. This rules out proving the existence of such a huge ultrapower with this seed from huge or superhuge under consistency. In particular a tree with the literal mask $j\,''\ell$ in $Y$ is too much to demand. This argument places no such requirement on the **other** possible masks in (8).

## 5. Why the elementary extension is too strong even in ZF

Change hypotheses. Work in ZF and write $V_t$ for the full ranks of this universe. In particular one can work internally to the $Y$ of [C §5][C] if the extra map belongs to it. Call the following assertion $L$. There are rank-inaccessible $r<a<\alpha<b<\beta$ and an elementary map
$$
 u:V_\alpha\to V_\beta,\qquad
 \operatorname{crit}(u)=r,\quad u(r)=a,\quad u(a)=b,\quad
 \sigma=\sup u\,''a<\alpha .
 \tag{9}
$$
Rank-inaccessible means a limit above $\omega$ admitting no cofinal map from any lower rank. No $f,g$ or finite algebra is assumed. An external map lacking a corresponding graph in the universe doing this calculation is outside the assertion.

The older $B_0$ of [V §6.1][V] asks in **ZFC** for inaccessible $r<a<b$, ordinals $a<\sigma<b<\tau$, full ZFC ranks at $\sigma,\tau$, and an elementary
$$
 v:V_\sigma\to V_\tau,\qquad
 \operatorname{crit}(v)=r,\quad v(r)=a,\quad v(a)=b,\quad
 \sup v\,''a=\sigma.
$$
The two extra heights need not be inaccessible. Write $R$ for uniform arithmetic $\Sigma^0_1$ reflection. The claim is
$$
             \mathrm{ZF}+L\ \vdash\ R(\mathrm{ZFC}+B_0).
 \tag{10}
$$
The proof uses [Hu, Lemmas 4.1, 15.1, 16.1, 16.2 and §§16.3–16.5][Hu]. Hu's fixed-order theorem loses one order when recovering Choice. Here the extra inequality in (9) lets a second master retain the two images and a larger source rank. The [earlier singular lift][S] is a close precedent for the treatment of names.

### 5.1. The rank containing the two masters

We have $V_r\prec V_a\prec V_b$ by Hu Lemma 4.1 or by restriction to $V_r$ and transfer of the resulting elementary inclusion. Also $V_\sigma\prec V_b$. Indeed $u|V_a:V_a\to V_b$ is elementary. For each formula and $\xi<a$, Collection in $V_a$ bounds the ranks of existential witnesses for parameters from $V_\xi$ whenever they exist. Transfer to $V_b$ to bound witnesses for **all** parameters from $V_{u(\xi)}$ by an image ordinal below $\sigma$. These ranks cover $V_\sigma$. The witness criterion proves the inclusion. Thus $V_a\prec V_\sigma$ and this set satisfaction assertion holds in $V_\alpha$. Applying $u$ yields
$$
 V_r\prec V_a\prec V_\sigma\prec V_b\prec U,\qquad U=V_{u(\sigma)} .
 \tag{11}
$$
All these ranks satisfy ZF.

Put $\tau=\sup u\,''\sigma$. The increasing sequence $u|a$ witnesses $\operatorname{cf}(\sigma)=a$ by regularity of $a$. This calculation holds in $V_\alpha$ since the sequence has rank below $\alpha$ and all shorter cofinal maps would be there. Hence $\operatorname{cf}(u(\sigma))=b$ by elementarity and absoluteness to the ground universe. The sequence $u\,''\sigma$ has a cofinal subsequence of length $a<b$, so
$$
              b<\tau<u(\sigma),\qquad J=u|V_\sigma\in U.
 \tag{12}
$$
For the rank bound on $J$ use that each image has rank below $\tau$. Membership in (12) is essential for the second master.

### 5.2. Iteration and stopping points

Use the parameter-free collapse iteration of Hu §16 with stages $Q_\xi$, height parameters $\gamma_\xi$ and regular cardinals $d_\xi$ in the prefix extensions. The ambient universe for the iteration is $U$. In Hu §15 take $m=0$, $\Lambda=a$, $\Theta=b$ and the witness (9) to $E(1,r)$. Thus Lemma 15.1 supplies the successor step in $V_b$. Its assertion transfers to $U$ by (11). The parameter-free recursions computed in the ranks of (11) agree at their common indices by elementarity. In particular
$$
                     J(Q_\xi)=Q_{u(\xi)}\qquad(\xi<\sigma)
 \tag{13}
$$
with their projections. All uses of $J$ are on objects of $V_\sigma$.

Call a rank-inaccessible $\zeta$ closed here if $\gamma_\xi<\zeta$ and $Q_\xi\in V_\zeta$ for all $\xi<\zeta$. Then $\gamma_\zeta=\zeta$ and $Q_\zeta$ is a direct limit. The ordinals $r,a,b$ are closed by (11). For each $\xi<b$, $U$ sees a closed rank-inaccessible above $\xi$, witnessed by $b$. Reflect into $V_b$ and transfer the universal assertion back. Thus there are unboundedly many such ordinals in $U$, and also in $V_\sigma$ by (11). Choose one $\tau<\delta<u(\sigma)$.

Force over $U$ by $Q_\delta$, writing $G_\xi$ for prefix generics. By Hu §16.2 and Lemma 16.2, closed ranks through $\delta$ stay regular, have all lower ranks small and well-orderable, and their lower ranks stabilize at successor stages strictly below the respective closed rank. In particular the final rank at $\delta$ satisfies ZFC and sees $r,a,b$ inaccessible. We do **not** assume $\sigma$ or $\tau$ regular.

## 6. The two masters

Use Hu's concrete ground tails, ordered in a prefix extension by existence of a witnessing common prefix in the filter. The two requirements of [Hu Lemma 16.1][Hu] are legal union of the possible supports below the forcing condition, and fewer than $d_\nu$ possible evaluated coordinate values at each tail coordinate $\nu$ in the corresponding prefix extension.

**First master, at $a$.** Apply the step of Hu §16.4 to $u|V_a$, stopping at $b$. The image of each condition in $Q_a$ has support bounded below $\sigma<b$ since the condition is from a bounded stage. For $p\in G_a$,
$$
                u(p)|a=u(p|r)=p|r\in G_a.
$$
Common strengthenings witness directedness of the image tails. At any direct limit $\lambda\in(a,b]$ the union of possible supports is bounded below $\lambda$ by rank-inaccessibility applied to the individual bounds indexed by $Q_a\subseteq V_a$. At $a\le\nu<\sigma$ choose $\xi<a$ with $\nu<u(\xi)$. The coordinate is determined by $p|\xi$. The old $Q_\xi$ has size below $a$ after the direct limit at $a$, by a later collapse below $a$, and $a\le d_\nu$. At $\nu\ge\sigma$ the coordinate is empty. Hence there is a condition $p_0\in Q_b$ forcing
$$
                          u\,''G_a\subseteq G_b .
 \tag{14}
$$

**Second master, at $b$.** In the $Q_b$ extension below $p_0$ take the tails from $b$ of the conditions in
$$
                         \bigcup_{\xi<\sigma} J\,''G_\xi ,
 \tag{15}
$$
padding them to $\delta$ by (12)–(13). Only stages $\xi\ge a$ need be included, identifying conditions by padding. The expression uses bounded stages individually. Here $Q_\sigma$ would be an inverse limit since $\operatorname{cf}(\sigma)=a<\sigma$ in $U$. In particular we never infer filter membership at an inverse limit from membership at all its shorter projections.

For $p\in G_\xi$ in (15), $J(p)|b=u(p|a)\in G_b$ by (14). Any two source conditions occur together in one later $G_\xi$ with $\xi<\sigma$. The image of a common strengthening witnesses directedness in the quotient order. All possible source conditions together belong to the ground set $\bigcup_{\xi<\sigma}Q_\xi\subseteq V_\sigma$, itself of rank below $b$. At any direct limit $\lambda\in(b,\delta]$ the individual support bounds indexed by this ground set are jointly bounded by rank-inaccessibility. After $Q_b$ the whole indexing set is well-orderable of size below $b$, and the bound persists to each further prefix. This gives the coordinate bound $<b\le d_\nu$ everywhere from $b$ onward. Hu Lemma 16.1 and the factorization give one extension of $p_0$ in $Q_\delta$ forcing simultaneously
$$
                    J\,''G_\xi\subseteq G_{u(\xi)}\qquad(\xi<\sigma).
 \tag{16}
$$
The key difference between the two steps is the smallness of the **whole** index set at the second step.

## 7. The map on the full singular rank

Write $W_\lambda=V_\lambda^{U[G_\delta]}$. We work below the common condition. By (16), for each $\xi<\sigma$ we can lift $J$ on names to
$$
 J_\xi:V_\sigma[G_\xi]\to U[G_{u(\xi)}] .
 \tag{17}
$$
Both models compute their full lower ranks in the respective prefix extensions. On the source side this follows by bounded names as in Hu §15.1. Equivalently the name recursion for each smaller rank is the same in $V_\sigma\prec U$ and $U$ with the same small poset. The lifts agree on old name values as $\xi$ increases, since $J$ carries the canonical translations along complete inclusions to the corresponding translations.

Given $\lambda<\sigma$, choose a closed rank-inaccessible between $\lambda+\omega$ and $\sigma$. Hu Lemma 16.2 there supplies a successor stage $\xi<\sigma$ with $W_{\lambda+\omega}$ stabilized and of size below $d_\xi$ in the prefix extension. The source of (17) sees that bound, since the injection witnessing it has rank below $\sigma$. Transfer the bound to the target for its rank $u(\lambda)+\omega$. This rank is stable to $\delta$. Indeed the tail adds no sequences of old elements of length less than $d_{u(\xi)}$. Induct on rank, coding subsets of the already stable smaller ranks by their characteristic functions on sets of that size. As a result, (17) gives coherent elementary restrictions
$$
                W_{\lambda+\omega}\to W_{u(\lambda)+\omega}.
 \tag{18}
$$
Here we use set satisfaction for the stabilized ranks. For two or finitely many requested heights we can always work at a single later successor below $\sigma$, since stability and an existing injection persist and the successor bounds increase. A graph of the union is a set in the extension. Use the pairs of evaluations of bounded names from $V_\sigma$ and their images by $J$, with the appropriate prefix generics. The tests for a stable small rank use sets of names for ranks and injections as in Hu Lemma 16.2. One can take all witnessing stages, avoiding any need for a choice function.

**Elementarity at the limit requires an argument.** By (18) at $\lambda=a$, $W_r\prec W_a\prec W_b$ using fixation up to $r$ and transfer of the first inclusion. In the ZFC model $W_\delta$, the inaccessible $a$ has cofinally many $\eta<a$ with $W_\eta\prec W_a$. For example close under the functions bounding witness ranks for all formula codes and bounded parameter ranks, using regularity and the sizes of the smaller ranks. By (18) these give
$$
                  W_{u(\eta)}\prec W_b.
$$
The ordinals $u(\eta)$ are cofinal in $\sigma$. Hence $W_\sigma\prec W_b$ and $W_\sigma$ satisfies ZFC. Keep the cofinal subchain with $\zeta=u(\eta)>a$. For any two members $\zeta<\zeta'$ the inclusion $W_\zeta\prec W_{\zeta'}$ transfers using (18) at $\zeta'$ to $W_{u(\zeta)}\prec W_{u(\zeta')}$. Similarly $W_b\prec W_{u(\zeta)}$ follows from $W_a\prec W_\zeta$. Their union is $W_\tau$, a ZFC rank.

The coherent restrictions on the two elementary chains now give an elementary
$$
                    v:W_\sigma\to W_\tau .
$$
It acts on ordinals as $u$ does, so $\operatorname{crit}(v)=r$, $v(r)=a$, $v(a)=b$ and $\sup v\,''a=\sigma$. Its graph has rank below $\delta$ by (12) and the choice of $\delta$. We have forced $W_\delta\models\mathrm{ZFC}+B_0$. The argument is a set forcing calculation over $U$ with witnesses in the original ZF universe. For any supplied proof of a halting assertion in $\mathrm{ZFC}+B_0$, soundness in this forced transitive model gives the assertion, which is absolute for the same natural numbers. This proves (10).

### 7.1. Consequence for huge and superhuge

Here is the final comparison in ZFC, repeated to make the consistency argument explicit. With the $B_0$ map, $V_r\prec V_a\prec V_b$ by restriction and transfer. Derive the ultrafilter on $\mathcal P(a)$ from $v\,''a$ as seed, concentrating on sets of order type $r$. Fineness follows from the individual image points. Regressive choices evaluated at the seed give normality, and sequences shorter than $r$ give completeness. All source tests fit in $V_\sigma$, and the measure and tests for it are in $V_b$. Thus $V_b$ sees $r$ huge with target $a$.

For each $\xi<a$ reflect the existence of a huge target above $\xi$ for $r$ from $V_b$ to $V_a$. This makes $r$ superhuge in $V_a$, in the sense of arbitrarily large huge targets. For each $\eta<r$ reflect existence of a superhuge cardinal above $\eta$ into $V_r$. This proves the proper class assertion in $V_r$, as in [V §7.1][V].

By (10) and the rank-model proof just given, $\mathrm{ZF}+L$ proves $R(\mathrm{ZFC}+\text{a proper class of superhuge cardinals})$. In particular any one of ZFC with huge, with superhuge, or with a proper class of superhuges, if consistent, cannot prove $L$ or the existence of a transitive set model of $\mathrm{ZF}+L$. Otherwise that theory proves its own consistency. The same obstruction holds if the extra embedding is asserted inside a definable inner model of ZF with the same arithmetic, by relativizing this fixed argument. This uses no assumption about the earlier $F\Rightarrow R(T)$ interpretation.

## 8. Open next steps

The positive question is now (8) in the taller configuration of §4. The missing object is a single **tree** extending a specified prefix. The prefix includes its child rule. Extending the ordinal mask alone is insufficient. Section 4 explains why even reproducing the literal long image mask internally would overspend the hypothesis. One direction worth testing is whether the short rows can be extended by changing their mask above $a$ while retaining their action below $a$ and the same restriction at $b$. Another is whether a smaller algebra closed under the generated children can support the transfers. The [small-graph obstruction][I] must be addressed in such a construction.

For independent review prioritize the order of the normal-measure choice in §2, reconstruction after pruning in §3, and the simultaneous bounded-stage master and two elementary chains in §§6–7. The count and the forcing argument are independent. The nearest project comparisons are [C][C], [the filter construction][D], [the shorter-rank proof][V] and the [single-map analysis][I]. For prior art on finite systems see [the project review][Lit]. For the forcing method the direct source is [Hu][Hu]. Nothing here proves F equivalent to a specific large-cardinal assertion or changes the comparison with the Laver benchmark.

**Decision. Continue with F.** The literal elementary extension is ruled out as a consequence of huge or superhuge, subject to the stated proof and consistency assumptions. Keep the two transfers and seek a direct construction of the remaining row.

[C]: ../canonical-model-converse/README.md
[A]: ../full-domain-triples/reports/F-upper-bound-audit.md
[D]: ../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[P]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[S]: ../exact-structural-reflection/F-super-A2.md
[V]: ../variable-prefixes/README.md
[I]: ../variable-prefixes/single-maps.md
[Lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
