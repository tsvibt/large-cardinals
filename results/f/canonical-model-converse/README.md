> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-goldberg-converse, commit 606022a177c4, path jobs/2026-12-27-f-goldberg-converse/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 8 links remapped. Not peer reviewed.

# Can the embeddings in the canonical model prove F?

27 December 2026 · Research draft · [Project criteria](../../../method/criteria.md) · [Previous argument][G]

**The formal converse fails**, conditional on the earlier interpretation and consistency as specified below. This applies even to stationary coverage, higher truth and arbitrarily high second images sharing the same restriction below the first image. It also applies to the arithmetic converse $R(T)\Rightarrow F$ over PA.

**One extra extension suffices.** At the original pair $a<b$ one can designate a single inaccessible $\alpha$ strictly between $a$ and $b$ and stationarily many eligible critical points $r<a$, each with an open-rank map $h_r$. It suffices for **one** of these maps to extend inside the higher canonical model to its rank $\alpha$ still sending $a$ to $b$. The height is fixed before the requested number of marks is given. The [earlier upper proof][U] used source heights cofinal in the second image. The background assumptions have changed, so no comparison of consistency strengths with that bound follows.

The new step uses the canonical model's measure on $b$ to obtain two maps with different critical points that agree on one input and output. These maps transfer statements about individual rows.

**Status.** These are paper arguments. The negative result uses the construction behind [G §§1–4][G] including its uniform arithmetic interpretation. The displayed conclusion (A) of G alone would be insufficient. The positive result uses the local hypotheses in §§3–4 and the tree construction. Its abstract form in §5 is independent of the lower bound. I take the results about the [canonical model][CM] used in G as inputs, including the club test in §5.1. I have not independently established that manuscript, the two-copy forcing argument, or the previous PA interpretation. No formal verification or priority claim.

## 1. The unchanged finite problem

For each $k$ ask for a finite nonempty algebra with $e*x=x$, $x*e=e$, $x*(y*z)=(x*y)*(x*z)$. Put $L_x(y)=x*y$. Require $x\preceq y$ iff $L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for the level of $x$ and $x(\delta(y))=\delta(x*y)$ for the induced action. Left distributivity and $x*e=e$ ensure that left translations preserve the preorder and hence act on levels. Mark $k$ distinct levels below $\delta(e)$.

* Each marked triple $p<q<t$ has a row $x$ with $\delta(x)=p$, $x(p)=q$, $x(q)=t$.
* For every marked $p<q<t<v$ some such row sends **every** realized level below $t$ below $v$.

In the size-32 classical Laver table on residues, delete 1 and mark valuation levels $0,1,2,4$. The triple witnesses in lexicographic order are $17,13,3,2$. Row 17 passes the extra test. See the [upper audit][A]. The [elementary construction without the interval test][bare] shows why the second clause matters. Here it requires a row to remain defined past a bound on the levels all the other rows can generate. All ranks, satisfaction tests and intermediate trees are confined to the proof.

## 2. The obstruction to reversing the lower bound

### 2.1. A strong first-order hypothesis

Work in the final ZFC model $M$ of [G §1][G]. Write $M_t=V_t^M$, $N=N^M$, $N_t=N\cap M_t$ and
$$
 s(t)=\min\{d>t:d\text{ inaccessible and }M_t\prec M_d\},\qquad
 N^t=N^{M_{s(t)}}.
$$
Use the fixed definition of the canonical model in G. For the original pair $a=\kappa,b=\lambda$ the outer interpretation gives
$$
 M_a\prec M_b\prec M_\mu\prec M_{\lambda'}\prec M,
 \qquad M\models\text{“}\mu\text{ is extendible”.}
 \tag{1}
$$

Let $Q(a,b)$ require inaccessible $a<b$, $M_a\prec M_b$, the two test heights with $s(a)<b$, and the following data.

1. Require the agreement (5) of G and families $B_t$ for $t=a,b$ of size $t$ with $M_t\cup N_{t+1}\subseteq B_t\subseteq M_{t+1}$. Require coverage of $B_b$ by the maps $J$ of G (1), preserving truth on the two higher ambient ranks with endpoints and families named. Use set satisfaction, including elementarity on the open ranks. Require $J(a)=b$ and $J(r)=a$ at its critical point $r$.
2. For each $x\in N_{b+1}$ require stationarily many $r<a$ in the ambient universe admitting such a $J$ with $r$ inaccessible, whose restriction
$$
 j:N_{a+1}\longrightarrow N_{b+1},\qquad
 j\in N,\quad \operatorname{crit}(j)=r,\quad j(r)=a,\quad j(a)=b
 \tag{2}
$$
is elementary and hits $x$. Require truth between $N^a,N^b$ on all finite tuples from $N_{a+1}$ to transfer by $j$ with endpoints $a,b$ named. Also require $N_a\prec N_b$.

All higher truth clauses here concern sets. In $M$, $s(a)<b$ follows by reflecting existence of such a height, witnessed by $b$, into $M_b$ with parameter $a$. For stationarity tag $x$, a club $D\subseteq a$ and the fixed extendible $\delta<a$ of G §4 together in a predicate in $B_b$. It belongs to the prefix extension by the definition of $B_b$ and the availability of $M_b$ there. Decoding transfers by G (1). Hitting $\delta$ forces $r>\delta$. The preimage of $D$ is club in $r$ since $J(r)=a$. Every member of that preimage is fixed, so $r\in D$. The same $J$ restricts as in G §4 and hits $x$ in the restriction by the canonical membership test. This verifies $Q$ at the original pair.

Let $P(r,a,b,h)$ assert $Q(a,b)$ with a distinguished map as in clause 2 at $r$ with restriction $h$ to $N_a$, using the same families. Define
$$
 T=\mathrm{ZFC}+\text{“a proper class of extendibles”}+
 \left[\forall \xi\,\exists r>\xi\ \forall\eta\,\exists a>\max(r,\eta)\
 \exists h\ \forall\zeta\,\exists b>\max(a,\zeta)\ P(r,a,b,h)\right].
 \tag{3}
$$
Bounds are ordinal bounds. The simpler assertions obtained by dropping the auxiliary families or the repeated unboundedness are consequences.

**Why the same $h$ works arbitrarily high.** Take a distinguished $j$ at the original pair. Its restriction $h$ belongs to $M_b$ since its domain has ambient size less than $b$ and $b$ is inaccessible. For every $\zeta<b$ the existential for a target above $\max(a,\zeta)$ holds in $M$, witnessed by $b$. Reflect into $M_b$ with $r,a,h,\zeta$ as parameters. Transfer the resulting universal statement back up. Next for every $\eta<a$ use the original $a$ as witness to the assertion with $a,h$ existentially bound, reflect into $M_a$ with $r,\eta$ fixed, and transfer the universal statement back up. Finally the original $r$'s are unbounded below $a$. Reflect the outermost existential into $M_a$ for each $\xi<a$ and transfer back. Thus $M\models T$.

This changes the second image. The distinguished graphs in (2) still have domain $N_{a+1}$.

### 2.2. A second model separates even arithmetic reflection

Use $R$ for uniform arithmetic $\Sigma^0_1$ reflection, as in the earlier papers. Set
$$
 S=T+\text{“there is an inaccessible }\gamma\text{ with }V_\gamma\models T\text{”}.
$$
By (1), $M_\mu$ satisfies the finitely many extra assertions of $T$. Inaccessibility of $\mu$ in $M$ supplies all of ZFC there by the usual uniform set satisfaction argument. In particular replacement for each formula follows by bounding the ranks of the values of a function on a domain of size less than $\mu$. Hence **$M\models S$**.

Run the proof-line interpretation of [G §4][G] and [the full-rank draft §6][L] with this fixed additional conclusion in the final model. The added uses of (1) require only a fixed list of formulas. The satisfaction predicates inside (3) and the new rank-model assertion have set domains. For a supplied proof of a halting assertion, its lines are checked in this same model and the arithmetic conclusion is read back as in G. Subject to that uniform interpretation this gives
$$
 \mathrm{PA}+F\vdash R(S).
 \tag{4}
$$
For the direct obstruction to $T\vdash F$, even $F\Rightarrow\mathrm{Con}(T)$ over PA would suffice, assuming consistency of $T$.

Assume $S$ consistent. It proves $R(T)$ by its transitive rank model with the same natural numbers. Thus either a proof of $F$ in $T$ or a proof of $F$ in $\mathrm{PA}+R(T)$ would give a proof of $F$ in $S$. Equation (4) would give $S\vdash\mathrm{Con}(S)$, contrary to [Gödel's second incompleteness theorem][II]. In particular,
$$
 T\nvdash F,\qquad \mathrm{PA}+R(T)\nvdash F.
 \tag{5}
$$
Indeed $S$ itself cannot prove $F$. Consistency of $\mathrm{PA}+F$ would imply consistency of $S$ by (4). The same argument works for any fixed recursively axiomatized weakening whose proof translation into $T$ is verified in $S$.

The obstruction survives iterating arithmetic reflection. Put $T_0=T$, $T_{n+1}=T_n+R(T_n)$, and take the recursive union $T_\omega$. In $S$ induct on $n$ to show the same rank model satisfies $T_n$. At each step soundness in that model proves $R(T_n)$ externally to the rank, and arithmetic absoluteness puts it inside. This is a uniform induction with a recursive axiom predicate. Thus $S\vdash R(T_\omega)$ and even $\mathrm{PA}+R(T_\omega)\nvdash F$.

These are assertions about **provability**. They give no standard integer witnessing failure of F. They are compatible with every transitive model under consideration satisfying F when F is true in the standard natural numbers.

## 3. The two canonical ranks

Return to the original pair in $M$ and put
$$
 \theta=s(a)<b,\qquad \phi=s(b),\qquad X=N^a,\qquad Y=N^b.
$$
Write $Y_\xi=V_\xi^Y$ and similarly for $X$. We use
$$
                 X=Y_\theta,\qquad X_a=Y_a=N_a,\quad Y_b=N_b.
 \tag{6}
$$
Here is the argument for the first equality, which is stronger than agreement at $a+1$. Fix $\nu<\delta<a$ supercompact and extendible respectively in $M_a$. They retain these properties in both ambient test ranks by elementarity. The fixed-$\nu$ calculation of [G §3.2][G] yields $X\subseteq Y$ by agreement of the canonical predicates and constructible stages below $\theta$. Both ambient ranks see a proper class of extendibles by elementarity from the corresponding open ranks. The other equalities follow by definability in elementary ranks.

For the converse induct on the rank of $A\in Y_\theta$. Thus $A\subseteq X$ and $A\in M_\theta$. Given a nonempty small $w\in X$ as in G §3, take in $X$ a surjection $f:X_\xi\to w$ with $\xi<\delta$. In $Y$ the set $f^{-1}[A]$ has rank below $a$ and hence belongs to $X$. Its image under $f$ gives $A\cap w\in X$. The approximation lemma of G §3 inside $M_\theta$ now gives $A\in X$. This proves (6).

All ambient inaccessibles used below are rank-inaccessible in the corresponding canonical model whenever they are below its height. This means a limit above $\omega$ with no cofinal map from a smaller rank. The assertion follows from the ambient bounds on the sizes of those ranks. $X,Y$ are transitive models of ZF in the setup of G. In particular each restriction $j|N_a$ from (2) belongs to $Y$ by (6), since it is in $N$ and has rank below $b$ by ambient regularity.

## 4. Two maps with a common input and output

Fix **any finite list** $\Delta$ of formulas, each with a distinguished endpoint variable. In §5 we use just the two fixed formulas $W$ and $\operatorname{Row}$ defined there. A map $f:Y_a\to Y_b$ passes the test if it is elementary on these ranks and for each formula in the list and each finite parameter tuple from $Y_a$,
$$
 X\models\psi(a,\vec x)\quad\Longleftrightarrow\quad
 Y\models\psi(b,f\vec x).
 \tag{7}
$$
The tuple on the right is pointwise. Because the list is finite and $X=Y_\theta$ this is a single test definable in $Y$ with parameters. Inside $Y$ form
$$
 D_z=\{(r,m)\in a^2:\exists f\text{ passing (7) with }
        \operatorname{crit}(f)=r,\ f(r)=a,\ f(m)=z\},\qquad z<b.
$$
The existential is internal to $Y$. The graphs from the end of §3 pass the test by G §4. Code the relation by triples of ordinals below $b$. Its code belongs to $Y_{b+1}=N_{b+1}$ by (5) of G.

**Constancy.** For each pair $(r,m)$ the corresponding subset of $b$ belongs to $N$. By the $\omega$-club ultrafilter test of [G §5.1][G] at $b$, either that subset or its complement contains the cofinality-$\omega$ part of an ambient club in $b$. In $M$ choose such a club for each pair and intersect them. There are fewer than $b$ pairs. Take $z_0$ of countable cofinality in this intersection above $\theta$, and put
$$
 C=\{z\in(\theta,b):D_z=D_{z_0}\}.
$$
Then $C$ contains the cofinality-$\omega$ part of an ambient club. Crucially $C\in N_{b+1}$ by its definition using the coded relation. The ambient club used to find $z_0$ need not belong to $N$.

**Pullback.** By §2.1 take stationarily many $r<a$ with distinguished $J$ hitting $C$. In the ambient ranks the statement
$$
 \exists E\subseteq b\text{ club }\ \forall\xi\in E\
   (\operatorname{cf}(\xi)=\omega\ \Rightarrow\ \xi\in C)
$$
is absolute between $M$ and $M_\phi$ since all witnesses and tests fit. The analogous fact holds at $a,\theta$. Thus G (1) transfers this assertion to the preimage $C_r\subseteq a$ under $J$. This step uses the **ambient** test. For each $m\in C_r$ we have $J(m)\in C$ and $(r,m)\in D_{J(m)}$ by $J|N_a$. Therefore
$$
             m\in C_r,\ z\in C\quad\Longrightarrow\quad (r,m)\in D_z .
 \tag{8}
$$

For each such $r$ choose another such $\rho>r$. The intersection $C_r\cap C_\rho$ contains ordinals $m>\rho$ by intersecting two ambient clubs and taking a point of countable cofinality. For any $z\in C$ we now have maps $f,g$ satisfying (7) with
$$
 \operatorname{crit}(f)=r,\quad\operatorname{crit}(g)=\rho,\quad
 f(r)=g(\rho)=a,\quad f(m)=g(m)=z,\quad r<\rho<m<a.
 \tag{9}
$$
Neither map need be the original covering map. The presence of the specified $r$ and of the *same* $m$ is what makes the induction below possible.

**A single test height.** In $M$ choose for each $r$ in this stationary set one original $J_r$ hitting $C$, and put $h_r=J_r|N_a$. By regularity of $b$ choose **one** $z\in C$ above all $\sup h_r\,''a$ and above $\theta$. Choose an ambient inaccessible $\alpha$ with $z+\omega<\alpha<b$, possible since $M_b$ has a proper class of extendibles. Consider the following sufficient condition.
$$
\begin{gathered}
 \text{For one of these }r,\ \text{there is in }Y\text{ an elementary }
 u:Y_\alpha\longrightarrow Y_\beta,\quad
 \beta\text{ rank-inaccessible in }Y,\\
 u|Y_a=h_r,\qquad u(a)=b .
\end{gathered}
 \tag{10}
$$
In fact §5 uses only $\operatorname{crit}(u)=r,\ u(r)=a,\ u(a)=b$ and $\sup u\,''a<z$ in place of agreement with $h_r$. The selected $z,\alpha$ may depend on the local configuration and the fixed formulas. They are independent of the number of marks. **Equation (10) is an extra assumption.**

## 5. A single long row and two transfers suffice

This section proves an abstract sufficient condition for F. Assume (6) in the sense $X=Y_\theta$ for transitive ZF ranks with $\theta$ rank-inaccessible in $Y$, $\theta<b$, together with (9) for the formulas below and a map $u$ as in the relaxed form of (10). The critical points $r,\rho$ and endpoints $a,b$ are rank-inaccessible in $Y$. Assume $\theta<z$ and $z+\omega<\alpha<b$. All instances involving $Y$ can be evaluated by set satisfaction in the ambient model.

### 5.1. Tree facts and their use without Choice

Use the raw tree algebras $\mathcal L_s$ of [the audit §U1][A] with the notation of [U §§3–4][U]. Each label $x$ at width $s$ acts by enumerating its mask $A_x\subseteq s$ in increasing order through length $\ell(x)=\operatorname{otp}(A_x)$, then taking the value $s$. Let $d(x)$ be its first move, default $s$ for $e$. A proper tree has length less than $s$ and its children are indexed by $\mathcal L_{\ell(x)}$. Proper labels multiply by $x*y=C_x(R_{\ell(x)}y)$ where $C_x$ is the child rule. We import the following proved identities and constructions.

* Restriction $R_c$ to a smaller width clips the action and $d$ at $c$, composes, and is a surjective homomorphism. Raw padding leaves a tree unchanged while the marker increases, and is a homomorphism. A label padded from width $w$ either is $e$ or has first move less than $w$. The cut $P_p$ fixes inputs below $p$ and saturates from $p$ onwards.
* The algebra is left distributive with $e*x=x,\ x*e=e$ and
$$
             (x*y)\circ x=x\circ y,\qquad d(x*y)=x(d(y)).
 \tag{11}
$$
* Finitely generated subalgebras are finite. For each proper left factor the restrictions of all right factors in the generated algebra range over a finitely generated subalgebra at its shorter length, finite by induction on width. Thus only finitely many children can be reached. By well-founded induction on child rank there are finitely many reachable nodes from each generator, stopping at $e$. Every term value occurs among these nodes or is $e$ by induction on terms. This needs no dependent choice.

For clarity about absoluteness, if $\tau$ is rank-inaccessible then the whole computation through each $s<\tau$ belongs to $V_\tau$. In the finite-path coding of [A §U1][A], induct on width. The ranks of the earlier alphabets and tables are bounded together below $\tau$, since their index ordinal is below $\tau$. Taking finite paths, sets of node data and subsets for candidate trees stays below $\tau$, using the same bound for the countable sequence of finite constructions. Well-foundedness is tested by subsets of the nodes. The legality and restriction tables are subsets of bounded products of these sets and earlier ones, with the tests absolute by induction on children. This also gives agreement for all widths below $\theta$ between $X$ and $Y$.

At width $\tau$ each label individually is raw padded from a smaller width. A proper root has bounded mask since its length is less than $\tau$. By child induction each child has a least smaller supporting width. The domain $\mathcal L_{\ell(x)}$ belongs to $V_\tau$, so these widths are bounded together by rank-inaccessibility. Restrict above that bound, the length and the whole mask. The mask and all children are unchanged. This proves the assertion and $\mathcal L_\tau\subseteq V_\tau$ element by element. The identity is common to all widths. No well-ordering of the label sets was used.

### 5.2. The two formulas

$\operatorname{Row}(p,q,t,w,T)$ asserts that at some width $s>t$ there is a proper legal label $x$ with
$$
 d(x)=p,\qquad x(p)=q,\qquad x(q)=t,\qquad
 w<\ell(x)<t,\qquad R_t x=T,\quad T\in\mathcal L_w .
 \tag{12}
$$
Here $T$ at width $t$ is padded from $w$. There are no requirements about earlier marks in this formula.

$W(n;r,a;m)$ asserts the existence of $n\ge2$ increasing rank-inaccessible marks ending in $r,a$. For each mark $c$ except the first choose an ordinal $m_c$ strictly between its predecessor and $c$, with $m_a=m$. For each triple $p<q<t$ of marks require a witness to (12) with $w=m_t$ and impose two further conditions on these witnesses.

1. If $v$ immediately follows $t$, the witness width satisfies **$s<m_v$**.
2. For every mark $c\le t$ other than the first, the raw tree $R_c x$ belongs to $\mathcal L_{m_c}$.

The first requirement keeps even the rows ending *before* $c$ supported below $m_c$. A width bound of just $s<v$ would leave a gap in §5.5. These two fixed formulas, with endpoint $t$ and $a$ respectively, are the list in §4. There is no mention of $D_z,C$ or the transferring maps in either formula.

### 5.3. The top row

In $Y$ take $\ell=z+1$ and $s=u(\ell)>b$. Use the row of [U §4][U] with mask $u\,''\ell$ and child rule $y\mapsto u(y)$ on $\mathcal L_\ell$. Its first move is $r$ and it sends $r\mapsto a\mapsto b$. The ranks on both sides of $u$ compute the required smaller algebras correctly by §5.1.

Here are the checks of the row construction. At width $v\le s$ put $q_v=\operatorname{otp}(u\,''\ell\cap v)$, so $v\le u(q_v)$. Through $r$ take the identity. Above $r$ take mask $u\,''q_v$ and children $y\mapsto R_v u(y)$ for $y\in\mathcal L_{q_v}$. We have $q_v<v$ there, since otherwise closure under the image below $v$ would put $a,b<v$ while $v=q_v\le\ell<b$. The orbit crosses by clipping $r,a,b$ and saturating. Evaluation and the first-move test follow by applying $u$ then clipping. Membership of an image point $u(i)$ in the child mask is equivalent to $i$ belonging to the input mask, giving exact intersection. Products and the identity are preserved by elementarity and restriction. For $r<v\le a$ this is the initial-segment cut, since all inputs in $\mathcal L_r$ are individually fixed. For $v>a$ the mask has a gap at $r$. For any shorter prefix $w<v$ the full child rule is determined by
$$
 R_w R_v u(y)=R_w R_{u(q_w)}u(y)=R_w u(R_{q_w}y).
$$
Surjectivity of restriction gives the whole earlier rule. Through $r$ the restricted input is fixed. The children are already well-founded trees. These are the prefix and legality tests of the audit.

In particular $R_a x=P_r$, and $R_c x=e$ for $c\le r$. At both $z$ and $b$ the truncated mask is $u\,''a$ by $\sup u\,''a<z$ and $u(a)=b$. For every $y\in\mathcal L_a$ take a supporting width $\eta<a$ by §5.1. Then $u(y)$ is padded from $u(\eta)<z$. Thus the children at $z$ and $b$ agree as raw trees, giving
$$
                     R_b x=R_z x\in\mathcal L_z .
 \tag{13}
$$
Equality of the masks alone would have been inadequate.

### 5.4. Induction

We prove $X\models W(n;r,a;m)$ for every $n\ge2$. Two marks need no rows. Given the old array in $X$, retain it in $Y$ and append $b$ with $m_b=z$. Every old width is below $\theta<z$, so the newly imposed bound for old terminal triples holds. All old marks remain rank-inaccessible by agreement below $\theta$. Use §5.3 for $(r,a,b)$, noting $r<m$ so its cut at $a$ is supported at $m$.

For each other new triple use (7) for (12) on an old terminal row. In this table $p,q<r$ are old marks.

| New triple | Old triple | Map |
|---|---|---|
| $(p,q,b)$ | $(p,q,a)$ | $f$ |
| $(p,a,b)$ | $(p,r,a)$ | $f$ |
| $(p,r,b)$ | $(p,r,a)$ | $g$ |

The old parameter $T=R_a x$ belongs to $\mathcal L_m\subset Y_a$. In each case the new terminal prefix is $F_0(T)\in\mathcal L_z$ for the indicated map $F_0$, and the new length is strictly between $z$ and $b$. Neither the old row itself nor its width has to lie in the domain of $F_0$.

Let $\xi=r$ for $f$ and $\xi=\rho$ for $g$. Since $\xi<m$, restriction of $T$ at $\xi$ can be computed inside $Y_a$. As $F_0(\xi)=a$ and $R_\xi T\in\mathcal L_\xi\subseteq Y_\xi$ is fixed,
$$
             R_a F_0(T)=F_0(R_\xi T)=R_\xi T .
 \tag{14}
$$
The right side is padded from $\xi<m$ at width $a$. At every earlier mark $c\le r$ further restriction therefore recovers $R_c T$, which had the required old support. This verifies both extra conditions in §5.2.

We have proved $Y\models W(n+1;a,b;z)$. Apply (7) backwards via $f$ using $f(r)=a,\ f(m)=z$ and the endpoint convention. This gives $X\models W(n+1;r,a;m)$ and completes induction.

### 5.5. Finite extraction

In $Y$ take an array from $X$ for $n\ge\max(k,3)$. Pad all rows to width $\theta$ and generate the algebra $H$ from them, $e$, and all marked cuts. For every mark $c$ except the first, the images under $R_c$ of **all** generators are padded from $m_c$. For the cuts this uses the gap after the predecessor. For the rows it uses the two conditions of §5.2 according as the row ends before $c$ or at or after $c$. Since restriction and padding are homomorphisms,
$$
       y\in H,\quad d(y)<c\qquad\Longrightarrow\qquad d(y)<m_c .
 \tag{15}
$$
For the row ending at $t$ with next mark $v$, every such input below $t$ is below $m_t<\ell(x)$. Its output is ordinary, hence below the old width $s<m_v<v$, and padding preserves it.

By §5.1 the algebra is finite. Each generator has $x^3(d(x))=\theta$ since a triple row saturates at its third mark. By (11) the property propagates to products via $(x*y)^3(d(x*y))=x(y^3(d(y)))$. Thus
$$
 L_x^3(y)=e\quad\Longleftrightarrow\quad x^3(d(y))=\theta
 \quad\Longleftrightarrow\quad d(x)\le d(y)
$$
by uniqueness of $e$ at the marker, monotonicity and fixation below $d(x)$. The levels are exactly the realized first moves, with their actions given by (11). All marks occur by the cuts, and (15) proves the interval test even at unmarked levels. Thin to $k$ marks. This proves F from the extra extension.

## 6. What to try next

Under the earlier imports, trying to derive (10) for one of these configurations from the original theory alone runs into §2. More precisely, one can include the local hypotheses used in §§3–4 for the distinguished pair as fixed additional assertions in the interpreted theory, since they hold in $M$. The same argument as §2.2 applies to that strengthening. A derivation of (10) there would give F and would contradict incompleteness under the corresponding consistency assumption.

The first useful open comparison is whether a **separate** upper hypothesis, for example a standard hugeness hypothesis, supplies the abstract configuration of §5. That question only asks for two transfers for the fixed formulas and one longer map. It does not require producing Goldberg's model, proving the new upper hypothesis from F, or making one coherent sequence of maps cofinal below $b$. No such construction from hugeness is proved here. I have also not established relative consistency of the additional extension together with the entire canonical configuration. The implication of §5 is a sufficient-condition theorem.

The closest arguments are [the project's upper bound §§2–5,7][U], [the upper audit §U1][A], [the earlier higher-truth comparison][H], [the canonical-model draft §§3–5][G] and [the literature review][Lit]. The main change from U is that a common input and output for two transfers allows one to push a support bound through an induction. There is no search for longer rows once the number of marks is given. The prior [Hu benchmark][Hu] and the question of strictness below LT are unchanged.

**Decision. Continue with F.** Stop trying to reverse the exact lower-bound theory. For independent review prioritize the uniform use of (1) in (4), the transfer of the ambient club test in §4, the entire child rule in (13), and the strict nonterminal width bound used in (15).

[G]: ../canonical-model/README.md
[CM]: https://github.com/catskillsresearch/im_od_lc/blob/4c9e73babe0e1812457f12d014f8bbd1a20d2442/sources/berkeley2026_canonical_model.pdf
[U]: ../exact-structural-reflection/F-almost-2-huge-upper.md
[A]: ../full-domain-triples/reports/F-upper-bound-audit.md
[L]: ../columns-and-reflection/F-full-rank.md
[H]: ../columns-and-reflection/F-truth-above-the-image.md
[bare]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[II]: https://plato.stanford.edu/entries/logic-provability/
[Lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
