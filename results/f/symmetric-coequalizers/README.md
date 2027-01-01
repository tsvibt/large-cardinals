> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-symmetric-coequalizers, commit 18bda1bb48d2, path jobs/2026-12-27-f-symmetric-coequalizers/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The Theorem in "The equivalence" (formula (2), proved in sections 1 to 4, over PA) is checked by a second reader (two reports, both by Claude, claude-opus-5-6). Changes at import: 5 links remapped; one heading renamed. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md), for that claim only.

# F via coequalizers and coimages

27 December 2026 · [Original F][orig] · [Proof of equivalence](#the-equivalence) · [Finite checks](#examples-and-checks) · [Project guide](../../../method/criteria.md)

The question concerns two sequences of quotients of a single object. One records when successive powers of an endomorphism agree after taking a quotient. The other records how small a quotient each power can factor through. Can we prescribe the same four objects in opposite orders?

## The symmetric categorical formulation

Consider a finite category $\mathcal C$ satisfying three conditions.

1. **Its epimorphisms form a linear order.** The objects are linearly ordered so that there is exactly one epimorphism $B\twoheadrightarrow A$ whenever $A\le B$, and no other epimorphisms.
2. **Endomorphisms transport functorially.** There is a covariant functor $\operatorname{End}:\mathcal C\to\mathbf{Mon}$ assigning each object its endomorphism monoid, such that for every $f:X\to Y$ and $u:X\to X$, writing $f_*=\operatorname{End}(f)$, we have $f_*(u)\circ f=f\circ u$.
3. **Consecutive powers admit coequalizers.** For each endomorphism $x:X\to X$ and every integer $i\ge0$, the pair $x^i,x^{i+1}$ has a coequalizer.

Write $\operatorname{coeq}(f,g)$ for the coequalizer object and $\operatorname{coim}(f)$ for the smallest quotient of the source through which $f$ factors.

**Principle F (symmetric categorical form).** For every $n\in\mathbb N$ there exists such a category with a distinguished set of $n$ objects such that every increasing quadruple of distinguished objects $A_0\lt A_1\lt A_2\lt A_3$ admits an endomorphism $x$ of $A_3$ satisfying

$$
\boxed{\displaystyle
\operatorname{coeq}(x^i,x^{i+1})
=A_i
=\operatorname{coim}(x^{3-i})
\qquad(0\le i\le 3).}
\tag{1}
$$

Powers denote composition, with $x^0=1_{A_3}$. The category and functor are chosen once for $n$. The endomorphism may depend on the quadruple.

| $i$ | Coequalizer | Required object | Coimage |
|---|---|:---:|---|
| 0 | $\operatorname{coeq}(1,x)$ | $A_0$ | $\operatorname{coim}(x^3)$ |
| 1 | $\operatorname{coeq}(x,x^2)$ | $A_1$ | $\operatorname{coim}(x^2)$ |
| 2 | $\operatorname{coeq}(x^2,x^3)$ | $A_2$ | $\operatorname{coim}(x)$ |
| 3 | $\operatorname{coeq}(x^3,x^4)$ | $A_3$ | $\operatorname{coim}(1)$ |

### Conventions

We write $gf=g\circ f$. A finite category has finitely many objects and arrows. An epi $p$ satisfies $hp=kp\Rightarrow h=k$. Under condition 1, each object has a unique epi to every smaller object and to itself. In a nonempty category the least object has only its identity as an outgoing epi. Other arrows are allowed in either direction. In particular, an object can have many endomorphisms even though its only epic endomorphism is its identity. Every isomorphism is an identity since it and its inverse are both epic, so the objects in (1) are unambiguous.

Write $p^X_I:X\twoheadrightarrow I$ for the unique epi when $I\le X$. By uniqueness $p^J_I p^X_J=p^X_I$ whenever $I\le J\le X$. We use the [smallest-quotient convention for coimage][coimage]. Explicitly,

$$
\operatorname{coim}(f:X\to Y)
=\min\{I\le X:\exists h:I\to Y,\ f=h p^X_I\}.
$$

The minimum exists by finiteness and the identity quotient. For $u,v:X\to X$, the equality $\operatorname{coeq}(u,v)=I$ means that $p^X_Iu=p^X_Iv$ and **every** $h:X\to Z$ with $hu=hv$ factors uniquely through $p^X_I$. Here $Z$ is arbitrary. Coequalizers are epic by the uniqueness of the factorization. Both tests use the entire category, including unmarked objects.

In condition 2, each $f_*$ is a unital monoid homomorphism, $(gf)_*=g_*f_*$ and $(1_X)_*$ is the identity. This transport is part of the witness.

## The equivalence

### The original finite question

An **F-table** is a finite set $P$ with a binary operation $\ast$ and element $e$ satisfying

$$
e\ast y=y,\qquad y\ast e=e,\qquad
x\ast(y\ast z)=(x\ast y)\ast(x\ast z).
$$

Put $L_x(y)=x\ast y$ and $U_x=L_x^3$. Require

$$
x\preceq y\quad\Longleftrightarrow\quad U_x(y)=e
$$

to be a total preorder. Its classes under mutual comparison are the **levels**. Write $\delta(y)$ for the level of $y$ and $\infty=\delta(e)$. A label $x$ realizes $(a,b,c)$ if

$$
\big(\delta(x),\delta(x\ast x),\delta(x\ast(x\ast x))\big)=(a,b,c).
$$

The [original assertion][orig] $F(k)$ asks for an F-table with $k$ marked levels strictly below $\infty$ satisfying both rules.

* Every increasing marked triple is realized, including those ending at the last mark.
* For every increasing marked quadruple $a\lt b\lt c\lt d$, some $x$ realizing $(a,b,c)$ also satisfies $\delta(x\ast y)\lt d$ for **every** $y$ with $\delta(y)\lt c$.

Write $C(n)$ for the categorical assertion with $n$ marked objects and any finite number of additional objects.

**Theorem.** The two principles are equivalent over PA. More precisely,

$$
 F(n)\ \Longrightarrow\ C(n),\qquad
 C(\max\{4,k+1\})\ \Longrightarrow\ F(k).
\tag{2}
$$

The extra mark in the second implication lets us use (1) even for a triple ending at the last retained mark.

**Proof idea.** Push an object $I$ forward along an arrow by transporting a projection onto $I$. For an endomorphism $x$, this operation takes each coequalizer in (1) to the next one. The coimage of $x$ tells us where this operation reaches the top. Thus $\operatorname{coim}(x)=A_2$ says that *every* split quotient below $A_2$ is sent strictly below $A_3$ and $A_2$ itself is sent to $A_3$. We first recover a table from this observation. In the other direction we construct composition on an F-table and split its projections to obtain the category.

## 1. Transport of split quotients

We use the elementary facts below in both directions. In this section assume conditions 1 and 2. We show that condition 3 is equivalent to splitting every idempotent in this setting.

A **split quotient** of $X$ is an object $I\le X$ for which $p=p^X_I$ has a section $s:I\to X$, meaning $ps=1_I$. Then $r=sp$ is idempotent. We call $r$ a projection onto $I$. An idempotent **splits** if it arises this way. A map $h$ out of $X$ factors through $p$ exactly when $hr=h$, since then $h=(hs)p$. The splitting object of a projection is unique since any two splittings give isomorphic objects.

**Stabilization.** Condition 3 implies every idempotent $r$ splits. Take $p=\operatorname{coeq}(1,r)$, writing $p$ here for the quotient arrow. Since $rr=r$, write $r=sp$. Then $psp=pr=p$, so $ps=1$.

Conversely, suppose all idempotents split. Each endomorphism $x$ has an idempotent power $r=x^N$, by taking a sufficiently large multiple of a period of its powers. Write $r=sp$. Since $r$ commutes with $x$, we have $(pxs)^j=px^js$ for $j\ge1$. In particular $(pxs)^N=1$, so $pxs$ is an automorphism. It must be $1$. Thus $xr=rx=rxr=s(pxs)p=r$, and

$$
hx=h\quad\Longleftrightarrow\quad hr=h.
$$

It follows that $p$ coequalizes $1,x$ universally. We obtain all later coequalizers below.

**Pushforward.** Continue to assume all idempotents split. For a projection $r=sp$ and $f:X\to Y$,

$$
f_*r=1_Y\quad\Longleftrightarrow\quad fr=f.
\tag{3}
$$

The forward direction is equivariance. For the reverse, $p_*r=1_I$ since $(p_*r)p=pr=p$ and $p$ is epic. Therefore $r_*r=s_*(p_*r)=1_X$. If $fr=f$, then $f_*r=(fr)_*r=f_*(r_*r)=1_Y$.

The idempotent $f_*r$ splits. Write $\phi_f(I)$ for its splitting object. For any $v:Y\to Z$ we have

$$
\begin{aligned}
vf\text{ factors through }p
&\ \Longleftrightarrow\ vfr=vf\\
&\ \Longleftrightarrow\ (vf)_*r=1_Z\\
&\ \Longleftrightarrow\ v_*(f_*r)=1_Z\\
&\ \Longleftrightarrow\ v(f_*r)=v\\
&\ \Longleftrightarrow\ v\text{ factors through }p^Y_{\phi_f(I)}.
\end{aligned}
\tag{4}
$$

In particular $p^Y_{\phi_f(I)}$ is the pushout of $p$ along $f$. Indeed take $v=p^Y_{\phi_f(I)}$ to get the other side of the square. The universal property then follows from (4) by cancelling the two epis. This also shows independence of the section, since the two possible quotient arrows would factor through each other. Functoriality gives $\phi_{gf}=\phi_g\phi_f$ on split quotients, and $\phi_f(X)=Y$. The map is nondecreasing by (4) and nesting of the quotients.

Two useful cases follow.

* For a split epi $p:X\twoheadrightarrow D$, $\phi_p(I)=\min(I,D)$. When $I\le D$, use $p^X_I=p^D_I p$ and cancel $p$ in (4). When $D\le I$, every composite $vp$ already factors through $I$.
* For a section $s:D\to X$ of $p$, $\phi_s(I)=I$ for every split quotient $I\lt D$ of $D$, since $\phi_p\phi_s$ is the identity. Also $\phi_s(D)=X$.

In particular a projection onto $D$ fixes the split quotients below $D$ and sends all the others to $X$. We call this action the **cut at $D$**. Here a split quotient $I\le D$ of $X$ also splits off $D$. If $t$ is a section of $p^X_I$, then $p^X_D t$ is a section of $p^D_I$.

**Reading the two sequences.** If $x:X\to X$ and $Q_i=\operatorname{coeq}(x^i,x^{i+1})$, then $Q_0$ is the splitting object of the stable power of $x$, and

$$
 Q_{i+1}=\phi_x(Q_i).
\tag{5}
$$

Indeed $vx^{i+1}=vx^{i+2}$ exactly when $vx$ factors through $Q_i$. Apply (4). This proves existence and splitting of all the required coequalizers by induction, completing the converse to the first paragraph on stabilization.

For a split quotient $I$ of $X$, take $v=1_X$ in (4) to get

$$
 \phi_x^j(I)=X
 \quad\Longleftrightarrow\quad
 x^j\text{ factors through }p^X_I
 \quad\Longleftrightarrow\quad
 \operatorname{coim}(x^j)\le I.
\tag{6}
$$

In the category we construct from F, every epi will split. In an arbitrary categorical witness we will only need (6) for split quotients.

## 2. From the category to F

Fix $n=\max\{4,k+1\}$ marks and let $T$ be the largest marked object. Every marked object is a split quotient of $T$. Indeed each earlier mark occurs in a quadruple ending at $T$, and §1 shows that its coequalizer splits. The object $T$ need not be largest in the category.

### The table inside the endomorphisms

Use the set

$$
 P=\{g\in\operatorname{End}(T):g^4=g^3\},\qquad
 e=1_T,\qquad g\ast h=g_*h.
$$

It is closed since each $g_*$ is a monoid homomorphism. The two laws involving $e$ follow from functoriality and preservation of identities. Equivariance gives $(g\ast h)g=gh$, hence

$$
 L_{g\ast h}L_g=L_{(g\ast h)g}=L_{gh}=L_g L_h.
$$

Here $gh$ in the subscripts denotes ordinary composition, and we use $L_u=u_*$ for any endomorphism $u$ of $T$ when computing these maps. This proves left distributivity.

Let $I_g$ be the splitting object of $g^3$, which is idempotent. We claim that

$$
 U_g(h)=1_T
 \quad\Longleftrightarrow\quad
 g^3h^3=g^3
 \quad\Longleftrightarrow\quad
 I_g\le I_h .
\tag{7}
$$

Indeed $U_g(h)=(g^3)_*h$, whose cube is $(g^3)_*(h^3)$. A cube equals the identity only for an automorphism, hence here only for the identity. Apply (3) to $h^3$. For the second equivalence, $g^3h^3=g^3$ says that $g^3$ factors through the quotient onto $I_h$. Writing $g^3=s_gp^T_{I_g}$ and $p^T_{I_g}=p^T_{I_g}g^3$, we see that this is equivalent to $p^T_{I_g}$ factoring through $p^T_{I_h}$. Such a factorization exists precisely when $I_g\le I_h$. Indeed the intervening map $I_h\to I_g$ must be epic because the composite is epic.

Thus we have the required total preorder, and its levels are exactly the split quotients of $T$. Each is represented by its projection, and only $1_T$ has level $T$. Moreover,

$$
 \delta(g\ast h)=\phi_g(I_h),
\tag{8}
$$

since $(g_*h)^3=g_*(h^3)$.

### The marked trajectories

Choose marks $A\lt B\lt C\lt D$ and an endomorphism $x$ of $D$ witnessing (1). As $Q_3=D$, the last coequalizer arrow is $1_D$. Hence $x^3=x^4$. By (5) its cube splits onto $A$ and

$$
 \phi_x(A)=B,\qquad \phi_x(B)=C.
$$

For every split quotient $I\lt C$ of $D$ we also have $\phi_x(I)\lt D$ by (6) and $\operatorname{coim}(x)=C$.

Take $p=p^T_D$ with a section $s$ and set $g=sxp$. Then $g^m=sx^mp$ for all $m\ge1$, so $g\in P$ and $g^3$ splits onto $A$. By §1,

$$
 \phi_g=\phi_s\phi_x\phi_p.
$$

Every split quotient $I\le D$ of $T$ is also a split quotient of $D$ by §1. The formulas for $\phi_s,\phi_p$ therefore give $\phi_g(A)=B$, $\phi_g(B)=C$ and $\phi_g(I)\lt D$ for every level $I\lt C$. By (8) these are precisely the two moves and the full-domain bound for the row $g$.

Keep the first $k$ marks. Each is below $T$, and every triple of them has a fourth original mark above it. This proves both rules of $F(k)$.

## 3. From F to a monoid

We now start with an F-table. We will keep its levels and their actions, add an associative composition, and use the levels as the objects of a category. We include the table arguments so the proof is independent of earlier drafts. The first two steps also appear in the [square-root formulation][roots].

### 3.1. The action on levels

Every endomorphism $H$ of the table fixing $e$ satisfies $HL_y=L_{H(y)}H$ and $HU_y=U_{H(y)}H$. Thus it preserves the preorder and ties (equality of levels). Each $L_x$ is such an endomorphism. Write $f_x(\delta y)=\delta(x\ast y)$.

We call a level below the top **ordinary**. The top level is the singleton $\{e\}$ since $U_e$ is the identity. Reflexivity gives $U_x(x)=e$ and therefore

$$
 U_xL_x=U_x,\qquad U_x^2=U_x,\qquad
 x\preceq y\ \Longrightarrow\ U_xU_y=U_x.
\tag{9}
$$

The first equality follows from $U_x L_x=L_{U_x(x)}U_x$. Iterating it gives the second, and the last uses $U_xU_y=U_{U_x(y)}U_x$.

On levels $U_y$ acts as the cut at $\delta y$. It kills everything at or above that level by definition. If $\delta u\lt\delta y$, put $w=U_y(u)\ne e$. Since $U_y(w)=w$, we have $\delta w\lt\delta y$. By (9),

$$
 U_w(u)=U_wU_y(u)=U_w(w)=e,\qquad U_u(w)=U_uU_y(u)=e.
$$

Thus $w$ ties with $u$.

In fact $H$ is strictly increasing on levels until it reaches the top. For $\delta u\lt\delta y$ and $H(u)\ne e$, the value $U_{H(y)}H(u)=H(U_y(u))$ ties with $H(u)$, so it is nonidentity. This proves $\delta H(u)\lt\delta H(y)$. Counting the earlier images in a finite chain now gives $f_x(i)\ge i$. As $f_x^3$ is the cut at $\delta x$, $f_x$ fixes all levels below $\delta x$ and strictly raises every ordinary level at or above it.

### 3.2. One root per level

Call $r$ a root if $r\ast r=e$. Each level has a root. For $x\ne e$ take $r=U_{x\ast x}(x)$, which ties with $x$ by the cut law and satisfies $r\ast r=U_{x\ast x}(x\ast x)=e$. At the top use $e$. For every root, $L_r^2=L_{r\ast r}L_r=L_r$, so $L_r=U_r$.

We need actual roots as objects and must justify identifying tied roots. Take the equivalence relation generated by

$$
 (r,t),\quad(r\ast y,t\ast y)
 \qquad(r,t\text{ tied roots},\ y\in P).
$$

All these pairs are tied, since tied roots act by the same cut on levels. Left multiplication preserves these generating pairs by left distributivity and preservation of tied roots. Right multiplication of the first type gives the second type.

For the second type, it suffices to consider roots at an ordinary level $j$ with $r\ast y\ne e$. Then $\delta y\lt j$. Let $i$ be the immediate predecessor of $j$. The row of $y$ raises $i$ to at least $j$. As $L_{r\ast y}L_r=L_rL_y$ and $L_r$ fixes $i$ on levels, $L_{r\ast y}$ kills $i$ and therefore also $j$. In particular $(r\ast y)\ast r=e$. Applying left distributivity twice gives

$$
 (r\ast y)\ast z=(r\ast y)\ast(r\ast z)=r\ast(y\ast z),
$$

and likewise for $t$. Thus right multiplication preserves the relation as well. If $r\ast y=e$, the tied value $t\ast y$ is also $e$. If $j$ is the top then $r=t=e$.

This gives a congruence contained in the tie relation. Its quotient keeps $e$ a singleton, so all tests for equality with $e$ are unchanged, including the comparison and root tests. We have preserved the levels and their actions, with exactly one root per level. We use $P$ for this quotient, identify levels with roots, and write $1=e$ for the top. Now $x\ast i$ is literally the root $f_x(i)$ for each root $i$, and

$$
 i\ast j=\begin{cases}j&j\lt i,\\1&i\le j.\end{cases}
\tag{10}
$$

### 3.3. Composition

There is a monoid product on these same labels, written by juxtaposition. We give the construction and normal-form argument since different labels can act identically on levels.

Use words in the labels, with $1$ erased. For each adjacent pair of nonidentity letters allow the reduction

$$
 (u,v)\ \longrightarrow\ (u\ast v,u),
\tag{11}
$$

again erasing any $1$ produced.

**Termination.** Number the levels consecutively from $0$ to the top $N$. Use the lexicographic measure consisting of word length, the sum of $N-\delta(v)$ over the letters $v$, and the number of strict inversions in the level sequence. If $\delta u\le\delta v$, the level of $v$ rises or a letter disappears. If $\delta v\lt\delta u$, the two levels swap and remove an inversion.

**Uniqueness.** Disjoint reductions commute. On a triple $(u,v,w)$, applying (11) at positions $1,2,1$ gives
$((u\ast v)\ast(u\ast w),u\ast v,u)$.
Using positions $2,1,2$ gives
$(u\ast(v\ast w),u\ast v,u)$.
These agree by left distributivity. We may do this calculation before erasing identities, since each exchange involving $1$ projects to a step with no change after erasure. Thus both first reductions have a common descendant. Induction on the termination measure gives a unique normal form.

Every word with two or more letters admits a reduction, so normal forms are single letters or the empty word $1$. Multiplication by concatenation followed by normalization is associative because reductions can be performed in any word context. Call this monoid $M$.

For fixed $x$, applying $L_x$ to each letter respects (11) by left distributivity, including identity erasure. Also the composite of the row maps of a word is invariant under (11). Thus

$$
 (x\ast y)x=xy,\qquad L_{xy}=L_xL_y,\qquad
 x\ast(yz)=(x\ast y)(x\ast z).
\tag{12}
$$

These are the application and composition laws for an LD-monoid. The middle identity gives $L_{x^3}=U_x$, so $x^3\ast x=1$ by reflexivity of the original comparison. The first identity then gives $x^4=(x^3\ast x)x^3=x^3$. Here and below powers of monoid elements use composition.

The idempotents of $M$ are exactly the roots. If $x\ast x=1$ then $xx=x$. If $xx=x$ then $L_x^2=L_x$, so $x\ast x=U_x(x)=1$. For $i\le j$ idempotents, (10) and (11) give $ij=ji=i$. Thus their product is minimum. Finally, for an idempotent $i$ and any $u\in M$,

$$
 iui=i(u\ast i)u=iu,
\tag{13}
$$

because $u\ast i$ is an idempotent at least $i$.

## 4. From the monoid to the category

### Objects and arrows

Take the **Karoubi envelope** of $M$. Explicitly, the objects are the idempotents, in their level order, and

$$
 \mathcal C(X,Y)=\{f\in M:Yf=f=fX\}.
$$

A label is taken with its source and target. Composition is multiplication in $M$ and $1_X$ is the label $X$. Every idempotent $I$ in $\mathcal C(X,X)$ satisfies $I\le X$ and splits through the object $I$, using the label $I$ for both arrows. In particular, for $I\le X$ there is a split epi $p^X_I:X\to I$ with label $I$.

**These are all the epimorphisms.** First, any epic endomorphism $f$ of $Y$ satisfies $f^4=f^3$, so cancelling $f$ three times gives $f=1_Y$.

Suppose $f:X\to Y$ is epic. If $X\lt Y$ then $f p^Y_X$ is an epic endomorphism of $Y$, hence $1_Y$. The map $p^Y_X$ already has a right inverse, so it would be invertible. But for the chosen section $s$ we have $s p^Y_X=X\ne Y=1_Y$, a contradiction.

Thus $Y\le X$. By (13), $fY=YfY=Yf=f$. Hence the label $f$ also gives an endomorphism of $Y$ and the original arrow factors as $X\xrightarrow{p^X_Y}Y\xrightarrow{f}Y$. This second arrow must be epic, hence the identity. The original arrow is $p^X_Y$.

### Transport

Given $f:X\to Y$ and $u:X\to X$ put

$$
 f_*u=Y(f\ast u).
\tag{14}
$$

This belongs to $\mathcal C(Y,Y)$ by (13). The map $z\mapsto Yz$ preserves products since $YzY=Yz$. Together with (12) this proves multiplicativity. Since $fX=f$ and $X\ast X=1$,

$$
 f\ast X=(fX)\ast X=f\ast(X\ast X)=1,
$$

so $f_*1_X=1_Y$. Equivariance follows from (12),

$$
 (f_*u)f=Y(f\ast u)f=Yfu=fu.
$$

For the identity arrow this gives $(1_X)_*u=u$. If $g:Y\to Z$ then $g\ast Y=1$ by the same calculation as for $f\ast X$. Hence

$$
 g_*(f_*u)=Z\big(g\ast(Y(f\ast u))\big)
 =Z(g\ast Y)((gf)\ast u)=(gf)_*u.
$$

This proves condition 2. Since every idempotent splits, §1 gives condition 3.

### The symmetric quadruple

Keep the $n$ marked levels as marked objects. Given $a\lt b\lt c\lt d$ among them, choose a table witness $t$ for the quadruple. We have

$$
 f_t(a)=b,\qquad f_t(b)=c,\qquad f_t(c)=1,\qquad
 f_t(i)\lt d\quad(i\lt c).
$$

The third equality is $U_t(t)=e$ on levels. The last inequality is the full-domain rule of F.

Take $x=dt$ as an endomorphism of $d$, which is possible by (13). For $i\le d$ use the projection with label $i$ in (14). Its transport is itself an idempotent label, hence the object through which it splits. By (10) and (12),

$$
 \phi_x(i)=d(x\ast i)=d\big(d\ast(t\ast i)\big)=\min(d,f_t(i)).
\tag{15}
$$

Here multiplication of roots takes the minimum, while $d\ast(-)$ fixes roots below $d$ and sends the others to $1$. In particular $\phi_x$ fixes everything below $a$, takes $a$ to $b$, $b$ to $c$, and takes exactly the interval $[c,d]$ to $d$. It is strictly increasing up to and including $c$ by §3.1 and the full-domain rule.

Consequently $\phi_x^3$ fixes the objects below $a$ and sends all objects at or above $a$ to $d$. The power $x^3$ is idempotent. By §1 its action $\phi_{x^3}=\phi_x^3$ is a cut at its splitting object. The least input sent to $d$ is $a$, so the splitting object is $a$. Equations (5) and (15) give the coequalizers $a,b,c,d$ in succession.

For the coimages, the successive inverse images of the top are

$$
 \{d\},\quad \phi_x^{-1}\{d\}=[c,d],\quad
 (\phi_x^2)^{-1}\{d\}=[b,d],\quad
 (\phi_x^3)^{-1}\{d\}=[a,d].
$$

Indeed strict increase up to $c$ makes $b$ the first input reaching at least $c$, and $a$ the first reaching at least $b$. By (6) the four left endpoints are the coimages of $1_d,x,x^2,x^3$ respectively. This is exactly (1).

This proves $F(n)\Rightarrow C(n)$, including $n\lt4$ where the quadruple requirement is empty. Together with §2 it proves (2). $\square$

### Arithmetic scope

Both statements quantify over codes for finite tables. For the category these include source and target, identities and composition, the transport maps, the object order and the marks. In condition 3 one can stop at the first repeated power, or use the equivalent finite splitting test in §1. All the universal properties quantify over finite sets of arrows. In particular both principles have $\Pi^0_2$ form.

The reductions are uniform in PA. Splittings, quotients and representatives can be chosen by finite search. The congruence in §3.2 uses connected components of a finite graph. The word argument in §3.3 uses ordinary induction on three natural numbers in lexicographic order, with the last two coordinates bounded in terms of the initial length and the number of levels. In particular the product table itself only needs reductions starting with words of length two. No compactness or infinite-category assumption enters either implication.

## Examples and checks

Here numbers denote **labels**, including $0$ for the monoid identity. Start with the classical Laver table on residues modulo $8$, using $0$ for $8$. One can reproduce it by taking $0\ast j=j$, $i\ast 0=0$, $i\ast 1=i+1\bmod 8$, and filling out the remaining rows in descending order of $i$ by $i\ast(j+1)=(i\ast j)\ast(i\ast 1)$ for $1\le j\le6$.

The category of §4 has 43 arrows and four objects ordered $7\lt6\lt4\lt0$. Mark all four. For the endomorphism with label $1$ on object $0$, the powers starting at the identity are $0,1,3,7,7$. The coequalizers are $7,6,4,0$, and the coimages of the first four powers are $0,4,6,7$. Thus it witnesses $C(4)$. The categorical formulation lets us mark the top.

Here is a comparison in the table modulo $16$, whose objects are ordered $15\lt14\lt12\lt8\lt0$. The entries are labels, so $1_X$ is labelled $X$.

| Object $X$ | Arrow $x$ | $x^0,x^1,x^2,x^3,x^4$ | Coequalizers | Coimages in reverse |
|---|---|---|---|---|
| $8$ | $9$ | $8,9,11,15,15$ | $15,14,12,8$ | $15,14,12,8$ |
| $0$ | $5$ | $0,5,7,15,15$ | $15,14,8,0$ | $15,14,12,0$ |

In the second row, if we mark $15,14,8,0$, the coequalizers alone appear to work. But $x$ already factors through the **unmarked** object $12\lt8$. Equation (6) shows exactly where the full-domain condition fails.

Run `node check.mjs` for the [finite checks](check.mjs). The script constructs the examples and tests the axioms, including epimorphism by cancellation and coequalizer by all factorizations into every target. It checks the two translations on every increasing quadruple in these examples, allowing the top as fourth object. The last example is the [original 31-label witness][orig] obtained by deleting $1$ from the table modulo $32$. Its four marked objects are $31,30,28,16$ and $x=17$ works on $16$.

| Labels | Objects | Arrows | Endomorphisms tested | Distinct quadruples satisfying (1) |
|---:|---:|---:|---:|---:|
| 8 | 4 | 43 | 15 | 1 |
| 16 | 5 | 108 | 31 | 2 |
| 31 | 6 | 256 | 62 | 4 |

These computations illustrate the proof. The general equivalence above is a paper proof.

## Why require the functor?

The intended example of transport is application of one elementary embedding to another. The identity $(x\ast y)x=xy$ becomes the equivariance law of condition 2. The functor makes this law coherent under composition and gives the pushforward calculation (4).

**Omit condition 2 and there is an elementary construction for every $n$.** Take the finite ordinals $[m]=\{0,\ldots,m-1\}$ for $0\le m\le 2^n$. Use all strictly increasing maps from an initial segment of the source into the target, with partial composition. The epis are precisely the truncations onto smaller or equal ordinals. Indeed an arrow missing an output $i$ cannot distinguish postcomposition by the partial identities on $[i]$ and $[i+1]$. A surjective increasing arrow must be the corresponding truncation. Coimage is the object whose size is the length of the domain of definition.

For an endomorphism $x$ of $[m]$, give undefined values the value $m$ and fix $m$. Let $a$ be its first nonfixed input, or $m$ if it is the identity. Then $\operatorname{coeq}(x^j,x^{j+1})=[x^j(a)]$. The powers agree below $a$. From $a$ onwards both values are at least $x^j(a)$, and at $a$ they differ whenever $x^j(a)\lt m$. Thus a postmap equalizes exactly when its domain has length at most $x^j(a)$. This is precisely the condition for factoring uniquely through truncation onto $[x^j(a)]$.

Mark the objects of sizes $1,2,4,\ldots,2^{n-1}$ for $n\ge1$. On any four such sizes $a\lt b\lt c\lt d$, use the following partial endomorphism of $[d]$.

$$
 x(i)=\begin{cases}
 i&i\lt a,\\
 b+i-a&a\le i\lt b,\\
 c+i-b&b\le i\lt c,\\
 \text{undefined}&c\le i\lt d.
 \end{cases}
$$

Since $b-a\le c-b\le d-c$, each translated interval fits into the next one. The coequalizer sizes are $a,b,c,d$ and the successive domains have lengths $d,c,b,a$. This gives (1).

The obstruction to transport is visible on $[4]$ for $n\ge2$. Let $f=(0,2,3)$ and $u=(1,2)$ list the outputs on their respective initial domains. For $vf=fu$ we would need $v(0)=2$ and $v(2)=3$, leaving no value for $v(1)$. Even this single instance of equivariance fails.

## Context

The [original question][orig] and the [square-root reduction][roots] supply the starting point. For the algebraic background see [Dougherty and Jech][dj] on finite left-distributive algebras and embedding algebras, and [Van Name][vn] on composition and critical points in generalized Laver tables. The specific point here is the simultaneous prescription of two sequences of categorical quotients. See the [project literature review][prior] for nearby questions. Priority remains open.

**Continue.** This is another statement of F over PA. Its finite data consist of arrows, their transport and marked objects. Removing transport gives the elementary construction above. The [bounds and their review status][bounds] for F transfer directly, with no new large-cardinal estimate claimed here. Whether F implies the Laver period principle over PA remains a separate question.

[orig]: ../full-domain-triples/README.md#the-finite-question
[roots]: ../probabilistic-square-roots/README.md#21-make-the-roots-unique
[coimage]: https://www3.risc.jku.at/education/courses/ss2012/alg-alggeo/categories-part1.pdf#page=21
[dj]: https://arxiv.org/abs/math/9209202
[vn]: https://arxiv.org/abs/1812.02761
[prior]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[bounds]: ../full-domain-triples/README.md
