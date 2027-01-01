> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-probabilistic-square-roots, commit bb49ab2de817, path jobs/2026-12-27-f-probabilistic-square-roots/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader, reported by the source (the reader was an AI agent). Confirmed here for the Theorem in "The equivalence" (formula (2), over PA): checked by a second reader (two reports, both by Claude, claude-opus-5-6). Changes at import: 7 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md), for that theorem.

# F as a probability question about square roots

## The question

Consider a finite left-distributive algebra

$$
x(yz)=(xy)(xz)
$$

with a distinguished element $p$ whose square roots $C=\{u:u^2=p\}$ are linearly ordered by

$$
u\le v\quad\Longleftrightarrow\quad uv=p
\qquad (u,v\in C).
$$

Sample four elements independently and uniformly, and square each of them.

The sample succeeds if the results are four distinct square roots of $p$ and, writing them in increasing order $a\lt b\lt c\lt d$, some element $x$ satisfies

$$
\boxed{\quad ax=p,\qquad xa=b,\qquad xb=c,\qquad xc^-\lt d.\quad}
\tag{1}
$$

Here $c^-$ is the immediate predecessor of $c$ among **all** square roots of $p$.

**Can the probability of success be made arbitrarily close to one by choice of the algebra?**

We use $u^2=uu$. The element $p$ is part of the choice and has no assumed identity law. The witness $x$ ranges over the whole algebra. The last test requires $xc^-\in C$ as well as the indicated strict inequality. Sampling is with replacement, so the multiplicities of entries on the diagonal matter.

Write $\mathsf{PS}(n)$ for the assertion that **there exist** a finite algebra $A$ and $p\in A$ as above with

$$
n\,\big|\{(y_1,y_2,y_3,y_4)\in A^4:\text{the sample fails}\}\big|
\lt |A|^4 .
$$

Thus the question asks whether $\mathsf{PS}=\forall n\ge 1\ \mathsf{PS}(n)$ holds. Here each ordered tuple is counted once. The inequality is exactly the requirement that the success probability exceed $1-1/n$.

## The equivalence

**Theorem.** $\mathsf{PS}$ is equivalent over PA to the [original full-domain triples principle F][F]. More precisely,

$$
\begin{aligned}
F(12n+2)&\ \Longrightarrow\ \mathsf{PS}(n) &&(n\ge1),\\
\mathsf{PS}\left(\binom{h}{4}\right)&\ \Longrightarrow\ F(k) &&\bigl(h=\max\{4,k+1\}\bigr).
\end{aligned}
\tag{2}
$$

This is a proof on paper of the equivalence of the two uniform principles. It leaves F itself unsettled. See the [adversarial review and finite checks](REVIEW.md).

**Proof idea.** In one direction, make each level an actual square root. To give a root more probability mass, make copies of an element that squares to it. In the other direction, take a sample large enough to contain a set on which every quadruple works. The main algebraic issue is then to reconstruct the three-step comparison of F from (1), even though $p$ need not act as an identity.

### The original F

Put $L_x(y)=xy$ and $U_x=L_x^3$, with the exponent denoting iteration. An F-table is a finite left-distributive algebra with an element $e$ satisfying $ey=y$ and $ye=e$ for all $y$, in which

$$
x\preceq y\quad\Longleftrightarrow\quad U_x(y)=e
$$

is a total preorder. Its equivalence classes are the **levels**, ordered by the induced linear order. Write $\delta(y)$ for the level of $y$ and $\infty=\delta(e)$. A row $x$ realizes a triple $(a,b,c)$ if

$$
(\delta(x),\delta(xx),\delta(x(xx)))=(a,b,c).
$$

$F(k)$ asks for such a table with $k$ distinct marked levels below $\infty$ satisfying both rules.

1. Every increasing marked triple is realized.
2. For every increasing marked quadruple $a\lt b\lt c\lt d$, some row $x$ realizing $(a,b,c)$ also satisfies $\delta(xy)\lt d$ for **every** $y$ with $\delta(y)\lt c$.

The row can depend on the quadruple. Rule 1 includes triples ending at the last mark. The original F is $\forall k\ge0\ F(k)$. See also the [project's Lean definition][Lean].

## 1. Elementary facts about F-tables

Write $s(x)=xx$. In any left-distributive algebra every left translation is an endomorphism. Thus $s$ commutes with left translations and

$$
s^2(x)=(xx)(xx)=x(xx),\qquad s^3(x)=x(x(xx))=U_x(x).
\tag{3}
$$

Throughout, a superscript on a map denotes iteration. Products of maps act from right to left.

In an F-table, say that $u$ and $v$ *tie* if each is below or equal to the other in the preorder. Write $u\prec v$ for strict comparison and call levels below $\infty$ ordinary. Any endomorphism $T$ fixing $e$ satisfies
$TL_y=L_{T(y)}T$ and $TU_y=U_{T(y)}T$. It therefore preserves the preorder and ties. This applies to every left translation. The top level is the singleton $\{e\}$ because $U_e$ is the identity. Reflexivity gives $U_x(x)=e$, hence

$$
U_xL_x=U_x,\qquad U_x^2=U_x,\qquad
x\preceq y\ \Longrightarrow\ U_xU_y=U_x.
\tag{4}
$$

For the last identity use $U_xU_y=U_{U_x(y)}U_x$.

**Cuts.** On levels, $U_y$ fixes everything below $\delta(y)$ and sends the rest to $\infty$. Indeed, if $u\prec y$, then $w=U_y(u)\ne e$ is fixed by $U_y$, so $w\prec y$. By (4),

$$
U_w(u)=U_wU_y(u)=U_w(w)=e,\qquad U_u(w)=U_uU_y(u)=e.
$$

Thus $w$ ties with $u$.

**Strict increase before the top.** If $u\prec y$ and $T(u)\ne e$, then $U_{T(y)}T(u)=T(U_y(u))$ ties with $T(u)$ and cannot equal $e$. Hence $T(u)\prec T(y)$.

Write $f_x(\delta(y))=\delta(xy)$. The preceding fact implies $f_x(i)\ge i$ on the finite chain, by counting the distinct earlier images when $f_x(i)$ is finite. Its third iterate acts as the cut at $\delta(x)$. Therefore $f_x$ fixes levels below $\delta(x)$ and strictly raises all ordinary levels at or above $\delta(x)$. These are the [usual level laws][Laws].

## 2. From F to the probability question

### 2.1 Make the roots unique

Every level contains a square root of $e$. Indeed $r=U_{xx}(x)$ satisfies $rr=U_{xx}(xx)=e$. For $x\ne e$, the level of $xx$ is strictly higher than that of $x$, so $r$ ties with $x$. For $x=e$ take $r=e$.

If $rr=e$, then $L_r^2=L_{rr}L_r=L_r$, hence $L_r=U_r$. Such a row acts as a cut on levels. We now give the quotient argument in detail because equality of levels by itself need not be a congruence. This is a version of the project's [canonical cut argument][Cut].

Take the equivalence relation generated by all pairs

$$
(r,t),\qquad (ry,ty)
\tag{5}
$$

where $r,t$ are tied square roots of $e$ and $y$ is arbitrary. Each pair is tied because $L_r$ and $L_t$ cut at the same level. Left multiplication preserves ties and sends roots to roots, hence takes either kind of pair to one of the same kind by left distributivity. Right multiplication takes the first kind to the second.

For right multiplication of a pair of the second kind, we may assume $r,t$ have the same ordinary level $j$ and $ry,ty\ne e$. Otherwise the pair is equal. Then $\delta(y)\lt j$, so $j$ has a predecessor $i$. The row of $y$ raises $i$ to at least $j$. Since $L_{ry}L_r=L_rL_y$ and the cut $L_r$ fixes $i$ on levels, $L_{ry}$ sends $i$ to the top. Monotonicity gives $(ry)r=e$. It follows that

$$
(ry)z=(ry)(rz)=r(yz)
$$

by left distributivity, and likewise $(ty)z=t(yz)$. Thus right multiplication preserves the generating relation up to equal pairs. Taking equivalence closure gives a congruence contained in the tie relation.

The quotient keeps $e$ a singleton, so a product or iterated product equals $e$ in the quotient exactly when it did before. The three-step comparison and all level actions are preserved. Every square root in the quotient comes from an old square root, and (5) identifies all roots at each level. We can now identify each level with its unique root. For roots $i,j$ the comparison $i\le j$ is exactly $ij=e$, since $L_i=U_i$. Also $xi$ is a root, by $(xi)(xi)=x(ii)=e$.

### 2.2 Put the probability mass on the marks

Set $m=12n$. Start with $F(m+2)$ and take the quotient above, now called $A$, with $p=e$. Keep the last $m$ marks, a set $H$ of ordinary roots. For every $a\lt b\lt c\lt d$ from $H$, the original quadruple witness has $ax=e$ since $a$ cuts at the level of $x$. Its two moves give $xa=b$ and $xb=c$ as actual equalities. The interval condition gives $xc^-\lt d$.

Each $c\in H$ has two earlier original marks. Take a triple witness $v$ ending at $c$. Then $s^2(v)$ has level $c$ and is a root because $s^3(v)=e$. Thus $y_c=vv$ satisfies

$$
y_c y_c=c\ne e.
$$

In particular the $y_c$ are distinct non-roots. This is where the two extra marks and the original last-triple rule are used.

Make $|A|$ additional copies of each $y_c$ and no other elements. Let $B$ be the enlarged set, with $A$ included in it, and let $\pi:B\to A$ forget the copies. Define the product on $B$ by

$$
u\star v=
\begin{cases}
v & u=e,\\
\pi(u)\pi(v)\ \text{as an element of } A & u\ne e .
\end{cases}
$$

The projection preserves products and $e$ has only one representative. For $u=e$ left distributivity is immediate. For $u\ne e$, both $u\star(v\star w)$ and $(u\star v)\star(u\star w)$ lie in $A$, including when $u\star v=e$ because $u\star w\in A$. Their projections agree by left distributivity in $A$, so they agree. The old products are unchanged. Each new element squares to its assigned $c\ne e$. The root chain and all its predecessors stay the same, so all old witnesses to (1) still work.

A uniform draw in $B$ is old with probability $1/(m+1)$. Conditional on all four draws being new, their squares are independent uniform members of $H$. They succeed whenever distinct. The union bound over four draws and six pairs gives

$$
\Pr(\text{failure})\le \frac4{m+1}+\frac6m\lt\frac1n.
$$

This proves the first implication of (2).

## 3. From the probability question to F

### 3.1 Extract simultaneous witnesses

Let $h=\max\{4,k+1\}$ and take a witness to $\mathsf{PS}(\binom{h}{4})$. Draw $h$ independent uniform elements. The probability that **any** four positions fail is at most $\binom{h}{4}$ times the failure probability for a single quadruple, hence strictly less than one.

Fix a successful list. Each position occurs in a quadruple and each pair occurs together in one. Thus the $h$ squares are distinct members of $C$. Denote their set by $H$. Every four of them satisfy (1) in increasing order, with the predecessor taken in $C$. From now on we only preserve these witnesses and the root chain. The sampling distribution has done its job.

### 3.2 Obtain a left identity without changing the roots

Pick any successful quadruple and a witness $x$. Since $ab=p$,

$$
p=ab=a(xa)=(ax)(aa)=pp.
$$

Thus $p\in C$. For every $i\in C$, $ip=i(ii)=(ii)(ii)=pp=p$. Hence $p$ is the greatest root. Every witness $x$ satisfies $xp=x(aa)=(xa)(xa)=bb=p$.

Restrict to $T=\{t:tp=p\}$, which contains all roots and witnesses. It is closed, since for $u,v\in T$ we have $(uv)p=(uv)(up)=u(vp)=p$. Every left translation on $T$ preserves $C$ by squaring and preserves its order by left distributivity.

Put $J=L_p$ on $T$. It fixes $C$ pointwise. Indeed $J(i)=p$ for a root $i$ implies $p\le i$, hence $i=p$. For $i\lt j$ in $C$, the root $ji$ differs from $p$. Therefore $J(j)J(i)=J(ji)\ne p$, so $J(i)\lt J(j)$. A strictly increasing self-map of a finite chain is the identity.

On all of $T$, $J$ commutes with each $L_u$ since $up=p$. Identify elements whose forward $J$-orbits meet, allowing different iteration counts. This is the equivalence relation generated by $u\sim J(u)$. Indeed, two orbits with a common point share a tail, which gives transitivity, and both starting points are equivalent to their common iterate. It is a congruence. For any $u,v\in T$,

$$
vJ(u)=J(vu),\qquad
J((J(u))v)=(J(u))J(v)=J(uv).
$$

The first identity handles multiplication on the left. The second handles multiplication on the right, using commutation with $L_{J(u)}$ and then left distributivity. This argument allows $J$ to have nontrivial cycles outside $C$.

In the quotient $[p]$ acts as a left identity. Distinct roots stay distinct because they are fixed by $J$. If $[u]^2=[p]$, then $J^m(uu)=p$ for some $m$, so $J^m(u)$ is a root in $[u]$. Products of roots are roots since $(ij)(ij)=i(jj)=ip=p$, so $J$ fixes each such product. Consequently $[i][j]=[p]$ for roots $i,j$ exactly when $ij=p$. This preserves the entire ordered root chain, including every predecessor. All the old equations (1) descend. We continue to write $p,C,H$ for their images. We now have $py=y$ and $yp=p$.

### 3.3 Turn the predecessor test into a full interval

For $j\in C$, $L_j^2=L_j$ since $jj=p$. In fact, on roots,

$$
ji=\begin{cases}
i & i\lt j,\\
p & j\le i .
\end{cases}
\tag{6}
$$

For $i\lt j$, write $w=ji\ne p$. Then $jw=w$, so $w\lt j$. We have $iw=(ij)(ii)=p$ and $w(ji)=(wj)(wi)=wi$. Since $w(ji)=ww=p$, this gives $wi=p$ as well. Antisymmetry gives $w=i$.

Each row acts monotonically on $C$ and is strictly increasing until reaching $p$. Indeed for $i\lt j$ we have $(xj)(xi)=x(ji)=xi$ by (6). If $xi\ne p$, this excludes $xj\le xi$. In particular $xc^-\lt d$ says that $xi\lt d$ for **every** root $i\lt c$.

The witness in (1) may still send $c$ to an ordinary root. Put $t=xc$ and $z=tx$. Since $xb=c\ne p$ and $b\lt c$, we have $c\lt t$. For every $i\lt c$ in $C$, $xi\lt d\le p$ and strict increase give $xi\lt xc=t$. Thus (6) and left distributivity give

$$
zi=z(ti)=t(xi)=xi\quad(i\lt c),\qquad
zc=z(tc)=t(xc)=tt=p.
$$

Also $az=(at)(ax)=pp=p$. We have obtained

$$
az=p,\qquad za=b,\qquad zb=c,\qquad zc=p,\qquad
zi\lt d\quad(i\in C,\ i\lt c).
\tag{7}
$$

In particular $U_z(a)=p$. Applying $U_z$ to $az=p$ gives
$p=U_z(a)U_z(z)=pU_z(z)=U_z(z)$.

Restrict to

$$
S=\{y:U_y(y)=p\}=\{y:s^3(y)=p\}.
$$

This set contains all roots and every adjusted witness $z$. It is closed under left translations because $s^3(xy)=x\,s^3(y)$ and $xp=p$. Its roots are exactly $C$.

### 3.4 Recover the original preorder

For $y\in S$, let $r(y)$ be the least root in the subalgebra generated by $y$ under multiplication. It exists since $p=s^3(y)$ belongs to that subalgebra.

**Claim.** $r(y)y=p$. Write $r=r(y)$ and suppose $ry\ne p$. Then $L_r$ fixes $ry$, since $L_r^2=L_r$. Repeatedly square $ry$ until reaching $p$, which happens within three squarings by the definition of $S$. The last value $w$ before $p$ is a root distinct from $p$ in the subalgebra generated by $y$. Since $L_r$ commutes with squaring, $rw=w\ne p$. This implies $w\lt r$, contradicting minimality.

For any root $i$, we now have

$$
iy=p\quad\Longleftrightarrow\quad i\,r(y)=p
\quad\Longleftrightarrow\quad i\le r(y).
\tag{8}
$$

Indeed, if $L_i$ sends $y$ to $p$, it sends every product term in $y$ to $p$. Conversely apply $L_i$ to $r(y)y=p$ and use $py=y$.

For $x,y\in S$ we can now compute the comparison.

$$
U_x(y)=p\quad\Longleftrightarrow\quad r(x)y=p
\quad\Longleftrightarrow\quad r(x)\le r(y).
\tag{9}
$$

For the first implication use $L_{r(x)}U_x=L_{r(x)}$, since $r(x)x=p$. For the converse, $U_x$ sends every term in $x$ to $p$ because $U_x(x)=p$. Apply it to $r(x)y=p$. The last equivalence is (8).

This is a total preorder. For a root $i$, the subalgebra it generates is contained in $\{i,p\}$, so $r(i)=i$. The levels are thus exactly $C$, with $p$ at the top. Since every left translation preserves the comparison (9), $y$ and $r(y)$ have tied images. As $x\,r(y)$ is a root, this gives

$$
r(xy)=x\,r(y).
\tag{10}
$$

### 3.5 Recover both marked rules

For a witness $z$ from (7), $az=p$ gives $a\le r(z)$ by (8). Conversely $U_z(a)=p$ gives $r(z)\le r(a)=a$ by (9). Hence $r(z)=a$. By (10), $r(zz)=b$ and $r(z(zz))=c$. For every **label** $y$ with $r(y)\lt c$, (7) gives $r(zy)=z\,r(y)\lt d$.

Keep the first $k$ roots of $H$. They lie below $p$ since at least one root of $H$ is larger. Every triple among them has a fourth original root above it, so (7) realizes even triples ending at the last retained mark. Every quadruple among them has its own witness to the full interval condition. This proves $F(k)$, including the small cases, and completes (2).

## 4. Finite verification and scope

**Why PA suffices.** Code a table of size $N$ by an array on $\{0,\ldots,N-1\}$. A relation on the carrier can grow by at most $N^2$ pairs during closure. A generated subalgebra can grow by at most $N$ elements. To test whether two forward orbits meet it suffices to compare their first $N$ terms, starting at iterate zero. In (8) and (9), the assertion about all product terms follows by induction on closure stages, since the inverse image of $\{p\}$ under the endomorphism is closed under multiplication.

The forward construction has at most $(12n+1)N$ elements and the reverse construction at most $N$. If $B$ of the $N^4$ ordered samples fail, at most $\binom{h}{4} B N^{h-4}$ of the $N^h$ lists have a failing quadruple. This is strictly less than $N^h$ under the hypothesis in (2), so bounded search finds a successful list. These array operations, counting arguments and finite inductions are uniform in the input parameters and can be carried out in PA.

### Example

In the classical 128-element Laver table with residues $0,\ldots,127$ take $p=0$. For reproducibility set $0j=j$ and fill the nonzero rows in decreasing order, starting each with $i0=0$, $i1=i+1\bmod 128$, and using $i(j+1)=(ij)(i1)$. The roots in their algebraic order are

$$
127\lt126\lt124\lt120\lt112\lt96\lt64\lt0.
$$

The draws $125,10,8,0$ square to $126,124,112,0$. Row $x=2$ works. Indeed $126\cdot2=0$, $2\cdot126=124$, $2\cdot124=112$, and $2\cdot120=64\lt0$ in the root order. The decisive predecessor $120$ is absent from the sample. This example allows $d=p$. Counting all ordered samples with their diagonal multiplicities gives $2{,}923{,}776$ successes out of $128^4$. The [checker](check.mjs) verifies this count and the table law on every triple. This is an example of the event, with no claim of high probability for this particular table.

### What the test preserves

The test at the predecessor keeps the whole interval alive under the same row that moves $a$ to $b$ and $b$ to $c$. In particular if $i\lt b$, strict increase gives $xi\lt c$ and then $x(xi)\lt d$. Dropping the predecessor test loses this argument. The related [triples-only principle][Triples] has an elementary construction. The copies in Section 2 change the sampling frequencies without adding any roots or creating any new action on the root chain.

**Continue** with the [original F program][F] for bounds. The probability question gives another formulation of the same problem. The nearest algebraic background and the priority caveats are in the [project literature review][Prior]. This note makes no priority claim. It adds no new comparison with the Laver period principle. See the [earlier conditional comparison][LT] for the hypotheses behind that benchmark.

[F]: ../full-domain-triples/README.md#the-finite-question
[Lean]: ../../../lean/cardinals/Cardinals/Triples/Basic.lean
[Laws]: ../../../lean/cardinals/Cardinals/Triples/Algebra.lean
[Cut]: ../full-domain-triples/drafts/huge-P-variants.md#4-from-four-point-trajectories-to-three-step-tables
[Triples]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Prior]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[LT]: ../full-domain-triples/reports/F-upper-bound-audit.md#lt-comparison-and-limits
