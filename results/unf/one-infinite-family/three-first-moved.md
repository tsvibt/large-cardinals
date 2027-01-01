# Three first moved numbers cost nothing

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [One infinite family of increasing lists](README.md), called "the source note" below. Not peer reviewed.

Status: checked by a second reader, for the Theorem, the Corollary, and the Observation in section 7. Two readers, both the same model as the writer (Claude, claude-opus-5-6), found that they hold as written. No reader from another vendor has read them. The other remarks in section 7 prove nothing about four first moved numbers.
Report: [review-a.md](../../../reviews/three-first-moved/review-a.md) and [review-b.md](../../../reviews/three-first-moved/review-b.md), with a [summary](../../../reviews/three-first-moved/summary.md). Only wording was changed after the two readings (section 10).

Depends on: [the source note](README.md), namely its definitions in section 1, Lemma 1, and the constructions in the proofs of Theorems 1 and 3. Those are checked by a second reader (the same model as the writer).

**In short.** The source note shows that requests with any two fixed first moved numbers are met by a primitive recursive construction. It left open whether three first moved numbers already have strength. They do not. For any three numbers there is a primitive recursive family that answers all requests with those first moved numbers, and all requests $(b,b)$. RCA₀ proves this. For four first moved numbers the question stays open. Section 7 says where the present proof stops.

## 1. Statement

The words *row*, *table*, *active*, *inactive*, *request*, *answer* and the numbers $c_y$, $d_y$ are those of [section 1 of the source note](README.md#1-statement). In brief: $S_y\subseteq\{0,\ldots,y-1\}$, and row $y$ lists $S_y$ in increasing order, then $y$, then $c_y=\min(\mathbb N\setminus S_y)$ forever. Also $d_y=|S_y|$. The row law is $y(xz)=(yx)(yz)$ for $x,z<d_y$. Row $y$ is inactive if $d_y=y$, and then it is multiplication by minimum. It is active otherwise. An answer to $(a,b)$ is a row $y$ with $d_y=b$ and $S_y\cap[0,b]=[0,a)$.

**Theorem (checked by a second reader).** Let $1\le k<l$. There is a primitive recursive family with the row law that answers all requests $(0,b)$ and $(b,b)$ with $b\ge1$, all $(k,b)$ with $b\ge k$, and all $(l,b)$ with $b\ge l$. RCA₀ proves this, as one sentence about all $k$ and $l$.

**Corollary (checked by a second reader).** Let $m_1<m_2<m_3$. There is a primitive recursive family with the row law that answers all requests $(a,b)$ with $a\in\{m_1,m_2,m_3\}$ and all those with $a=b$. RCA₀ proves this.

*Proof of the Corollary.* Take the family $(S_y)$ of the Theorem for $k=m_2-m_1$ and $l=m_3-m_1$, and put $m_1$ inactive rows before it: $S^*_y=[0,y)$ for $y<m_1$ and $S^*_{m_1+y}=[0,m_1)\cup(m_1+S_y)$. This is the step used for both corollaries in the source note. $\square$

**Idea.** The numbers below $k$ form one block, and the numbers from $k$ to $l-1$ form a second block. Each row that moves a whole block moves it rigidly. To answer $(l,b)$ we need a row that fixes both blocks and sends $l$ beyond the old table. So the old numbers $l,\ldots,N$ must be inserted after every image $f$ of the second block. Let $e$ be the image of the first block that belongs to $f$. An inserted row that moves $e$ must also act on the numbers between the two images. The source note saw this gap and did not know whether filling it ever stops. It stops at once, for this reason: every row between $e$ and $f$ has its first moved number at $e$ or later (condition M3 below). Hence it suffices to add one rigid copy of the gap at each place where $e$ can land.

## 2. Marked tables

Fix $1\le k<l$ and put $L=l-k$. A **marked table** is a table through some $N\ge l$ with two sets $E_0,E_1$ of numbers, called **places**, and a map $\pi:E_1\to E_0$. The **block** of $e\in E_0$ is $[e,e+k)$. The block of $f\in E_1$ is $[f,f+L)$. The conditions are:

- **M1.** $0\in E_0$, $k\in E_1$, $\pi(k)=0$, and $\pi(f)<f$ for $f\in E_1$. All blocks lie in $[0,N]$, and blocks of different places are disjoint, for both kinds together. Every row in a block is inactive.
- **M2.** Let $z$ be active. If $e\in E_0$ and $e+k\le d_z$, then $ze\in E_0$ and $z(e+i)=ze+i$ for $i<k$. If $f\in E_1$ and $f+L\le d_z$, then $zf\in E_1$, $z(f+i)=zf+i$ for $i<L$, and $\pi(zf)=z(\pi f)$.
- **M3.** If $f\in E_1$ and $\pi f\le t<f$, then $c_t\ge\pi f$.
- **M4.** If $f,g\in E_1$ and $\pi f<g<f$, then $\pi g\ge\pi f$.

M1 gives $\pi f+k\le f$. Disjointness is used all the time in this form: a place that is not a given place lies outside its block.

**Start.** Take $S_y=[0,y)$ for $y\le l$, $E_0=\{0\}$, $E_1=\{k\}$, $\pi(k)=0$. This is a marked table through $l$.

Then treat $b=1,2,3,\ldots$ in turn. For each $b$ make the requests $(b,b)$, $(0,b)$, then $(k,b)$ if $b>k$, then $(l,b)$ if $b>l$. Each step adds rows after the old table, and its last new row answers the request. Always $b\le N$, because $N\ge l\ge2$ at the start and every step makes the table longer.

Throughout, the old table goes through $N$, and $M=N+1$.

**Two facts about active rows $u$ of a marked table.**

- (F1) If $d_u\ge k$, then $c_u=0$ or $c_u\ge k$. For by M2 the block of 0 moves rigidly, so if 0 is fixed then all numbers below $k$ are fixed.
- (F2) If $c_u=0$ and $d_u\ge k$, then $u0\in E_0$ and $u0\ge l$. For $u0\ne0$ is a place, and it lies outside the blocks $[0,k)$ and $[k,l)$.

## 3. The three steps that are already known

**Request $(b,b)$.** Add the row $S_M=[0,b)$. Keep the places. M2 holds because the new row fixes $[0,b)$. The new row is above all places, so the other conditions do not change.

**Request $(0,b)$.** Add the rows of Theorem 1: $S_{M+x}=[0,M)\cup(M+S_x)$ for $x<b$, and then a last row with the members $M+x$, $x<b$. The new places are the old ones, all $M+e$ with $e\in E_0$, $e+k\le b$, and all $M+f$ with $f\in E_1$, $f+L\le b$. Put $\pi(M+f)=M+\pi f$.

The law is shown in the source note. M1 is clear. For M2: an old active row $z$ has $d_z<M$, so it concerns old places only. An active row $M+x$ fixes the old numbers. If $f+L\le d_x$, it sends $M+f+i$ to $M+xf+i$, and $xf+L-1=x(f+L-1)<x<b$, so $M+xf$ is a place. The value of $\pi$ is right by M2 for $x$. Places $M+e$ are treated in the same way. The last row sends each place $q$ with its block below $b$ to $M+q$. M3 holds because $c_{M+t}=M+c_t$. M4 is clear.

**Request $(k,b)$ with $b>k$.** Add the rows from the proof of Theorem 3 in the source note, with $E=E_0$. Its conditions 1 and 2 for $E$ are parts of M1 and M2. So the law holds and the last row answers $(k,b)$. Recall the points. Let $Z=\{e\in E_0:e+k\le b\}$. There are points $\bar x$ for $x<b$, and points $(e,u)$ for $e\in Z$, $k\le u\le N$. The latter come directly after $\overline{e+k-1}$. One writes $(e,i)=\overline{e+i}$ for $i<k$. The new set $E_0'$ consists of all $(e,e')$ with $e\in Z$, $e'\in E_0$, and it satisfies its part of M1 and M2. Now let $E_1'$ consist of

- $\bar f$ for $f\in E_1$, $f+L\le b$, with $\pi'(\bar f)=\overline{\pi f}$;
- $(e,g)$ for $e\in Z$, $g\in E_1$, with $\pi'(e,g)=(e,\pi g)$.

*M1.* New points are inserted only after the last point of a block of some $e\in Z$. So the block of $\bar f$ consists of consecutive points. The rest is clear. In particular $(0,k)$ is the number $k$.

*M2 for $E_1'$.* An active row $\bar x$ sends $\bar v$ to $\overline{xv}$ and $(e,v)$ to $(xe,v)$, for $e+k\le d_x$. So it sends $\bar f$ to $\overline{xf}$ and $(e,g)$ to $(xe,g)$, with the right $\pi'$. An active row $(e,u)$ with $u\ge k$ fixes everything below $\bar e$ and sends $(e,g)$ to $(e,ug)$ if $g+L\le d_u$. If a block is fixed, then so is the smaller place that $\pi'$ gives. The last row has domain size $b\le N$. It sends $q<b$ to $\bar q$, so it is right as well.

*M3.* Let $f'=\bar f$ and $\overline{\pi f}\le t<\bar f$. If $t=\bar x$ then $c_t=\overline{c_x}$, and M3 for $f$ applies. If $t=(e,u)$ with $u\ge k$, then $\pi f\le e<f$, and $c_t=(e,c_u)\ge\bar e$. Let $f'=(e,g)$. Then $t=(e,u)$ with $\pi g\le u<g$, and $c_t=(e,c_u)\ge(e,\pi g)$.

*M4.* Let $f'=\bar f$, and let $g'\in E_1'$ lie between $\overline{\pi f}$ and $\bar f$. For $g'=\bar g$ use M4 for $f$ and $g$. For $g'=(e,g)$ we have $e\ge\pi f$ and $\pi'(g')\ge\bar e$. For $f'=(e,g)$ all points in question have the form $(e,u)$, and M4 for the old table applies.

## 4. The new step: request $(l,b)$ with $b>l$

**The points.** Put $F=\{f\in E_1:f+L\le b\}$. Then $k\in F$. We list points from left to right. There is a point $p(x)$ for each $x<b$, and $p(0)<p(1)<\cdots<p(b-1)$. If $f\in F$, then a **segment** is inserted directly after $p(f+L-1)$ and before $p(f+L)$. To describe it, put $e=\pi f$ and let
$$G_f=\{\text{all points strictly between }p(e+k-1)\text{ and }p(f)\}.$$
These points are already listed. The segment of $f$ consists of

- the points $(f,v)$ for $l\le v\le N$, in the order of $v$;
- for each $v\in E_0$ with $v\ge l$, a copy of $G_f$: the points $(f,v,t)$ for $t\in G_f$, in the order of $t$, placed directly after $(f,v+k-1)$.

Nothing else is inserted. Number the points in this order, and identify a point with its number. So the points $p(x)$, $x<b$, are numbers.

Since $G_k=\varnothing$, the segment of $k$ is $(k,l),\ldots,(k,N)$. All other $f\in F$ are at least $l$. So $p(i)=i$ for $i<l$, $(k,v)=v$ for $l\le v\le N$, and $p(l)=M$.

**Notation.** For $f\in F$ with $e=\pi f$ define a strictly increasing map $i_f$ on $[0,N]$:
$$i_f(j)=p(e+j)\ (j<k),\qquad i_f(k+j)=p(f+j)\ (j<L),\qquad i_f(v)=(f,v)\ (v\ge l).$$
For $v\in E_0$, $v\ge l$, define a strictly increasing map $\sigma_{f,v}$ on the interval $[p(e),p(f))$:
$$\sigma_{f,v}(p(e+j))=(f,v+j)\ (j<k),\qquad \sigma_{f,v}(t)=(f,v,t)\ (t\in G_f).$$
Since blocks are disjoint, nothing is inserted inside a block. So $p(e+j)=p(e)+j$ and $[p(e),p(f))=[p(e),p(e+k))\cup G_f$. The image of $\sigma_{f,v}$ is an interval that begins at $(f,v)$.

**The rows.** An inactive row is $[0,y)$. For an active row we give its domain end $D$, which is the number of its proper entries, and a strictly increasing map on $[0,D)$.

- **R1**, row $p(x)$. It is inactive if $x$ is. If $x$ is active, then $D=p(d_x)$ and the map $P_x$ is
 $p(j)\mapsto p(xj)$ for $j<d_x$; $\ (f,v)\mapsto(xf,v)$ and $(f,v,t)\mapsto(xf,v,P_x(t))$ for $f\in F$, $f+L\le d_x$.
- **R2**, row $(f,u)$ with $u\ge l$. It is inactive if $u$ is. If $u$ is active, then $D=i_f(d_u)$. All points below $p(\pi f)$ are fixed, and $i_f(v)\mapsto i_f(uv)$ for $v<d_u$. If $d_u\ge k$, the points $t\in G_f$ also lie below $D$. They are fixed if $c_u\ge k$, and $t\mapsto(f,u0,t)$ if $c_u=0$. Finally $(f,v,t)\mapsto(f,uv,t)$ for $v\in E_0$, $v\ge l$, $v+k\le d_u$.
- **R3**, row $(f,v,t)$. It is inactive if row $t$ is. If row $t$ is active, let $D_t$ be its domain end. Then $D=\sigma_{f,v}(D_t)$. All points below $(f,v)$ are fixed, and $\sigma_{f,v}(r)\mapsto\sigma_{f,v}(tr)$ for $p(\pi f)\le r<D_t$.
- **The last row** comes after all points. Its members are $p(0),\ldots,p(b-1)$.

**These are well defined.** The definition goes by recursion on the point.

*R1.* Let $f\in F$ and $f+L\le d_x$. By M2, $xf\in E_1$, and $xf+L-1=x(f+L-1)<x<b$. So $xf\in F$. Let $e=\pi f$. Then $\pi(xf)=xe$ and $x(e+j)=xe+j$ for $j<k$. By induction on $t$ the map $P_x$ sends $G_f$ into $G_{xf}$. So the values exist, and $P_x$ is strictly increasing. If $f+L>d_x$, then the segment of $f$ lies above $p(d_x)$. So $P_x$ is defined on exactly $[0,p(d_x))$. Note the formulas, valid for $f+L\le d_x$:
$$P_x\circ i_f=i_{xf},\qquad P_x\circ\sigma_{f,v}=\sigma_{xf,v}\circ P_x.\tag{1}$$
The first point that $P_x$ does not fix is $p(c_x)$ (or $D$, if $c_x=d_x$). For if a point $(f,v)$ or $(f,v,t)$ lies below $p(c_x)$, then $f+L\le c_x$ and $xf=f$.

*R2.* By (F1), $d_u\ge k$ gives $c_u=0$ or $c_u\ge k$. If $c_u=0$, then $u0\in E_0$ and $u0\ge l$ by (F2), so $(f,u0,t)$ exists. If $v+k\le d_u$, then $uv\in E_0$ and $uv\ge v\ge l$, and $u(v+k-1)=uv+k-1$. So the map is strictly increasing: the copy of $G_f$ after the block of $v$ goes to the copy after the block of $uv$, and if $c_u=0$, $G_f$ goes to the copy after the block of $u0$. The point $(f,v,t)$ lies below $i_f(d_u)$ exactly when $v+k\le d_u$. So the map is defined on exactly $[0,D)$. The first point that is not fixed is $i_f(c_u)$. For $f=k$ we get back the old rows, since $i_k$ is the identity and $G_k=\varnothing$. So the old table is an initial part of the new one.

*R3.* Here $D_t\ge p(\pi f)$ is needed. It follows from

> **Claim A.** If $f\in F$ and $p(\pi f)\le t<p(f)$, then the first moved point $c_t$ of row $t$ is at least $p(\pi f)$.

*Proof,* by induction on $f$. (Rows $(f',v,t')$ below $p(f)$ have $f'<f$, so they are defined by the Claim for $f'$.) If $t=p(x)$, then $\pi f\le x<f$ and $c_t=p(c_x)\ge p(\pi f)$ by M3. Otherwise $t=(g,v)$ or $t=(g,v,t')$ with $g\in F$. Since blocks are disjoint and $t$ comes after the block of $p(g)$, we have $\pi f<g<f$. By M4, $\pi g\ge\pi f$. So $c_{(g,v)}=i_g(c_v)\ge p(\pi g)\ge p(\pi f)$. Row $(g,v,t')$ fixes all points below $(g,v)$, so its first moved point is at least $(g,v)$. $\square$

With Claim A the map in R3 is strictly increasing. Also $tr\ge r\ge p(\pi f)$ and $tr<t<p(f)$, so $\sigma_{f,v}(tr)$ is defined. The first moved point is $\sigma_{f,v}(c_t)$.

In all three cases every value lies below the row itself, and values of inactive rows need no check.

**The new places.** Define $E_0'$ and $E_1'$ by recursion on the point:
$$E_0'=\{p(e):e\in E_0,\,e+k\le b\}\cup\{(f,v):v\in E_0,\,v\ge l\}\cup\{(f,v,t):t\in E_0'\cap G_f\},$$
$$E_1'=\{p(f):f\in F\}\cup\{(f,v):v\in E_1,\,v\ge l\}\cup\{(f,v,t):t\in E_1'\cap G_f\}.$$
Here $f$ ranges over $F$, and in the third sets $v$ ranges over the members of $E_0$ with $v\ge l$. Put
$$\pi'(p(f))=p(\pi f),\qquad \pi'((f,v))=i_f(\pi v),\qquad \pi'((f,v,t))=\sigma_{f,v}(\pi't).$$
The last formula needs

> **Claim B.** If $f\in F$ and $t\in E_1'\cap G_f$, then $\pi't\ge p(\pi f)$.

*Proof,* by induction on $f$, as for Claim A. If $t=p(g)$, this is M4. If $t=(g,v)$, then $\pi f<g<f$ as above, and $\pi't=i_g(\pi v)\ge p(\pi g)\ge p(\pi f)$ by M4. If $t=(g,v,t')$, then $g<f$, and the Claim for $g$ and $t'$ shows that $\pi't=\sigma_{g,v}(\pi't')$ is defined. So $\pi't\ge(g,v)>p(\pi f)$. $\square$

The values of $\pi'$ lie in $E_0'$. For $(f,v)$: $\pi v$ is 0 or at least $l$, since it is a place outside the blocks of 0 and $k$. So $i_f(\pi v)$ is $p(\pi f)$ or $(f,\pi v)$. For $(f,v,t)$: $\pi't$ is $p(\pi f)$ or a place in $G_f$.

## 5. The row law for the new table

**A criterion.** Let $g$ be an active row with map $G$ on $[0,D_g)$, and let $q<D_g$. So $gq=G(q)$. Say that **$g$ respects $q$** if one of the following holds.

1. Rows $q$ and $gq$ are inactive.
2. Rows $q$ and $gq$ are active, $G$ sends the domain end and the first moved point of row $q$ to those of row $gq$, and $G(qr)=(gq)(G(r))$ for all $r$ below the domain end $D_q$.

If $g$ respects $q$, then $g(qr)=(gq)(gr)$ for all $r<D_g$. In case 1 both sides are minima and $G$ is increasing. In case 2 this is assumed for $r<D_q$. For $r=D_q$ both sides are $gq$. For $r>D_q$ we have $G(r)>D_{gq}$, and both sides are the first moved point of $gq$.

If $G$ is the identity on $[0,q]$, then $g$ respects $q$, because every number that occurs in case 2 is at most $q$.

If $g$ is inactive, the law for $g$ is trivial. So we show that every active row respects every $q$ below its domain end. We use induction on $g$, and for fixed $g$ induction on $q$. Write $e=\pi f$.

**$g=p(x)$.** Then $G=P_x$. For $f+L\le d_x$ put $f^*=xf$.

- $q=p(u)$, $u<d_x$. Then $gq=p(h)$ with $h=xu$. By Lemma 1 of the source note, $h$ is active exactly when $u$ is, and $d_h=x(d_u)$, $c_h=x(c_u)$. So domain ends and first moved points match. Let $u$ be active and $r<p(d_u)$. We need $P_xP_u(r)=P_hP_x(r)$. For $r=p(j)$ this is the law of row $x$. For $r=(f,v)$ the sides are $(x(uf),v)$ and $(h(xf),v)$, which are equal for the same reason. For $r=(f,v,t)$ the first two entries agree in the same way, and the last entries are $P_xP_u(t)$ and $P_hP_x(t)$, equal by induction on $r$. (If $f+L\le d_u$, then $xf+L-1=x(f+L-1)<x(d_u)=d_h$. So all values are defined.)
- $q=(f,u)$. Then $gq=(f^*,u)$ and $\pi f^*=xe$. Both rows are active or both are inactive. By (1), $P_x\circ i_f=i_{f^*}$, so domain ends and first moved points match. Let $r$ be below the domain end. If $r<p(e)$, then $q$ fixes $r$, and $(f^*,u)$ fixes $P_x(r)<p(xe)$. If $r=i_f(v)$, both sides are $i_{f^*}(uv)$. If $r=t\in G_f$, then $P_x(t)\in G_{f^*}$. Both sides are $P_x(t)$ if $c_u\ge k$, and $(f^*,u0,P_x(t))$ if $c_u=0$. If $r=(f,v,t)$, both sides are $(f^*,uv,P_x(t))$.
- $q=(f,v,t)$. Then $gq=(f^*,v,P_x(t))$. We have $t<q$, so $g$ respects $t$. Write $\sigma=\sigma_{f,v}$ and $\sigma^*=\sigma_{f^*,v}$. Rows $t$ and $gt$ are both active or both inactive, so the same holds for $q$ and $gq$. In the active case domain ends and first moved points match by $P_x\sigma=\sigma^*P_x$. A point $r<(f,v)$ is fixed by $q$, and $P_x(r)<(f^*,v)$ is fixed by $gq$. For $r=\sigma(r')$ with $r'<D_t$ we get $P_x(qr)=P_x\sigma(tr')=\sigma^*(g(tr'))=\sigma^*((gt)(gr'))=(gq)(\sigma^*(gr'))=(gq)(P_x(r))$.

**$g=(f,u)$ with $u\ge l$ active.** So $G$ is the map in R2.

- $q<p(e)$: $G$ is the identity on $[0,q]$.
- $q=i_f(v)$, $v<d_u$. Then $gq=i_f(uv)$. If $v$ is inactive, so is $uv$, and both rows $i_f(v)$ and $i_f(uv)$ are inactive. (For arguments below $l$ this holds because $i_f$ sends them into blocks.) Let $v$ be active. Rows below $l$ are inactive, so $v\ge l$, and $uv\ge v\ge l$ is active. By Lemma 1, $d_{uv}=u(d_v)$ and $c_{uv}=u(c_v)$, so domain ends and first moved points match. Let $r<i_f(d_v)$.
  - $r<p(e)$: all rows in question fix $r$.
  - $r=i_f(w)$: this is the law of row $u$.
  - $r=t\in G_f$. Then $d_v\ge k$, so also $d_{uv}\ge k$ and $d_u\ge k$. There are four cases.
    - $c_v\ge k$ and $c_u\ge k$. Then $c_{uv}\ge k$, and everything fixes $t$.
    - $c_v\ge k$ and $c_u=0$. The left side is $G(t)=(f,u0,t)$. The right side is $(f,uv)(f,u0,t)=(f,(uv)(u0),t)$, and $(uv)(u0)=u(v0)=u0$. Here $u0+k\le d_{uv}$, because $u0+k-1=u(k-1)<u(d_v)$.
    - $c_v=0$ and $c_u\ge k$. Then $c_{uv}=u0=0$. Here $(f,v0,t)$ lies below $D_g$, since $v0+k-1=v(k-1)<v<d_u$. The left side is $G(f,v0,t)=(f,u(v0),t)$. The right side is $(f,uv)t=(f,(uv)0,t)$, and $(uv)0=(uv)(u0)=u(v0)$.
    - $c_v=0$ and $c_u=0$. Then $c_{uv}=u0\ge l$. The left side is $(f,u(v0),t)$. The right side is $(f,uv)(f,u0,t)=(f,(uv)(u0),t)$. These are equal.
  - $r=(f,w,t)$ with $w\in E_0$, $w\ge l$, $w+k\le d_v$: the sides are $(f,u(vw),t)$ and $(f,(uv)(uw),t)$. They are defined, since $vw+k-1=v(w+k-1)<v<d_u$ and $uw+k-1=u(w+k-1)<u(d_v)=d_{uv}$.
- $q=t\in G_f$. Then $d_u\ge k$. If $c_u\ge k$, then $G$ is the identity on $[0,q]$. If $c_u=0$, put $\sigma=\sigma_{f,u0}$. Then $G=\sigma$ on $[p(e),p(f))$, and row $gq=\sigma(t)$ is defined by R3. Rows $t$ and $\sigma(t)$ are both active or both inactive, with matching domain ends and first moved points. If $r<p(e)$, then $tr=r$ by Claim A, and $\sigma(t)$ fixes $r=G(r)$. If $p(e)\le r<D_t$, then $\sigma(tr)=\sigma(t)\sigma(r)$ by R3.
- $q=(f,v,t)$ with $v+k\le d_u$. Then $gq=(f,uv,t)$, and $G\circ\sigma_{f,v}=\sigma_{f,uv}$. So again the two rows match. If $r<(f,v)$, then $q$ fixes $r$, and $gq$ fixes $G(r)<(f,uv)$. If $r=\sigma_{f,v}(r')$ with $r'<D_t$, both sides are $\sigma_{f,uv}(tr')$.

**$g=(f,v,s)$ with $s$ active.** Write $\sigma=\sigma_{f,v}$. So $g=\sigma(s)$, $G$ is the identity below $(f,v)$, and $G(\sigma(r))=\sigma(sr)$.

- $q<(f,v)$: $G$ is the identity on $[0,q]$.
- $q=\sigma(q')$ with $p(e)\le q'<D_s$. Then $gq=\sigma(sq')$. By induction $s$ respects $q'$, since $s<g$. For every $q''\in[p(e),p(f))$, row $\sigma(q'')$ is inactive exactly when $q''$ is. In the active case it fixes all points below $(f,v)$ and acts on the image of $\sigma$ as $q''$ acts on $[p(e),p(f))$. This is R3 for $q''\in G_f$. For $q''$ in the block of $p(e)$ both rows are inactive. Use this for $q'$ and $sq'$. Points $r<(f,v)$ are fixed by everything. For $r=\sigma(r')$, $r'<D_{q'}$, both sides are $\sigma(s(q'r'))=\sigma((sq')(sr'))$.

**The last row.** By R1, $p(x)p(z)=p(xz)$ for all $x,z<b$. For $z<d_x$ this is the definition of $P_x$. For $z=d_x$ and $z>d_x$ both sides are $p(x)$ and $p(c_x)$. For inactive $x$ it is clear. So the last row satisfies the law. It fixes $0,\ldots,l-1$ and sends $l$ to $M>b$. Hence it answers $(l,b)$.

## 6. The new table is marked, and the end of the proof

**M1.** Insertions are made only after the last point of a block. So every block of $p(e)$, $p(f)$ or $(f,v)$ consists of consecutive points. Since $p(\pi f+k-1)$ and $p(f)$ bound $G_f$ and lie in other blocks, every block that meets $G_f$ lies in $G_f$, and the copies of $G_f$ are consecutive. So $(f,v,t)$ has a good block too. Different blocks are disjoint. This is clear for points $p(x)$ and for points $(f,v)$, and follows by induction for copies. Rows in blocks are inactive by R1, R2, R3. Finally $(k,v)=v$ and $p(i)=i$ for $i<l$. So the places up to $N$ are exactly the old ones, with the old $\pi$. In particular $0\in E_0'$, $k\in E_1'$, and $\pi'(k)=0$. Clearly $\pi'(q)<q$.

**M2.** Let a row be active, and let $q$ be a place whose block lies below its domain end.

- *Row $p(x)$.* It sends $p(j)$ to $p(xj)$, $(f,v)$ to $(xf,v)$ and $(f,v,t)$ to $(xf,v,P_x(t))$. M2 for $x$ treats the first kind. Here the block of $xj$ lies below $x$, hence below $b$. The second is clear, the third holds by induction. The values of $\pi'$ are right by M2 for $x$ and by (1).
- *Row $(f,u)$.* Places below $p(e)$ are fixed, and so are the smaller places that $\pi'$ gives. If $q=p(e)$, then $k\le d_u$. So $q$ is fixed or goes to $(f,u0)$, and $u0\in E_0$ by (F2). Places in $G_f$ are fixed, or they are sent by $\sigma_{f,u0}$ to their copies. In the second case $\pi'$ is right by Claim B, because $G=\sigma_{f,u0}$ on $[p(e),p(f))$. If $q=p(f)=i_f(k)$, then $l\le d_u$. By M2 for $u$, $uk\in E_1$ and $\pi(uk)=u0$. So $q$ goes to the place $i_f(uk)$, and $\pi'(i_f(uk))=i_f(u0)=G(p(e))$. A place $(f,v)$ goes to $(f,uv)$. For $v\in E_1$ we have $\pi'(f,uv)=i_f(u(\pi v))=G(i_f(\pi v))$. A place $(f,v,t)$ goes to $(f,uv,t)$, and $G\circ\sigma_{f,v}=\sigma_{f,uv}$ gives the rest.
- *Row $(f,v,s)$.* Places below $(f,v)$ are fixed, and so are their values under $\pi'$. Every other place in question is $\sigma(q')$ with $\sigma=\sigma_{f,v}$, where $q'=p(e)$ or $q'\in G_f$ is a place. It goes to $\sigma(sq')$. By induction M2 holds for row $s$, so $sq'$ is a place in $[p(e),p(f))$, and $\sigma(sq')$ is a place. The values of $\pi'$ are right by Claim B.
- *The last row.* Its domain is $[0,b)$ with $b\le N$. The places with block below $b$ are old places $q$, and $q$ goes to $p(q)$.

In each case the block moves rigidly, because the formulas for $q$ hold for the points of its block as well.

**M3 and M4.** Let $f'\in E_1'$. We look at points $t$ with $\pi'f'\le t<f'$. We show $c_t\ge\pi'f'$, and $\pi't\ge\pi'f'$ if $t\in E_1'$.

- $f'=p(f)$: these are Claims A and B. (Points of $E_1'$ in question lie in $G_f$, as the block of $p(\pi f)$ holds no place of the second kind.)
- $f'=(f,w)$ with $w\in E_1$, $w\ge l$, $\pi w=0$. Then $\pi'f'=p(e)$. For $t<p(f)$ use the case before. The points of the block of $p(f)$ are inactive, and $\pi'(p(f))=p(e)$. For $t=(f,v)$, $c_t=i_f(c_v)\ge p(e)$, and $\pi't=i_f(\pi v)\ge p(e)$ if $v\in E_1$. For $t=(f,v,t')$ both $c_t$ and $\pi't$ are at least $(f,v)$.
- $f'=(f,w)$ with $\pi w\ge l$. Then $t=(f,v)$ with $\pi w\le v<w$, or $t=(f,v,t')$ with $v\ge\pi w$. In the first case use M3 and M4 of the old table for $w$. In the second case both numbers are at least $(f,v)$.
- $f'=(f,v,t')$. By Claim B, $\pi'f'=\sigma(\pi't')$ with $\sigma=\sigma_{f,v}$. So $t=\sigma(t'')$ with $\pi't'\le t''<t'$. The claims hold for $t'$ by induction, and $\sigma$ carries them over.

So the new table is marked.

**Size.** For $x<b$ let $s_x$ be the number of points below $p(x)$, and let $s_b$ be the number of all points. At most one segment lies between $p(x)$ and $p(x+1)$, or after $p(x)$ if $x=b-1$. It has at most $M(1+s_x)$ points. So $s_{x+1}+1\le(M+2)(s_x+1)$. Hence the last new row has number $s_b<(M+2)^b$.

**Base theory.** Each step is an explicit computation with an elementary bound. So the sequence of marked tables is primitive recursive in $k$ and $l$, and RCA₀ proves that it exists. All inductions in sections 3 to 6 are about one finite table. That every stage is a marked table that extends the one before and answers its requests is a statement about all stages with a decidable matrix. So $\Sigma^0_1$ induction suffices. The union of the tables is the family. $\square$

## 7. Why the argument stops at three

Consider 0, 1, 2, 3 as first moved numbers. A map $p$ that fixes 0, 1, 2 and sends 3 far away needs segments after each image $f$ of 2. Now $f$ comes with an image of 1 before it, and with an image of 0 before that. The gap between the images of 1 and 2 contains rows that move the image of 0. So the analogue of M3 is false there, and the proof above, which uses rigid copies of the gap, does not carry over. The Observation shows one thing that a construction for four numbers must do. It does not show that no such construction exists.

**Observation (checked by a second reader).**

1. Let $u,t$ be active rows of a table with $c_u=1$, $c_t=0$, $d_t\ge2$, $t<d_u$. Then $u(t1)-u(t0)\ge u1$.
2. Let $p:[0,b)\to[0,N']$ be a strictly increasing map that respects products in a table through $N'$, with $p(i)=i$ for $i<3$. Let $v,u,t<b$ be active, with $c_v=2$, $d_v\ge3$; $c_u=1$, $d_u\ge3$, $u1>2$; $c_t=0$, $d_t\ge2$. (For an answer $u$ to a request $(1,d)$ with $d\ge2$ always $u1>2$.) Suppose $u<p(3)$ and $t<v2$. Then row $u^*=p(v)u$ has $u^*(t1)-u^*(t0)>p(v2)$, while $t0<t1<p(v2)$.

*Proof.* (1) Put $h=ut$. By Lemma 1, $d_h=u(d_t)>u1$. By the law $h0=h(u0)=u(t0)$ and $h(u1)=u(t1)$. Row $h$ is strictly increasing on $[0,u1]$. This gives the claim. (2) Put $g=p(v)$. Since $p$ respects products, $gg=p(vv)=p(2)=2$, so $g$ is active and $c_g=2$. Also $g\,p(d_v)=p(v\,d_v)=p(v)=g$. An active row takes its own number as a value only at its domain end. So $d_g=p(d_v)\ge p(3)>u$. Moreover $g2=g\,p(2)=p(v2)$. By Lemma 1, $u^*=gu$ is active, $c_{u^*}=g1=1$, and $d_{u^*}=g(d_u)>g2=p(v2)\ge v2>t$. So (1) applies to $u^*$ and $t$. By the law $u^*1=(gu)(g1)=g(u1)>g2=p(v2)$. Finally $t0<t1<t<v2\le p(v2)$. $\square$

Here $[0,p(v2))$ contains $t0$, $t1$ and $t$. So row $u^*$ must send two points of this interval to points that are farther apart than the whole interval is long. In the construction above the gaps were only moved rigidly. For four first moved numbers, it seems that the copies of a gap must be enlarged by material that contains the gap again. I did not find a measure that shows that this process ends, and I did not find a proof that it cannot end. Since the process is nested, its growth may be faster than primitive recursive even if it ends. This last remark is a guess.

**The smallest open sub-question.** Is there, for every $n$, a finite table that answers all requests $(a,b)$ with $a\in\{0,1,2,3\}$, $a\le b$ and $1\le b\le n$? If so, is there a primitive recursive bound on its length? A family that satisfies ID gives such tables, so they exist if there is a Vopěnka cardinal (by the draft upper bound that the source note cites). The question is whether a weak base theory proves that they exist.

## 8. Checks by computer

[check_three_first_moved.py](check_three_first_moved.py) carries out the four steps as they are defined here. It tests the row law in full for every new row, the conditions M1 to M4, and that the last row answers its request. It ran for 83 seconds on 2027-01-01 and printed "all checks passed" for each of the pairs $(k,l)=(1,2),(1,3),(2,3),(2,4),(3,5)$. For each pair it made 300 random sequences of up to 18 steps, in tables through at most 598. Together there were 5,084 steps of the new kind $(l,b)$. Of the rows at places $f\ne k$, 1,290 were active rows $(f,u)$ with $c_u=0$ and $d_u\ge k$, and 3,429 were active rows $(f,v,t)$. In 165 of the latter, $t$ itself was a point of a copy. For $k=1$, $l=2$ the family in the order of section 2 has the last index 3, 5, 6, 9, 11, 12, 16, 19, 21 after the requests $(1,1)$, $(0,1)$, $(2,2)$, $(0,2)$, $(1,2)$, $(3,3)$, $(0,3)$, $(1,3)$, $(2,3)$. These are checks of examples and not a proof.

## 9. What is not shown

- Nothing is shown about four or more first moved numbers, apart from the Observation. In particular it is not shown that some finite set of first moved numbers has strength, and not that none has.
- It is not shown that an unbounded range of first moved numbers is needed for the strength of ID. The Corollary only says that a set of first moved numbers which has strength, together with all requests $(b,b)$, has at least four members.
- The bounds on the size of the tables are not claimed to be good.
- Nothing is said about requests with other first moved numbers in the family of the Theorem. It need not satisfy ID, and no new bound for ID follows.
- The proof uses the constructions of Theorems 1 and 3 of the source note and does not repeat their verification of the row law.

## 10. Changes after review

Written by Claude (claude-opus-5-6) on 2027-01-01, in a separate job that combined the two reports. It wrote neither the first text of this note nor the reports. Both readers found that the note holds as written. They named no false step and no gap, so nothing is withdrawn. Their remarks are answered here. The label in brackets is the report and the number of the finding.

1. **Claim B** (b1). The proof now says that it is an induction on $f$, as for Claim A, and where the induction is used. Report a had already read it in this way. The argument is the same.
2. **Size** (b2). The number $s_b$ was used but not defined, because there is no point $p(b)$. It is the number of all points. The bound is the same.
3. **The text around the Observation** (b3). One sentence could be read as a proof that rigid copies can never work for four first moved numbers. That is not proved. The sentence now says what the Observation shows. This job also added "it seems" to a remark after the Observation that had no proof.
4. **Sets with at least four members** (a1). Section 9 now says that this is about requests together with all requests $(b,b)$.
5. **The source note** (a2, b4). It calls the question for three first moved numbers open. It now has one line at its top that points to this note.
6. **Status.** It rises from draft to "checked by a second reader", since both verdicts are "holds as written" and only wording was changed.

No statement was changed, and no step of a proof was replaced. The script is the one that both readers ran.
