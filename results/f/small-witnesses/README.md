# Small witnesses of F: 28 elements for four marks, at least 66 levels for five

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from the [variants note](../full-domain-triples/drafts/huge-P-variants.md), the [proof length note](../proof-lengths/F-proof-lengths.md) and [Four marks require exactly 28 elements](../../huge/overlapping-triples/2026-12-26-huge-elementary/README.md). Revised the same day after two reports, by another job of the same model. Not peer reviewed.

Status: **checked by a second reader** for Lemmas 1 to 4, Theorems 1 and 2, Proposition 3, the corollary and the computation (two readers, both Claude, claude-opus-5-6, the same model as the writer). The questions in §6 are **open**.
Report: [summary](../../../reviews/f-small-witnesses/summary.md), [report a](../../../reviews/f-small-witnesses/review-a.md), [report b](../../../reviews/f-small-witnesses/review-b.md). The changes made after the reports are listed in §7.

Depends on: nothing beyond the definitions in §1. The bound of 28 elements in Theorem 1 is not new. The bound and its counting proof are in the last note named above (by OpenAI Codex, imported as a draft). The proof is written out again here, with two added reductions. The count of 22 elements with $y*y\ne e$ and the bound $N+23$ for $N$ ordinary levels are added here.

**In short.**

- A table for F with four marks has at least 28 elements, with e counted. This holds for all finite tables, not only for parts of Laver tables. The known table with 28 elements is therefore a smallest one. An exact search through A_3, ..., A_9 agrees: the least size is 28 in A_5 to A_9, and there is no such table in A_3 and A_4.
- A table for F with five marks has **at least 66 ordinary levels**. The best earlier bound we know in this repository is 17. It holds already with rule 1 alone, for P with five marks ([§4 of the original question](../../huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md#4-what-makes-this-difficult), draft). There it is exact ([a table with 17 levels](../../huge/overlapping-triples/2026-12-26-huge-elementary-2/README.md), draft). It follows from the new bound that such a table has at least 89 elements.
- If a five-mark table has fewer than 257 ordinary levels, its rows obey the restriction in Proposition 3. We could not exclude that case.

## 1. Definitions

All statements are about finite objects. The proofs use only induction on numbers and can be carried out in Peano arithmetic.

A **table** is a finite set with an element $e$ and an operation $*$ such that

$$e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z),$$

and such that $x\le y\iff L_x^3(y)=e$ is a total preorder, where $L_x(y)=x*y$. Its classes are the **levels**, $\delta(x)$ is the level of $x$, and $\infty=\delta(e)$ is the largest level. Only $e$ has level $\infty$, since $e\le y$ means $y=e$. The other levels are **ordinary**. An element is called **proper** if it is not $e$. Sizes of tables always count $e$.

By Lemma 1 each $x$ acts on levels by $x(\delta(y))=\delta(x*y)$. Write $x:a\to b\to c$ if $\delta(x)=a$, $x(a)=b$ and $x(b)=c$.

**F(k).** There are a table and $k$ marked ordinary levels with these properties.

1. Every three marks $a<b<c$ have a row $x:a\to b\to c$.
2. For every four marks $a<b<c<d$ some row $x:a\to b\to c$ has $x(i)<d$ for **every** level $i<c$ of the table.

P(k) is the same with rule 1 only. If $x:a\to b\to c$, then $x(c)=x^3(a)=\infty$, because $x\le x$.

**Lemma 1 (basic facts).** Let $x,y$ be elements of a table.

1. The action on levels is well defined and monotone. It is strictly increasing as long as its values are ordinary.
2. $x(i)=i$ if $i<\delta(x)$, and $x(i)>i$ if $i\ge\delta(x)$ is ordinary.
3. (Transport.) $(x*y)(x(i))=x(y(i))$ for every level $i$. In particular $\delta(x*y)=x(\delta(y))$. So if $y:i\to j\to k$ and $x(k)$ is ordinary, then $x*y:x(i)\to x(j)\to x(k)$.

*Proof.* Distributivity says $L_xL_y=L_{x*y}L_x$. Put $U_y=L_y^3$. Then $L_xU_y=U_{x*y}L_x$. By repetition, $TL_y=L_{T(y)}T$ and $TU_y=U_{T(y)}T$ for every composite $T$ of left multiplications. If $U_y(z)=e$, then $U_{x*y}(x*z)=x*e=e$. So $y\le z$ gives $x*y\le x*z$, and the action is well defined and monotone. Transport is the distributive law read on levels.

Since $U_y(y)=e$, we get $U_yL_y=L_{U_y(y)}U_y=U_y$, so $U_yU_y=U_y$. If $p\le q$, then $U_pU_q=U_{U_p(q)}U_p=U_p$.

Let $\delta(p)<\delta(q)$ and $w=U_q(p)$. Then $w\ne e$ and $U_q(w)=w\ne e$, so $w<q$. Hence $U_w=U_wU_q=U_{U_q(p)}U_q=U_qU_p$, which gives $U_w(p)=e$. Also $U_p(w)=U_pU_q(p)=U_p(p)=e$. So $w$ has the level of $p$:

$$\delta(p)<\delta(q)\ \Longrightarrow\ \delta(U_q(p))=\delta(p).\tag{1}$$

Let $\delta(p)<\delta(q)$ and $x*p\ne e$. If $x*q\le x*p$, then $e=U_{x*q}(x*p)=x*U_q(p)$. By (1) this has the level of $x*p$, so $x*p=e$, a contradiction. So the action is strictly increasing until it reaches $\infty$. On a finite chain this gives $x(i)\ge i$.

If $i<\delta(x)$, then $x(x(x(i)))=i$ by (1), and $i\le x(i)\le x(x(x(i)))$, so $x(i)=i$. If $i\ge\delta(x)$, then $x(x(x(i)))=\infty$, so $x(i)\ne i$ for ordinary $i$. ∎

**Clips.** For each ordinary level $v$ choose an element $k_v$ of level $v$ and put $U_v=L_{k_v}^3$. Let $U_\infty$ be the identity map. By Lemma 1, $U_v$ keeps every level below $v$ and sends every level from $v$ on to $\infty$.

**Lemma 2 (clips).** Let $v$ be a level, $y$ an element with $\delta(y)<v$, and $x=U_v(y)$.

1. $\delta(x)=\delta(y)$. For $i<v$ we have $x(i)=y(i)$ if $y(i)<v$, and $x(i)=\infty$ otherwise. If $v$ is the next level after some $j\geq\delta(y)$, then $x(j)=\infty$.
2. If $v$ is ordinary, then $x(v)=\infty$. In all cases $x*c=U_v(y*c)$ for every $c$.

*Proof.* (1) $U_v$ is a composite of left multiplications, so $x(U_v(i))=U_v(y(i))$, and $U_v(i)=i$ for $i<v$. In the last case $y(j)>j$, so $y(j)\ge v$. (2) For $v=\infty$ we have $x=y$ and $U_v$ is the identity, so there is nothing to prove. Let $v$ be ordinary, and let $j$ be the level just below $v$. It exists and $j\ge\delta(y)$, because $\delta(y)<v$. By (1) $x(j)=\infty$, so $x(v)=\infty$ by monotonicity. That is, $x*k_v=e$. So $x*(k_v*z)=(x*k_v)*(x*z)=x*z$ for every $z$, and hence $x*U_v(c)=x*c$. Therefore $U_v(y*c)=U_v(y)*U_v(c)=x*U_v(c)=x*c$. ∎

## 2. Four marks: two rows generate a witness

**Lemma 3.** Let $a<b<c<d$ be ordinary levels of a table, $x:a\to b\to c$ and $y:b\to c\to d$. The subalgebra generated by $e,x,y$ contains a row for each of the four triples of $a,b,c,d$. If $x$ also satisfies rule 2 for $(a,b,c,d)$, then this subalgebra satisfies F(4) on these marks.

*Proof.* Put $z=y*x$. Transport gives $z(a)=z(y(a))=y(x(a))=y(b)=c$ and $z(c)=z(y(b))=y(x(b))=y(c)=d$. So $z:a\to c\to d$. Put $t=z(b)$. By strict increase $c<t<d$.

Put $f=z*x$. Then $\delta(f)=z(a)=c$, $f(c)=f(z(a))=z(x(a))=z(b)=t$ and $f(t)=f(z(b))=z(x(b))=z(c)=d$. So $f:c\to t\to d$.

Put $g=f*f$. Then $\delta(g)=f(c)=t$ and $g(t)=g(f(c))=f(f(c))=d$. Put $h=g*f$. Since $g(c)=c$, we get $\delta(h)=c$ and $h(c)=g(f(c))=g(t)=d$. Finally $h*x$ has level $a$ and sends $a\to h(b)=b\to h(c)=d$.

The rows are $x$, $h*x$, $z$ and $y$. In a subalgebra $L_x^3(y)=e$ means the same as in the table, so the subalgebra is a table, and its levels are some of the old ones. Hence rule 2 for $x$ is inherited. ∎

So every table for F(4) contains one that is generated by $e$ and **two** rows. This makes the search in §4 short.

**Lemma 4 (removing what lies above).** Let $s$ be an ordinary level of a table $A$, $s^+$ the next level, and $A'=U_{s^+}(A)$. Then $A'\subseteq A$ is a table, its ordinary levels are exactly the levels of $A$ up to $s$, and every $x\in A$ with $\delta(x)\le s$ gives $x'=U_{s^+}(x)\in A'$ with the same values as $x$ wherever those are at most $s$, and $\infty$ elsewhere.

*Proof.* $U_{s^+}$ preserves $*$ and $e$, so $A'$ is closed under $*$. The rest is Lemma 2(1). ∎

## 3. Every table for four marks has at least 28 elements

**Theorem 1.** Let a table have ordinary levels $p<q<r<s$ and rows $c:p\to q\to r$ and $b:q\to r\to s$. Then it has at least 28 elements. More exactly, at least 22 of its elements $y$ have $y*y\ne e$. If the table has $N$ ordinary levels, then it has at least $N+23$ elements.

Every table for P(4), and so every table for F(4), has such rows.

*Proof.* We first work in $A'$ of Lemma 4, with $b,c$ replaced by $b',c'$, and keep the names. So $s$ is now the largest ordinary level, $b(s)=\infty$, and every level above $s$ is $\infty$. Define

$$z=b*c,\qquad f=z*c,\qquad g=f*f,\qquad t=z(q).$$

By the proof of Lemma 3, $p<q<r<t<s$ and

$$z:p\to r\to s,\quad z(q)=t;\qquad f:r\to t\to s;\qquad \delta(g)=t,\ g(t)=s.$$

There may be other levels between these five. Nothing is assumed about them. For a level $i$ write $i^+$ for the next level.

*Six elements without a first move.* These are $e$ and, for each $i\in\{p,q,r,t,s\}$, the element $U_{i^+}(k_i)$. It has level $i$ and sends $i$ to $\infty$.

*Ten first moves.* For every two named levels $i<j$ there is an element of level $i$ that sends $i$ to $j$:

| | $q$ | $r$ | $t$ | $s$ |
|---|---|---|---|---|
| from $p$ | $c$ | $z$ | $f*z$ | $g*(f*z)$ |
| from $q$ | | $b$ | $f*b$ | $g*(f*b)$ |
| from $r$ | | | $f$ | $g*f$ |
| from $t$ | | | | $g$ |

Clip each of them at $j^+$. The first move stays, and every level above $i$ now goes to $\infty$. This gives ten elements. We drop the two for $q\to r$ and $q\to t$ and keep **eight**.

*Nine elements with a second visible value.* They differ from each other and from the clipped elements by the data in this table.

| elements | first move | further values |
|---|---|---|
| $c,\ f*c,\ g*(f*c)$ | $p\to q$ | $q\mapsto r,\ t,\ s$ in this order |
| $z,\ U_s(z),\ g*U_s(z)$ | $p\to r$ | $(q,r)\mapsto(t,s),\ (t,\infty),\ (s,\infty)$ in this order |
| $f*z$ | $p\to t$ | $q\mapsto s$ |
| $b$ | $q\to r$ | $r\mapsto s$ |
| $f$ | $r\to t$ | $t\mapsto s$ |

All values come from transport. For instance $f$ fixes $q$, so $(f*c)(q)=f(c(q))=f(r)=t$. Also $(f*z)(q)=f(z(q))=f(t)=s$.

*Three elements with first move $q\to r$ that send $r$ to $\infty$.* They are $b_1=U_t(b)$, $b_2=U_s(b)$ and $b_3=g*U_s(b)$. All differ from $b$, since $b(r)=s$. Their products with the same element $c$ tell them apart.

- $b_1(t)=\infty$, so $b_1*c=U_t(b*c)=U_t(z)$ by Lemma 2(2). It sends $q$ to $\infty$, since $z(q)=t$.
- $b_2(s)=\infty$, so $b_2*c=U_s(z)$. It sends $q$ to $t$.
- $b_3(t)=\infty$ and $\delta(g)=t$, so $b_3*g=e$ and $b_3*(g*c)=(b_3*g)*(b_3*c)=b_3*c$. On the other hand $b_3*(g*c)=g*(b_2*c)=g*U_s(z)$. So $b_3*c$ sends $q$ to $g(t)=s$.

*Two elements with first move $q\to t$.* They are $y=f*b$ and $U_s(y)$. We have $y*(f*c)=f*(b*c)=f*z$, which sends $q$ to $s$. Since $(U_s(y))(s)=\infty$, Lemma 2(2) gives $U_s(y)*(f*c)=U_s(f*z)$, which sends $q$ to $\infty$. So the two are different.

The elements in different groups have different first moves or different further values. The total is $6+8+9+3+2=28$, and 22 of them have a first move, which means $y*y\ne e$. Since $A'\subseteq A$, these 22 lie in the original table $A$. There each of the $N$ ordinary levels $v$ also has an element $U_{v^+}(k_v)$ with square $e$. With $e$ this gives $22+N+1$ elements. Finally $N\ge5$. ∎

**Consequence.** The least number of elements of a table for F(4) is **exactly 28**, and the same holds for P(4). The value is attained by the part of the Laver table $A_5$ generated by 25, 2 and 0, as the [variants note](../full-domain-triples/drafts/huge-P-variants.md) says. Our script checks that table from scratch. No homomorphic image that satisfies F(4) can be smaller, whatever table one starts from.

The source also claims that the 28-element table is unique up to isomorphism ([rigidity theorem](../../huge/overlapping-triples/2026-12-26-huge-elementary-4/README.md), draft). We did not check that proof.

## 4. The computation

$A_n$ is the Laver table on the residues modulo $2^n$, with $0$ as the identity and $x*1=x+1$. The script [search.py](search.py) uses only the standard library. Its full output is in [search-output.txt](search-output.txt).

**Class searched.** All subalgebras of $A_n$, $3\le n\le 9$, that contain $0$, are tables in the sense of §1, and satisfy F(4) for some four of their own levels.

**Why the search is complete.**

- Lemmas 1 to 3 are applied inside $A_n$, so they need the distributive law there. The script checks this law on all triples of $A_n$ for $3\le n\le9$. So no theorem about Laver tables is assumed.
- Let $G$ be the set of all $x\ne0$ with $L_x^3(x)=0$. Reflexivity forces all proper elements of a subalgebra of the class to lie in $G$. The script checks that $G\cup\{0\}$ is closed under $*$. It also checks that each $x\in G$ acts on the exponents of 2 as Lemma 1 describes, with the exponent of $x$ as its level. So every subalgebra inside $G\cup\{0\}$ is a table, and its levels are the exponents that occur in it.
- For every four exponents $a<b<c<d$ the script takes **all** pairs $x:a\to b\to c$ and $y:b\to c\to d$ in $G$ and closes $\{0,x,y\}$ under the product. It then tests F(4) inside the closure, where rule 2 speaks only of the levels that are present. By Lemma 3 every member of the class contains one of these closures that is also a member. So the least size is found.

| table | pairs of rows | sizes of the tables generated by two rows, smallest first | least size in the class |
|---|---|---|---|
| $A_3$, $A_4$ | 0 | none | none |
| $A_5$ | 3 | 28, 29, 31 | 28 |
| $A_6$ | 15 | 28, 29, 31, 36, 44, 50, ... | 28 |
| $A_7$ | 63 | 28, 29, 31, 36, 44, 50, ... | 28 |
| $A_8$ | 255 | 28, 29, 31, 36, 44, 50, ... | 28 |
| $A_9$ | 1026 | 28, 29, 31, 36, 44, 50, ... | 28 |

The third column does not list every size in the class. In $A_5$ the class has exactly five members, of sizes 28, 29, 29, 30 and 31. Both readers found this by listing all 4,852 subalgebras of $A_5$ that contain 0, without Lemma 3. The script now does the same and agrees.

All the generated closures satisfy F(4). In $A_5$ the 28 elements are all residues except 1, 5, 9 and 17. The rule 1 rows are 25, 13, 3, 2 for the triples of 0, 1, 2, 4 in lexicographic order, and row 25 passes rule 2. In $A_5$ to $A_9$ there are 1, 2, 3, 4 and 6 generated tables with 28 elements. Within each $A_n$ they are isomorphic to each other.

**Images.** Let $\theta$ be a congruence in which $e$ is equivalent only to itself. If $x\,\theta\,y$, then $L_x^3(y)\,\theta\,L_y^3(y)=e$, so $x\le y$, and also $y\le x$. So $\theta$ joins only elements of one level. Conversely a congruence inside the levels keeps $e$ alone, and the image has the same levels, the same preorder and the same action on levels. So it still satisfies F(4). The script computes the largest such congruence by refining the partition into levels.

- None of the 28-element tables has a proper image of this kind.
- The same is true of all generated subalgebras found in $A_5$, $A_6$ and $A_7$, and of 235 of 255 in $A_8$ and 862 of 1026 in $A_9$. The others shrink, for example from 58 to 51 elements. No image has fewer than 28.

**Checks.**

- Every 28-element table, and one least image for each $n$, was checked as a bare multiplication table: left distributivity on all triples, the two identity laws, uniqueness of $e$, totality and transitivity of the preorder, rule 1 and rule 2.
- Calibration: the 31-element table ($A_5$ without 1) passes the same test.
- Calibration of Lemma 3: closing all quadruples of rows, one for each triple, in $A_5$, $A_6$ and $A_7$ also gives 28.
- For every pair of rows the script builds the 28 elements of the proof of Theorem 1 and confirms that they are different.
- As Theorem 2 requires, no $A_n$ with $n\le9$ contains the three rows used there.

The run took 10 seconds and 55 MB.

## 5. Five marks

**Theorem 2.** Let a table have ordinary levels $a<b<c<d<p$ and three rows

$$X_1:a\to b\to c,\qquad X_2:a\to c\to d,\qquad X:a\to b\to d\ \text{ with } X(i)<p\text{ for all levels }i<d.$$

Then there are at least $16\,m+2\ge66$ ordinary levels from $a$ to $p$, where $d$ is the $m$-th level after $a$ and $m\ge4$. In particular every table for F(5) has **at least 66 ordinary levels**.

For F(5) the rows exist: $X_1$ and $X_2$ by rule 1, and $X$ by rule 2 for the marks $a,b,d,p$.

*Proof.* Number the ordinary levels consecutively, so that differences of levels make sense. Put

$$w=X_2(b),\qquad v=X(c),\qquad u=X(w).$$

Strict increase gives $X_2(a)=c<w<X_2(c)=d$. So $c$ and $w$ are below $d$. By the condition on $X$, the values $v$ and $u$ are ordinary, and $d=X(b)<v<u<p$.

*Two rows at level $b$.* Put $B_1=X*X_1$ and $B_2=X*X_2$. Both have level $X(a)=b$. Transport, $(X*Y)(X(i))=X(Y(i))$, used for $i=a$ and $i=b$, gives

$$B_1(b)=X(X_1(a))=d,\qquad B_1(d)=X(X_1(b))=v,$$
$$B_2(b)=X(X_2(a))=v,\qquad B_2(d)=X(X_2(b))=u.$$

Since $b<c<d$, strict increase gives $d<B_1(c)<v$ and $v<B_2(c)<u$.

*Six rows at level $a$.* The rows $B_1,B_2$ fix $a$. Apply them to $X_1$ and $X_2$.

| row | sends |
|---|---|
| $X_1$ | $a\to b\to c$ |
| $X_2$ | $a\to c\to d$ |
| $B_1*X_1$ | $a\to d\to B_1(c)$ |
| $B_1*X_2$ | $a\to B_1(c)\to v$ |
| $B_2*X_1$ | $a\to v\to B_2(c)$ |
| $B_2*X_2$ | $a\to B_2(c)\to u$ |

*Each row doubles the distance from $a$.* If $y:a\to s\to t$ with $t$ ordinary, then $y$ maps the levels from $a$ to $s$ strictly increasingly to levels from $s$ to $t$. So $t-s\ge s-a$, that is, $t-a\ge2(s-a)$.

The first two rows give $m=d-a\ge4(b-a)\ge4$. The last four give $u-a\ge16(d-a)=16m$. Finally $p\ge u+1$. So $p-a\ge16m+1$, and there are at least $16m+2$ levels from $a$ to $p$. ∎

**Corollary.** Every table for F(5) has at least 89 elements. This is Theorem 1 with $N\ge66$.

**The case of equality.** Suppose there are exactly 66 ordinary levels, numbered $0,\dots,65$. Then all inequalities above are equalities. So the marks are $0,1,2,4,65$, we have $w=3$, $v=16$, $u=64$, and

$$X(i)=4^i\qquad(i=0,1,2,3).$$

Every table for F(5) with at most 81 ordinary levels has $m=4$, since $16\cdot5+2=82$. The first two rows then force $b=a+1$, $c=a+2$, $d=a+4$.

### When the bound becomes 257

**Proposition 3.** Let $a<b<c<d<p$ be marks as in F(5), in a table with fewer than 257 ordinary levels. Let $X$ be as in Theorem 2. Then every row $D$ with $\delta(D)=d$ whose second value $D(D(d))$ is ordinary satisfies

$$D(d)<X(c).$$

*Proof.* Keep the notation of Theorem 2. Let $D:d\to s\to t$ with $t$ ordinary, and suppose $s\ge v=X(c)$. We show that there are at least 257 ordinary levels.

Since $v\le s$, the value $D(v)\le D(s)=t$ is ordinary. Let $Y$ be a row $b\to c\to d$. The row $D$ fixes $b$, because $b<d$. So we have three rows at level $b$:

$$Y:b\to c\to d,\qquad B_1:b\to d\to v,\qquad D*B_1:b\to D(d)=s\to D(v).$$

The claim is that they give a list $b=x_0<x_1<\dots<x_8$ of ordinary levels such that for each $j<8$ there is a row $a\to x_j\to x'$ with $x'\le x_{j+1}$. Then $x_8-a\ge2^8(b-a)\ge256$ by the doubling of distances, and there are at least 257 ordinary levels.

Start with the list $b,c$ and the row $X_1$. Suppose we have a list of length $l$ (with $l$ steps) from $b$ to $x_l$, and a row $R:b\to y\to y'$ at level $b$ with $y'$ ordinary and $y\ge x_l$. Replace the last point $x_l$ by $y$. This only weakens the condition on the last step. Then apply $R$ to the old list. All its points are at most $y$, so their images are ordinary and at most $y'$. The row $R$ fixes $a$ and sends $b$ to $y$. By transport, $R$ applied to the old rows gives rows for the steps of the image list. So we can append it, and get a list of length $2l$ from $b$ that ends at most at $y'$.

Use $R=Y$ with $y=c$, then $R=B_1$ with $y=d$, then $R=D*B_1$ with $y=s\ge v$. The lengths are $1,2,4,8$. ∎

Some rows $D$ to which the proposition applies are forced by F(5). Let $T_1:a\to d\to p$, $T_3:b\to d\to p$ and $Z:c\to d\to p$ be triple rows, let $X_3:b\to c\to d$ satisfy rule 2 for the later mark $p$, and put $S=X_3*X_2$. Then the following rows have level $d$.

| row $D$ | $D(d)$ | $D(D(d))$ |
|---|---|---|
| $T_1*X_2$ | $T_1(c)$ | $p$ |
| $T_3*X_3$ | $T_3(c)$ | $p$ |
| $Z*(X_2*X_1)$ | $Z(w)$ | $p$ |
| $S*X_1$ | $S(b)$ | $X_3(w)<p$ |

For the last line, $S(a)=X_3(c)=d$ and $S(c)=S(X_3(b))=X_3(X_2(b))=X_3(w)$. For the third, $X_2*X_1:c\to w\to d$. So with fewer than 257 levels **all four numbers $T_1(c),T_3(c),Z(w),S(b)$ are smaller than $X(c)$**, for every choice of these rows. If one could show that F(5) always allows a choice with one of them at least $X(c)$, the bound would rise to 257. That is the number which the nested induction of the [variants note, §5](../full-domain-triples/drafts/huge-P-variants.md) gives for five marks with the stronger rule G.

### Why the argument stops at 66

Theorem 2 uses one application of rule 2. Each of its estimates is exact in the following picture with $a=0$, $b=1$, $c=2$, $d=4$.

| row | acts as | on the levels | first level sent to $\infty$ that the argument knows |
|---|---|---|---|
| $X_1$ | $i+1$ | $0\le i\le1$ | $2$ |
| $X_2$ | $i+2$ | $0\le i\le2$ | $4$ |
| $X$ | $4^i$ | $0\le i\le3$ | $4$ |
| $B_1$ | $4i$ | $0\le i\le4$ | $16$ |
| $B_2$ | $16i$ | $0\le i\le4$ | $16$ |

For the first four rows the last column holds because a row $x:a\to b\to c$ sends $c$ to $\infty$. For $B_2$ it holds because $B_2(v)=X(X_2(c))=X(d)=\infty$. Beyond the levels in the third column the formulas are not claimed. The six rows at level $a$ give the six steps $1\to2\to4\to8\to16\to32\to64$, and each step exactly doubles the distance from $0$. Doubling distances can therefore give nothing better **from these six steps**. This says nothing about other products of the five rows. To go on, one needs a row at level $a$ that sends $a$ to a level at or beyond $u$ and still has an ordinary second value, or a third step at base $b$ that starts at or beyond $v$. We looked for such a row among the products of the rows named in this section and found none that is forced without a comparison like $D(d)\ge X(c)$. This was a hand search and not a proof that none exists. The picture is no table: we do not know whether these actions extend to a full table, or even to a system of level actions closed under transport.

Added 2027-01-01: a [later note](f-five-marks.md) gives such a system of level actions with exactly 66 ordinary levels, so order and transport alone cannot improve the bound 66 or answer the last question of §6 with yes; for tables both questions of §6 stay open (status there: the theorem is checked by a second reader of the same model, the remarks in its §5 are a draft).

## 6. What is not shown

- No table for F(5) is given, of any size. None is known to us. Theorem 2 is only a lower bound, and nothing suggests that 66 is the true least number.
- The computation covers only $A_3$ to $A_9$. That 28 is least for **all** finite tables rests on the proof of Theorem 1, not on the computation.
- Uniqueness of the 28-element table among all tables is not checked here. The script only shows one isomorphism type within each searched $A_n$.
- The bound of 89 elements for five marks is crude.
- **Open, the smallest next question.** Is there a table for F(5) with exactly 66 ordinary levels? By the case of equality its marks would be $0,1,2,4,65$ and $X(i)=4^i$ for $i\le3$.
- **Open.** Does every table for F(5) have a row $D$ at level $d$ with $D(D(d))$ ordinary and $D(d)\ge X(c)$ for some $X$ as in Theorem 2? A yes gives 257 levels.

## 7. Changes after review

Two readers read the note: [report a](../../../reviews/f-small-witnesses/review-a.md) and [report b](../../../reviews/f-small-witnesses/review-b.md). Both say "holds as written", and neither found a false step or a gap. Each made four optional remarks. All are answered here. No statement was withdrawn, and no bound changed.

1. **The condition in Lemma 2(2)** (a1). It always holds. The lemma now says so and proves it. The places that use the lemma still name the value $\infty$, which does no harm.
2. **The distributive law in $A_n$** (a2). The search used it without a check or a source. The script now checks it on all triples for $n\le9$, and §4 says so.
3. **The source of the number 17** (a3, b1). It is a bound for P with five marks, and so for F. "In short" now says this and links the two notes.
4. **The picture at the end of §5** (a4). The formulas hold only on some levels, and the remark covers only six steps. Both are now stated.
5. **What is new in Theorem 1** (b2). The header now separates the known bound 28 from the count 22 and the bound $N+23$.
6. **The column of sizes in §4** (b3). It lists only tables generated by two rows. The heading and the text below the table now say so. The script now also lists the whole class in $A_3$, $A_4$ and $A_5$.
7. **A comment in the script** (b4). It said 65 levels where the note says 66. The script does not ask for the level $p$. Without $p$ the proof gives the 65 levels from $a$ to $u$. The comment now gives this reason.
