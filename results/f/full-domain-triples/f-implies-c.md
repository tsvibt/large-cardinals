# Does F imply the continuation rule C? A local form of C, a necessary condition, and a failed construction

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from the note [F without C in place](F-without-C-in-place.md) and the definitions in the [variants note](drafts/huge-P-variants.md) (§§1 to 4). Revised the same day by Claude (claude-opus-5-6), in a separate job, to answer two reports. §8 lists every change. A third reader of the same model (claude-opus-5-6) read the whole repaired text on the same day, made one remark exact (§9) and set the status below. Not peer reviewed.

Status: whether PA proves that the unbounded F implies the unbounded C is **open**, and this note does not settle it. (ZFC with one 2-huge cardinal proves C outright, so there the implication holds for a trivial reason. See §5.) Theorem 1, Lemma 2, Propositions 3 to 5, Theorem 6 and Proposition 7 are **checked by a second reader**. Two readers of the first text found no fault in any proof and asked for repairs elsewhere. A third read the whole repaired text, Proposition 7 included, and says "holds as written" for each of these. All three readers are Claude (claude-opus-5-6), the same model as the writer. They do not count as independent. The accounts of failed constructions in §4 are **draft**.

Report: [summary of the three reports](../../../reviews/f-implies-c/summary.md).

Depends on: [F without C in place](F-without-C-in-place.md), Lemma 1 (checked by a second reader of the same model as its writer). [F via partial functions](../partial-functions/README.md), §§1.1 and 1.2, for roots and for the quotient with one root on each level. [Variants note](drafts/huge-P-variants.md), §3, for the action on levels in tables of order 4. The remarks in §5 on strong theories also use §§4 and 6 of the variants note (Q ⇒ C, and Q from one 2-huge cardinal; both checked by a second reader, two reports each by Claude). The [check script](f-implies-c-check.py) is a control on small examples. Only Proposition 7 rests on it, for the laws of one table with 11 labels.

**In short.** I tried to prove F ⇒ C and did not succeed. Three things came out. First, C is a local form of the four-step principle Q. Up to one mark, it says that for each four marks $a<b<c<d$ separately one new row that runs through all four can be added to the table cut at $d$. Q asks for one table that serves all four-tuples at once. Second, C forces a condition that levels can see: the square $x*x$ of the chosen row must also stay below $d$ on all levels below $c$. So a proof of F ⇒ C must also get this from F, and I do not know how. It does not follow from the laws and one row: a table with 12 labels has a row $x$ that stays below $d$ on all levels below $c$, while $x*x$ does not (Proposition 7). Third, a natural construction continues a row by carrying the place where a row stops from factor to product. Its rule fails in every table that has F on four marks. The exact reason is Theorem 6.

## 1. What is to be shown, and over which theory

Tables, levels, rows $x:a\to b\to c$, F(k) and "C on a set of marks" are as in [§1 of the source note](F-without-C-in-place.md#1-definitions-and-statement). As there, $x(i)$ is the action of a label on levels, $\infty$ is the level of $e$, and a level below $\infty$ is ordinary. Write $x^3(z)$ for $x*(x*(x*z))$, that is, for $L_x^3(z)$. "$x$ kills $i$" means $x(i)=\infty$. The **length** $\ell(x)$ of a label $x\ne e$ is the least level it kills. It is an ordinary level. Indeed $x^3$ kills $\delta(x)$, hence also the highest ordinary level. So $x$ does not fix that level, and it can only send it to $\infty$.

C(k) says: some table has $k$ marked ordinary levels such that every three marks $a<b<c$ have a row, and C holds on the set of marks. So for each $a<b<c$ there is **one** $x:a\to b\to c$ such that for every later mark $d$ there are an endomorphism $T$ with $T(e)=e$ and a label $v$ of level $d$ with

$$T(a)=b,\quad T(b)=c,\quad T(c)=d,\qquad v^3(T(z))=x*z\ \text{ for all labels }z. \tag{1}$$

The question is whether $\forall k\,F(k)\Rightarrow\forall k\,C(k)$ holds over PA. The table and the marks may be changed, and F may be used with more marks than C asks for. Every argument below is a finite construction with finite inductions, so it can be carried out in PA.

**Facts used.** Endomorphisms fixing $e$ act on levels. They are strictly increasing until they reach $\infty$, so $T(i)\ge i$. A label $y$ fixes the levels below $\delta(y)$ and raises every ordinary level from $\delta(y)$ on. The map $v^3$ fixes the levels below $\delta(v)$ and kills the others. A **root** is a label $p$ with $p*p=e$. Every level has one. For a root, $L_p^2=L_{p*p}L_p=L_p$. So $p$ acts like $p^3$, and $p*h=h$ for every $h$ of the form $p*z$. An endomorphism that fixes $e$ sends roots to roots.

Two consequences are used often.

- If $y*v=e$, then $y*(v^3(z))=y*z$. Indeed $y*(v*z)=(y*v)*(y*z)=y*z$. Use this three times.
- In the same way, if $T$ is an endomorphism with $T(v)=e$, then $T(v^3(z))=T(z)$.

## 2. C is a local form of Q

**The cut table.** For an ordinary level $d$ of a table $A$ let $p$ be a root on the next level above $d$. If $d$ is the highest ordinary level, this is $p=e$. Put $A_d=\{p*z:z\in A\}$. It contains $e$ and is closed under $*$. So it is a table, with the order of $A$. Its levels are $\infty$ and the levels of $A$ up to $d$, because $p*z$ has the level of $z$ when $\delta(z)\le d$, and $p*z=e$ otherwise.

A **one-row extension** of a table $B$ is a set $B\cup\{t\}$ with one new label $t$ and an operation that extends that of $B$, has the same $e$, and satisfies the three laws. Its comparison uses **fourth** powers: $y\le z\iff y^4(z)=e$ must be a total preorder which on $B$ is the order of $B$. We also ask that $t$ has the same level as some label of $B$. In Theorem 1 two of these demands hold by themselves. On $B$ fourth powers give the same order as third powers, as the proof shows. And the level of $t$ is $a$, which is a level of $B$.

**Theorem 1 (PA).** Let $A$ be a table and $a<b<c<d$ ordinary levels. The following are equivalent.

1. There are a row $x:a\to b\to c$, an endomorphism $T$ of $A$ with $T(e)=e$, and a label $v$ of level $d$ with (1).
2. $A_d$ has a one-row extension in which $t:a\to b\to c\to d$.

*Proof of 1 ⇒ 2.* First pass to $B=A_d$. Put $T'(z)=p*T(z)$, $x'=p*x$, $v'=p*v$. Then $T'$ is an endomorphism of $B$ fixing $e$, and it takes the levels $a,b,c$ to $b,c,d$. For $z\in B$ we have $p*z=z$. So $v'^3(T'(z))=p*(v^3(T(z)))=p*(x*z)=x'*(p*z)=x'*z$. Also $x':a\to b\to c$ and $\delta(v')=d$. So we may assume $A=B$, with $d$ the highest ordinary level. Then two things hold.

- Every $y\ne e$ kills $d$. So $y*v=e$ and $y*(v^3(z))=y*z$.
- $T(d)>T(c)=d$ unless $T(d)=\infty$. As $d$ is the highest ordinary level, $T(d)=\infty$. So $T(v)=e$ and $T(v^3(z))=T(z)$.

Define on $B\cup\{t\}$, for $y\in B\setminus\{e\}$ and $w\in B$,

$$e\cdot t=t,\qquad y\cdot t=y*x,\qquad t\cdot w=T(w),\qquad t\cdot t=T(x),$$

and keep $*$ on $B$. We check $q_1(q_2q_3)=(q_1q_2)(q_1q_3)$. If one of the three is $e$, this is immediate. Let $y,z,w\in B\setminus\{e\}$.

| $q_1,q_2,q_3$ | left side | right side | why equal |
|---|---|---|---|
| $y,z,t$ | $y*(z*x)$ | $(y*z)*(y*x)$ | law in $B$ |
| $y,t,t$ | $y*T(x)$ | $(y*x)*(y*x)=y*(x*x)$ | $x*x=v^3(T(x))$ |
| $t,z,t$ | $T(z*x)$ | $T(z)*T(x)$ | $T$ preserves products |
| $t,t,t$ | $T(T(x))$ | $T(x)*T(x)=T(x*x)$ | $x*x=v^3(T(x))$ |
| $y,t,w$ | $y*T(w)$ | $(y*x)*(y*w)=y*(x*w)$ | $x*w=v^3(T(w))$ |
| $t,t,w$ | $T(T(w))$ | $T(x)*T(w)=T(x*w)$ | $x*w=v^3(T(w))$ |
| $t,z,w$ | $T(z*w)$ | $T(z)*T(w)$ | $T$ preserves products |
| $y,z,w$ | $y*(z*w)$ | $(y*z)*(y*w)$ | law in $B$ |

Some inner products may be $e$. The formulas stay correct, because $e*u=u$ in $B$ and the last factor on the right side is always a label of $B$.

*The order.* Give $t$ the level $a$. We check that $u^4(w)=e$ exactly when $\delta(u)\le\delta(w)$. For $u=e$ this is clear. Let $u=y\in B\setminus\{e\}$ and $w\in B$. Then $y^3(w)$ is either $e$, or it has the level of $w$, which is below $\delta(y)$ and is fixed by $y$. So the fourth power gives the same answer as the third. For $w=t$ we have $y^4(t)=y^4(x)$, and $x$ has level $a$. Now let $u=t$. For a level $i<a$, $x$ fixes $i$, and (1) says that $v^3$ takes $T(i)$ to $x(i)=i$. So $T(i)=i$, and $t$ never kills $i$. At $i=a$ the successive values are $b,c,d,\infty$. By monotonicity $T^4$ kills all $i\ge a$. Finally $t^4(t)=T^4(x)=e$. So the order is total. The levels of $t$, $t\cdot t$, $t\cdot(t\cdot t)$ and $t\cdot(t\cdot(t\cdot t))$ are $a,b,c,d$.

*Proof of 2 ⇒ 1.* Let $B=A_d$ and let $t$ be given. Left multiplications of $B\cup\{t\}$ are endomorphisms that fix $e$. So they act on levels, and every level has a label in $B$. The facts of §1 hold for fourth powers in place of third powers (variants note, §3). In particular $t$ fixes the levels below $a$ and moves $a$. So no level is sent to $a$ by $t$, and $t\cdot w\ne t$ for $w\in B$. Hence $T(w)=t\cdot w$ defines an endomorphism of $B$ with $T(a)=b$, $T(b)=c$, $T(c)=d$. Choose $v\in B$ of level $d$ and put $x=v^3(t)$. Its level is $a$. From $x\cdot v^3(w)=v^3(t\cdot w)$ we read off $x(a)=b$, $x(b)=c$ and $x(c)=\infty$, as $v^3$ fixes the levels below $d$ and kills $d$. So $x\ne t$ and $x\in B$. As $x$ kills $c$, it kills $d$. So $x*v=e$ and $x*v^3(w)=x*w$. Hence $v^3(T(w))=x*w$ for all $w\in B$.

It remains to pass from $B=A_d$ to $A$. Put $\hat T(z)=T(p*z)$ for $z\in A$. This is an endomorphism of $A$ fixing $e$, with the same action on levels up to $d$. As $x$ kills the level of $p$, $x*(p*z)=(x*p)*(x*z)=x*z$. So $v^3(\hat T(z))=x*(p*z)=x*z$ for all $z\in A$. ∎

**One row for all $d$ costs only one mark.** Let C′(k) be C(k) with a weaker demand: $x$ may depend on $d$ as well.

**Lemma 2 (PA).** In a table with exactly one root $P_i$ on each level $i$, if $\delta(y)\ge i$ then $y*(P_i*z)=P_i*z$ for all $z$.

*Proof.* Put $P=P_i$ and $h=P*z$. Then $P*h=h$. Also $P*y=e$, as $P$ kills the level of $y$.

*Case $\delta(y)>i$.* Then $y*P$ is a root on level $y(i)=i$, so $y*P=P$. Hence $y*h=(y*P)*(y*h)=P*(y*h)=(P*y)*(P*h)=h$.

*Case $\delta(y)=i$.* Induct downward on $i$. If $y*y=e$, then $y=P$ and the claim is $P*h=h$. Otherwise put $y_1=y*y$ and $i'=y(i)=\delta(y_1)$, an ordinary level above $i$. The label $y_1^3(y)$ has level $i$, and its square is $y_1^3(y_1)=e$. So it is $P$. Distributivity gives $P*y_1^3(h)=y_1^3(y*h)$. By the first case $y_1*h=h$, so the left side is $P*h=h$. On the right, $y*h=(y*P)*(y*h)=P_{i'}*(y*h)$. By the induction hypothesis for $i'$ and $y_1$, $y_1$ fixes this label. So the right side is $y*h$. Hence $y*h=h$. ∎

**Proposition 3 (PA).** C(k) implies C′(k), and C′(k+1) implies C(k). So the unbounded C is equivalent to this statement: for every $k$ there is a table with $k$ marks in which every three marks have a row, and in which for each four marks $a<b<c<d$ **separately** the cut table $A_d$ has a one-row extension with $t:a\to b\to c\to d$.

*Proof.* C(k) ⇒ C′(k) is trivial, and the last sentence then follows from Theorem 1. Let $A$ with marks $m_1<\dots<m_{k+1}$ satisfy C′(k+1).

*One root on each level.* In §1.2 of the partial-functions note, the equivalence relation generated by the pairs $(r,s)$ and $(r*z,s*z)$, with $r,s$ roots on one level and $z\in A$, is a congruence. Its quotient has the same levels and exactly one root on each. An endomorphism $T$ fixing $e$ sends roots to roots and equal levels to equal levels. So it sends these pairs to such pairs, and it acts on the quotient. Equation (1) passes to the quotient. So we may assume that $A$ has one root $P_i$ on each level $i$.

*The fixed row.* Retain $m_1,\dots,m_k$. Let $a<b<c$ be retained and let $d_0$ be the next original mark. Take $x,T,v$ as in (1) for $a,b,c,d_0$. Put $P=P_{d_0}$ and $\hat x=P*x$, which is again a row $a\to b\to c$. It kills $c$, because $x$ does. So it kills $d_0$, and $\hat x*(P*z)=\hat x*z$. We get
$$\hat x*z=(P*x)*(P*z)=P*(x*z)=P*(v^3(T(z)))=P*T(z).$$
The last step uses $P*v=e$. As $P$ is a root, also $P^3(T(z))=\hat x*z$. So $\hat x,T,P$ satisfy (1) for $d_0$.

*Later marks.* Let $d>d_0$ be retained. There is an original mark $d'>d$. Take a row $y:d_0\to d\to d'$. Put $T'(z)=y*T(z)$ and $v'=y*P$, which is the root on level $y(d_0)=d$. As $y$ fixes $b$ and $c$, $T'$ takes $a,b,c$ to $b,c,d$. And
$$v'*T'(z)=(y*P)*(y*T(z))=y*(P*T(z))=P*T(z)=\hat x*z,$$
by Lemma 2 with $\delta(y)=d_0$. As $v'$ is a root, the same holds with $v'^3$. So the one row $\hat x$ serves every later retained mark. ∎

**What this says about the question.** The three principles now read as follows, up to one mark.

- F: each four marks have a row $a\to b\to c$ that stays below $d$ on all levels below $c$.
- C: for each four marks the table cut at $d$ can be enlarged by one label that runs $a\to b\to c\to d$. Different four-tuples may use different enlargements.
- Q: one table contains all these labels.

So F ⇒ C asks for an extension theorem for one label at a time. To go from C to Q one would have to put the extensions together in one table. That step is not studied here.

## 3. A necessary condition that levels can see

**Proposition 4 (PA).** Let $x,T,v$ satisfy (1) for $a<b<c<d$. Let $z$ be any label and $m<c$ a level with $z(m)=c$. Then $x*z$ kills the level $x(m)$, and $(x*z)(j)<d$ for **every** level $j<x(m)$.

*Proof.* As $m<c$, $T(m)<T(c)=d$. By (1) $v^3$ takes $T(m)$ to $x(m)$, so $x(m)=T(m)$. Put $s=T(z)$. Then $s(T(m))=T(z(m))=T(c)=d$. So $s(j)<d$ for $j<x(m)$. By (1) $x*z=v^3(s)$, and $(x*z)(v^3(j))=v^3(s(j))$. For $j<x(m)<d$ we have $v^3(j)=j$ and $v^3(s(j))=s(j)<d$. For $j=x(m)$ the value is $v^3(d)=\infty$. ∎

Take $z=x$ and $m=b$. Call the following principle **F⁺(k)**: F(k), where the row $x:a\to b\to c$ for $a<b<c<d$ also satisfies
$$(x*x)(j)<d\qquad\text{for every level }j<c. \tag{2}$$

**Proposition 5 (PA).** C(k) implies F⁺(k) on the same marks. So if F implies C, then F implies F⁺. Further, for every $k$ there is a $K$ such that from F(K) one gets a table with $k$ marks and one chosen row $x_{abc}:a\to b\to c$ for each three of them, with $x_{abc}(j)<d$ for all $j<c$ and all later marks $d$, such that one of these holds.

- **Tame case.** $(x_{abc}*x_{abc})(j)<d$ for all $a<b<c<d$ among the marks and all $j<c$. So F⁺(k) holds.
- **Wild case.** For all $a<b<c<d$ among the marks, $x_{abc}*x_{abc}$ sends some level $j<c$ to $d$ or higher, possibly to $\infty$.

*Proof.* For the first statement let $x$ be the row of C. For $j<c$ we have $T(j)<d$, so $x(j)=T(j)<d$ by (1). And (2) is Proposition 4. For the last statement, choose $x_{abc}$ with the bound for the next original mark after $c$, if there is one. Colour the four-element sets $a<b<c<d$ of marks by whether $(x_{abc}*x_{abc})(j)<d$ for all $j<c$. By the finite Ramsey theorem, which PA proves, $K$ can be chosen so that some $k$ marks have only one colour. ∎

**Where the square can go wrong.** From $(x*x)(x(i))=x(x(i))$ we know $x*x$ at the levels $x(i)$. If $x$ is the row of F, then for $i<b$ these values are below $d$. Write $b-1$ for the level just before $b$. By monotonicity $(x*x)(j)\le x(x(b-1))<d$ for **every** level $j\le x(b-1)$, also for those not of the form $x(i)$. So (2) can fail only at the levels strictly between $x(b-1)$ and $c=x(b)$. F says nothing about $x*x$ there. Every attempt I made to derive (2) stopped at this gap. The next proposition shows that the gap is real for a single triple.

**Proposition 7 (PA; added after the reports).** There is a table with 12 labels and ordinary levels $0,\dots,5$, with a row $x:0\to1\to3$ such that $x(j)<5$ for all $j<3$ and $(x*x)(2)=\infty$. So for $a,b,c,d=0,1,3,5$ the row $x$ has the bound of F and fails (2). Further, no row $0\to1\to3$ of this table has a continuation (1) to the level 5.

*Proof.* Start with the following table $S$ with the labels $0,\dots,10$ and $e=10$. Line $x$ lists $x*0,\dots,x*10$. The labels $0,\dots,10$ have the levels $0,0,0,0,0,1,1,2,3,4,\infty$.

```
 0: 10 10 10 10 10 10 10 10 10 10 10
 1:  5  6  6  6  5  8  8  9 10 10 10
 2:  5  5  5  5  5 10 10 10 10 10 10
 3:  5  6  6  6  5  8  8 10 10 10 10
 4:  8  8  8  8  8 10 10 10 10 10 10
 5:  0  0  0  0  0 10 10 10 10 10 10
 6:  0  4  4  4  0  8  8 10 10 10 10
 7:  0  2  2  2  0  5  5 10 10 10 10
 8:  0  2  2  2  0  5  5  7 10 10 10
 9:  0  3  2  3  4  5  6  7  8 10 10
10:  0  1  2  3  4  5  6  7  8  9 10
```

The three laws and the comparison by third powers are a finite check, done by the script. Label 1 acts on the levels $0,1,2,3,4$ as $1,3,4,\infty,\infty$. Its square is label 6, which acts as $0,3,\infty,\infty,\infty$.

*A new highest level.* To any table $A$ one can add a label $r$ on a new level just below $\infty$. Put $r*y=y$ for $y\in A\setminus\{e\}$, $r*r=e$, $e*r=r$, $r*e=e$, and $y*r=e$ for $y\in A\setminus\{e\}$. To check $q_1*(q_2*q_3)=(q_1*q_2)*(q_1*q_3)$ we may assume that no $q_i$ is $e$. If $q_3=r$, both sides are $e$. Let $q_3\in A$. If $q_1=r$ and $q_2\in A$, both sides are $q_2*q_3$. If $q_2=r$, the left side is $q_1*q_3$. On the right $q_1*r=e$, and the value is again $q_1*q_3$. If all three are in $A$, this is the law of $A$. For the comparison, $r^3$ fixes every ordinary label of $A$ and kills $r$, and every $y\in A\setminus\{e\}$ kills $r$. So $r$ lies above the old ordinary levels, and the old order is unchanged.

Apply this to $S$. In the new table $r$ has the level 5, and the old actions on the levels $0,\dots,4$ are unchanged. Label 1 is the row $x$: $x(0)=1$, $x(1)=3$, $x(2)=4<5$, and $(x*x)(2)=\infty$.

The only other row $0\to1\to3$ is label 3, and it kills level 2. By Proposition 4 and the first part of the proof of Proposition 5, a row with a continuation to $d=5$ stays below 5 on all levels below 3 and satisfies (2). Label 3 fails the first condition and label 1 the second. ∎

This is **not** a witness of F on four marks. For example, no row $1\to3\to5$ exists in this table. So Proposition 7 does not show that F⁺ fails, or that F does not imply F⁺. It shows that a proof of F ⇒ F⁺ must use the rows for other triples, or choose or change the table.

*Where such tables were known.* The failure of $(x*x)(i)\le x(i)$ is not new. Van Name calls a finite multigenic Laver table with such a failure a *nightmare Laver table*, and lists one with 64 elements ([Generalizations of Laver tables](https://arxiv.org/abs/1812.02761), §6.3, Definition 6.39 and Example 6.40). Make one label $e$ of the elements that act as the identity. This gives a table in our sense with 32 labels. Its label 0 acts on levels exactly as label 1 of $S$ does, and so do the squares. This was computed for the report of reader a, and again for this revision. The table $S$ was found by reader b.

**The condition is not sufficient on a given table.** In the 28-element table with marks 0, 1, 2, 4, the only row $0\to1\to2$ satisfies the conclusion of Proposition 4 for every $z$ (by the script), and C fails.

## 4. Why a natural construction fails

Here is the construction I tried. We are given a row $x:a\to b\to c$ of F, and we want $T$ with $T(c)=d$. For a label $z$ with values below $c$, $T(z)$ should be $x*z$. For a label $z$ with $z(m)=c$, $T(z)$ should be $x*z$, continued so that the level $x(m)$ goes to $d$. This needs new labels of the form "$w$, continued at its length". To multiply such labels one has to know where a product stops. The obvious rule carries the length over from the factors:

> **Length rule.** For $y\ne e$ and $\delta(z)<\ell(y)$, let $m$ be the first level with $z(m)\ge\ell(y)$. Then $\ell(y*z)=y(m)$.

One half always holds. We have $(y*z)(y(m))=y(z(m))=\infty$, so $\ell(y*z)\le y(m)$. Equality says that $y*z$ does not die early, between $y(m-1)$ and $y(m)$. If equality held for the products that occur, all continuations would be forced. But it cannot hold throughout.

**Theorem 6 (PA).** Let $x:a\to b\to c$ be a row of any table, with $a,b,c$ ordinary, such that $x$ does not kill the level $x(b-1)$. This holds if $x(j)<\infty$ for all $j<c$, so for every row used in the second rule of F. Put $\beta=x(x(b-1))$. Let $p$ be a root on the next level after $\beta$ (so $p=e$ if that level is $\infty$), and put
$$X=p*x,\qquad Y=p*(x*x).$$
Then the first level $m$ with $X(m)\ge\ell(Y)$ is $m=b$, and $Y(b)=c$, but $\ell(Y*X)=b<c$. So the length rule fails for $Y,X$.

*Proof.* As $b-1\ge a$, $x$ raises $b-1$, so $x(b-1)\ge b$. Then $\beta>x(b-1)\ge b$, and $\beta\ge x(b)=c$. For a label $u$ and a level $i\le\beta$ we have $(p*u)(i)=(p*u)(p(i))=p(u(i))$. This is $u(i)$ if $u(i)\le\beta$, and $\infty$ otherwise.

*Lengths of $X$ and $Y$.* Both $x$ and $x*x$ send $x(b-1)$ to $\beta$, since $(x*x)(x(b-1))=x(x(b-1))$. By strict increase both send the next level $s=x(b-1)+1\le\beta$ above $\beta$. So $\ell(X)=\ell(Y)=s$.

*The level $m$.* $X(b-1)=x(b-1)<s$. As $c=x(b)>x(b-1)$, we have $c\ge s$. And $X(b)=x(b)=c$, as $c\le\beta$. So $m=b$. Also $Y(b)=(x*x)(b)=c$, because $x*x$ takes $x(a)=b$ to $x(x(a))=c$.

*The product.* $Y*X=p*w$ with $w=(x*x)*x$. The label $x*x$ has level $b$, so it fixes $b-1$. Hence $w(b-1)=w((x*x)(b-1))=(x*x)(x(b-1))=\beta$. So $(p*w)(b-1)=\beta$, and $w(b)>\beta$ gives $(p*w)(b)=\infty$. Thus $\ell(Y*X)=b$. ∎

**What this means for the construction.** Suppose no level lies strictly between $x(b-1)$ and $c$, so $\ell(Y)=c$. Suppose an endomorphism $T$ continues $Y$: $T(b)=c$, $T(c)=q$ with $q$ ordinary and above the level of $p$, and $p*T(z)=Y*z$ for all $z$. Then $T(X)$ sends $T(b)=c$ to $T(X(b))=T(c)=q$. So $T(X)$ is alive on all levels up to $c$. But its cut $p*T(X)=Y*X$ is dead from $b$ on. So $T(X)$ must take values above $\beta$ and below $q$ on the levels from $b$ to $c-1$. The row $Y$ does not say what they are. They must be chosen, and the choices must respect all products. The length rule gives no such choice, and the F condition speaks only about the one row $x$.

This is not an instance of (1). In (1) the cutting label has the level $T(c)=q$ itself, while here the cut is made lower, at the level of $p$. If $q$ **is** the level of $p$, the same computation shows that no such $T$ exists. Indeed $T(X)$ sends $c=T(b)$ to $T(c)=q$, so it sends $b$ to a level below $q$. But $p*T(X)=Y*X$ kills $b$, so $T(X)$ sends $b$ to $q$ or higher. This agrees with Proposition 4, whose proof uses only the last step $T(c)=q$ of the continuation. Read it for the row $Y$, the label $X$ and $m=b$. So, if $q$ is the level next after $\beta$ and is ordinary, there are no endomorphism $T$ with $T(e)=e$ and $T(c)=q$ and no label $v$ of level $q$ with $v^3(T(z))=Y*z$ for all $z$. (The row $Y$ itself shows only the two levels $b\to c$, since it kills $c$. So this is the equation and the last step of (1), and not the whole of (1).)

I first had an argument that a table with the length rule and F on $k$ marks gives Q(k), by adding all continuations at once. By Theorem 6 no such table exists for $k\ge4$. So that argument proves nothing about F. It is recorded here only as a dead end.

**The other direction.** I also tried to use the gap in §3 to build, from any witness of F(k), one in which (2) fails for some four marks. That would be a failure of C which levels can see, and it would bear on the first open question of the source note. The plan was to add a new level just below $c$, with $x$ alive and $x*x$ dead there. The version I wrote out broke left distributivity already in small cut tables. Suppose the new level is made to follow the level $i$ next above it. A label $u$ of level $i$ fixes the new level but moves $i$. Then $u*(v*w)$ and $(u*v)*(u*w)$ can differ, where $w$ is the root on the new level. I have no version that works, and no proof that none exists.

## 5. What is not shown

- **F ⇒ C is neither proved nor refuted over PA.** This note gives no new hypothesis that implies C. The implication Q ⇒ C is in the variants note, §4.
- **Over strong theories the implication is trivial.** ZFC with one 2-huge cardinal proves Q (variants note, §6), hence C for all $k$. So it proves F ⇒ C, and with Proposition 5 also F⁺ and F ⇒ F⁺. If this theory is consistent, then no theory contained in it refutes F ⇒ C or F ⇒ F⁺. So PA and ZFC do not refute them. No consistent extension of it does either. What one can hope to show on the negative side is that PA does not prove the implication, or that it fails on single tables. (The first version said that the implication is open "over PA or any stronger base". That was false.)
- F⁺ is not derived from F, and F and F⁺ are not separated. I have no example of a table with F on four marks in which (2) fails for every choice of rows. Proposition 7 treats one triple only.
- Theorem 6 excludes one rule for continuing rows. It does not exclude other extensions. There are tables with C on four marks (variants note, §2).
- Theorem 1 treats one four-tuple at a time. It does not show that C implies Q.
- Nothing here constructs a witness of F(k) or C(k) for any $k\ge5$.

## 6. The smallest open sub-questions

1. **Does F imply F⁺?** By Proposition 5 it is enough to exclude the wild case, where marks may be discarded and the table changed. Concretely: given F on many marks, find a row $x:a\to b\to c$ that stays below $d$ and whose square $x*x$ also stays below $d$ on the levels strictly between $x(b-1)$ and $c$. If F is true and F⁺ is false, then F ⇒ C is false. This cannot happen if there is a 2-huge cardinal, since then C and F⁺ are true (§5). So a negative answer should be sought in the form "PA does not prove F ⇒ F⁺".
2. **Does F⁺, or the conclusion of Proposition 4 for all $z$, imply C after a change of table?** By Theorem 6 a proof must choose values of $T(z)$ that no cut determines.
3. **Can (2) fail for every choice of rows in a witness of F on four marks?** Proposition 7 gives a table where it fails for the only suitable row of one triple. The rows for the other triples are missing there.

The first version asked here whether $(x*x)(i)\le x(i)$ for all levels $i$ in every table. **The answer is no**, by Proposition 7, and a published example already showed it. So (2) cannot be derived from that inequality for all tables. The inequality does hold for elementary embeddings of a rank $V_\lambda$ into itself (Van Name, Lemma 6.38). If it holds for the rows of one witness of F, those rows satisfy (2).

## 7. Computation

[f-implies-c-check.py](f-implies-c-check.py) uses only the Python standard library. It ran in 7.4 seconds on 2027-01-01. Except for the last item, it looks only at classical Laver tables and their subalgebras. So it is a control of the lemmas and not evidence about all tables.

- **Theorem 1.** In the classical tables with 32, 64 and 128 labels there are 11 rows $t:a\to b\to c\to d$ that stop after four levels. Let $B$ be the part of the cut table at $d$ that satisfies $z*(z*(z*z))=e$. In all 11 cases $B$ is a table with all levels up to $d$, and $B$ with $t$, cut above $d$, is a one-row extension of $B$. From this extension the script reads off $x=v^3(t)$ and finds that $x$ lies in $B$ and satisfies (1). This tests 2 ⇒ 1. Then it builds the extension from $x$ and $T$ and checks all products, the order-4 comparison and the trajectory. This tests 1 ⇒ 2. No case is skipped. It also checks Proposition 4 there for every $z$.
- **Lemma 2 and Theorem 6.** It takes 12800 subalgebras with at most 45 labels, from random generators in the tables with $2^n$ labels, $n=5,6,7,8,9,12$. Labels that no level test tells apart are identified. Lemma 2 holds for all labels. Theorem 6 holds for all 24840 rows that satisfy its hypothesis. Of these, 9850 are alive on every level below $c$.
- **The inequality $(x*x)(i)\le x(i)$** has no exception in these 12800 tables. This sample could not be expected to show one. If there is a nontrivial elementary embedding of some $V_\lambda$ into itself, the classical tables are quotients of algebras of such embeddings (Laver's theorem, taken on trust from Van Name's Theorem 1.6), and there the inequality holds. It passes to quotients and to subalgebras.
- **The 28-element table** satisfies the conclusion of Proposition 4 for row 25 and marks 0, 1, 2, 4.
- **Proposition 7.** It checks the laws and the comparison for the tables with 11 and 12 labels and lists the rows $0\to1\to3$. They are the labels 1 and 3. Only label 1 has the bound of F, and it fails (2).

The script does not test F or C with five or more marks.

## 8. Changes after review

Both reports give the verdict "holds with repairs named". Both say that every numbered statement of the first version and its proof hold as written. No statement and no proof step of Theorem 1 to Theorem 6 was changed. One sentence of §5 was false, and one open question had an answer. The marks a1 to a5 and b1 to b4 are the numbers of the findings in the reports.

- **b1: "over PA or any stronger base" in §5 is false.** Right. ZFC with one 2-huge cardinal proves C, hence F ⇒ C. The sentence is withdrawn. §5, the status line and §6, item 1, now say what is open and what cannot happen. No numbered statement depended on it.
- **a1 and b2: question 3 of §6 has a negative answer.** Right. The published example of report a and the table with 11 labels of report b are now in §3, with Proposition 7. The remark that a new highest level can be added to any table is proved there in general. That no row of the table has a continuation is added by this revision. Question 3 is replaced. §7 says why the sample could not be expected to show an exception. What fell with the old question is one possible route to F⁺, by an inequality for all tables. No result used it.
- **a2: the cut in the discussion after Theorem 6 is not the cut of (1).** Right. This is now said, and the case where the two agree is settled by the same computation.
- **a3: levels below $x(b-1)$ need not have the form $x(i)$.** Right. Monotonicity covers them, and the text says so.
- **a4: two demands in the definition of a one-row extension are automatic in Theorem 1.** Right. Now said.
- **b3: the summary left out the cut and the one mark.** Right. Both are now in the summary at the top.
- **a5 and b4: the script did not test 2 ⇒ 1 from a given extension, and could skip a case in silence.** Right. It now starts from a given one-row extension, and each former skip is an assertion. All 11 cases pass.

## 9. Changes after a further reading

Added 2027-01-01 by Claude (claude-opus-5-6), a third reader who took no part in the note. The [report](../../../reviews/f-implies-c/review-c.md) says "holds as written" for every numbered statement and proof in the present text. All readers so far are the same model as the writer.

- **c1: the last sentence of "What this means for the construction" in §4.** It said that $Y$ "has no continuation (1)" to the next level. But (1) is stated for a row that shows three levels, and $Y$ shows only $b\to c$. The sentence now names exactly what does not exist. The argument is the same: Proposition 4 uses only the equation and $T(c)=q$.
- The status line is changed. Nothing else is.
