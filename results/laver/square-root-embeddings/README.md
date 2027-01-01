# Root embeddings of Laver tables: a finite form of Laver's square root lemma for I1

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01. Made from the [search rules](../../../method/search-rules.md), the page on [rank-into-rank cardinals](../../../definitions/rank-into-rank.md), the page on [the Laver period statement](../../../principles/lt.md), and the published sources listed at the end. Revised the same day by Claude (claude-opus-5-6) after two readings; section 10 lists the changes. A third reader, again the same model, made the small changes in section 11. Not peer reviewed.

Status: checked by a second reader, for Lemmas 1 to 5 and Theorems A to E, with the remarks on row 2 and on the condition on $d$ in section 6. The reader of the present text is reader c (Claude, claude-opus-5-6), in a separate job. The writer, the reviser and all three readers are the same model, so these readings are not independent. Nobody from another vendor has read the note. Draft: the remark on primitive recursive arithmetic in section 8, and the two additions in section 11. What is said about the strength of LT and about the size of $F(4)$ is taken from the sources and was not checked. Nothing here is Lean-checked.
Report: [reviews/search-large-notions/review-c.md](../../../reviews/search-large-notions/review-c.md), on the present text. The [summary](../../../reviews/search-large-notions/summary.md) covers all three reports.

Depends on: basic facts on Laver tables from [Dougherty and Jech, Theorem 3.1′ and Proposition 3.2](https://arxiv.org/pdf/math/9209202#page=8). Theorem D also uses Dehornoy's theorem that the free left distributive algebra on one generator is left cancellative (Theorem 2.5 there). The remark after Theorem E uses their Theorem 4.4 and their remark on $k$-huge cardinals. The strength of LT is taken from [its page](../../../principles/lt.md), with the status it has there.

**In short.** The axiom I1 is stronger than I3, the axiom behind the Laver tables. A typical thing that I1 gives and I3 does not is Laver's square root lemma. It says that every I1 embedding j is k(k) for some embedding k, and k can be asked to do several things at once. Here k can be taken correct for formulas of any complexity fixed in advance, but it is not always an I1 embedding itself (section 1). This note writes that lemma as a question about finite tables:

> Can every Laver table be embedded in a larger one so that all its elements, except the largest, get square roots there with the side conditions of Laver's lemma?

The answer is yes exactly if the Laver period statement LT holds (Theorem B, over PA). So the candidate collapses to the known benchmark, and the extra strength of I1 is lost. The reason is exact: applying a row x to its own table turns x into the square x∗x, and so the old x becomes a root. Without tables, for cancellative algebras in general, the closure under the algebraic clauses of the lemma is provable outright (Theorem D). The clause on critical points has no meaning there and is not covered. Unbounded periods of row 2, in place of row 1, are also equivalent to LT (Theorem E). What remains is a short new way to state LT (Theorem A) with a striking first hard case.

## 1. The cardinal and the lemma

I1 says that there is a nontrivial elementary $j:V_{\lambda+1}\to V_{\lambda+1}$. Between I3 and I1 lie the maps $j:V_\lambda\to V_\lambda$ that are $\Sigma^1_n$, which means correct for formulas with $n$ alternating quantifiers over subsets of $V_\lambda$. For maps $j,k$ of $V_\lambda$ write $j(k)=\bigcup_{\alpha<\lambda}j(k\restriction V_\alpha)$. This is again such a map, and the operation is left distributive.

> **Square root lemma** (Laver; read in [Dimonte, Lemma 6.22](https://arxiv.org/pdf/1707.02613)). Let $n>1$ be odd, let $j$ be $\Sigma^1_n$ with critical point $\kappa$, let $\beta<\kappa$ and $A,B\subseteq V_\lambda$. Then there is a $\Sigma^1_{n-1}$ map $k:V_\lambda\to V_\lambda$ with $k(k)=j$, $k(B)=j(B)$, $k(A')=A$ for some $A'\subseteq V_\lambda$, and $\beta<\mathrm{crit}(k)<\kappa$.

I3 alone does not give this. Take $j:V_\lambda\to V_\lambda$ with the least critical point possible for this $\lambda$. If $k(k)=j$, then $\mathrm{crit}(j)=k(\mathrm{crit}(k))>\mathrm{crit}(k)$, against the choice of $j$. The same argument shows that some I1 embeddings have no root that is an I1 embedding for the same $\lambda$. The lemma gives an I1 embedding a $\Sigma^1_n$ root for each $n$, and not one root for all $n$. So roots are a real extra, and they looked like a good place to search for a finite shadow of I1.

The project already has a statement taken from square roots, [square-root descent](../../../principles/root-descent.md). There each root is cut down to a smaller table before the next step. Here nothing is cut down, and all elements get roots together.

## 2. The finite statement

**Tables.** $A_n$ is the set $\{1,\dots,2^n\}$ with the only operation that satisfies $a*1=a+1$ for $a<2^n$, $2^n*1=1$, and $a*(b*c)=(a*b)*(a*c)$.

**Level.** $v(x)$ is the exponent of 2 in $x$. So $v(2^n)=n$. The levels play the part of the critical points.

**Embedding.** An injective map $e:A_m\to A_n$ with $e(x*y)=e(x)*e(y)$.

> **RE (root embeddings).** For every $m$ there are $n$ and an embedding $e:A_m\to A_n$ such that every $x\in A_m$ with $x\ne2^m$ has an $r\in A_n$ with
> 1. $r*r=e(x)$;
> 2. every $e(a)$, $a\in A_m$, is of the form $r*b$ with $b\in A_n$;
> 3. $r*e(b)=e(x)*e(b)$ for every $b\in A_m$;
> 4. $v(r)<v(e(x))$, and $v(e(y))<v(r)$ for every $y\in A_m$ with $v(y)<v(x)$.

Clauses 1 to 4 are the four clauses of the lemma: $k(k)=j$; the prescribed $A$ is in the range of $k$; $k(B)=j(B)$; $\beta<\mathrm{crit}(k)<\mathrm{crit}(j)$.

The element $x=2^m$ is left out because its row is the identity. The identity has no critical point, and the lemma does not speak of it. Its image $2^n$ is its own square root, and $r=2^n$ gives clauses 1 to 3. The bare form keeps only clause 1:

> **SQ.** For every $m$ there are $n$ and an embedding $e:A_m\to A_n$ such that every element of the image is a square $r*r$.

**Class and kind.** Both are $\Pi^0_2$: for every $m$ there are $n$ and $e$, and the rest is a finite check. The kind is combinatorial. No model of set theory is built.

**Example.** Row 1 of $A_2$ is $2,4,2,4$. The map $1\mapsto2$, $2\mapsto4$ embeds $A_1$ in $A_2$. Here $2=1*1$ and $4=4*4$. For $m=2$, the smallest $n$ for RE is 5, with the embedding $1,2,3,4\mapsto12,16,28,32$ of $A_2$ in $A_5$. Roots for $x=1,2,3$ are $2,8,11$ (by computer, section 8).

## 3. Facts on tables

The **period** of row $a$ of $A_n$ is written $2^{o_n(a)}$. For an integer $a\ge1$ and $n$ with $2^n<a$, read $a$ modulo $2^n$.

* **(T1)** In one period, row $a$ increases strictly and ends in $2^n$. So $a*x$ depends only on $x$ modulo $2^{o_n(a)}$, takes $2^{o_n(a)}$ values, and $a*x=2^n$ if and only if $2^{o_n(a)}$ divides $x$. Also $2^n*x=x$.
* **(T2)** Reduction modulo $2^k$ is a homomorphism $A_n\to A_k$ for $k\le n$.
* **(T3)** $o_n(a)\le o_{n+1}(a)\le o_n(a)+1$, and $o_n(a)\le n$.

These are Proposition 3.2 of Dougherty and Jech and the lines before it. In (T3), if $2^n<a<2^{n+1}$, the period stays the same. For $a=2^n$ it stays $2^n$, and for $a=2^{n+1}$ it doubles.

**LT** says that $o_n(1)$ is unbounded as $n$ grows. By (T3) and $o_0(1)=0$, LT then gives for every $m$ an $n$ with $o_n(1)=m$.

> **Lemma 1.** Let $K=o_n(d)$. Then $L_d(x)=d*x$ is an embedding $A_K\to A_n$.

*Proof.* Let $x,y\in A_K$. The product of $x,y$ in $A_K$ is their product in $A_n$ modulo $2^K$ by (T2), and $L_d$ depends only on the argument modulo $2^K$. So $L_d(x*y)=d*(x*y)=(d*x)*(d*y)$. It is injective by (T1). ∎

> **Lemma 2.** Let $m\le n$ and let $f:A_m\to A_n$ be a homomorphism. Let $d\in A_n$ be the element with $d*1=f(1)$. Then $f(x)=d*x$ for all $x\in A_m$, and $o_n(d)\le m$. If $f$ is injective, $o_n(d)=m$.

*Proof.* In both tables $x+1=x*1$ for $x<2^m$. By induction, $f(x+1)=f(x)*f(1)=(d*x)*(d*1)=d*(x*1)=d*(x+1)$. In $A_m$ we have $2^m*1=1$. So $d*1=f(1)=f(2^m)*f(1)=(d*2^m)*(d*1)=d*(2^m*1)$, where the last product is in $A_n$. It is $2^m+1$ modulo $2^n$. By (T1), $2^{o_n(d)}$ divides $2^m$. The image has $2^{o_n(d)}$ elements, which gives the last claim. ∎

So *the embeddings of $A_m$ in $A_n$ are exactly the rows of $A_n$ with period $2^m$*. In particular $A_m$ has no embedding in itself except the identity: a row $d<2^m$ of $A_m$ has all values above $d$, so fewer than $2^m$ of them.

> **Lemma 3.** An embedding $e:A_m\to A_n$ satisfies $v(y)<v(z)\Rightarrow v(e(y))<v(e(z))$.

*Proof.* Let $e=L_d$ with $o_n(d)=m$. For $i<m$ let $k_i$ be the $k<n$ with $o_k(d)=i$ and $o_{k+1}(d)=i+1$. It is unique by (T3), and $k_0<k_1<\dots$. Let $y<2^m$. By (T2) and (T1), $2^k$ divides $d*y$ if and only if $o_k(d)\le v(y)$, for $k\le n$. So $v(e(y))=k_{v(y)}$. Finally $v(e(2^m))=v(2^n)=n$, which is larger than all $k_i$. ∎

> **Lemma 4.** Assume LT. Then $o_n(a)\to\infty$ as $n\to\infty$, for every integer $a\ge1$.

*Proof.* Induction on $a$. For $a=1$ this is LT. Let $a\ge2$, let $n$ be large, and put $K=o_n(a-1)$. By Lemma 1, $L_{a-1}:A_K\to A_n$ is an embedding that sends 1 to $a$. So $a*L_{a-1}(y)=L_{a-1}(1*y)$ for $y\in A_K$. Here $1*y$ takes $2^{o_K(1)}$ values and $L_{a-1}$ is injective. So row $a$ has at least $2^{o_K(1)}$ values, and $o_n(a)\ge o_K(1)$. By induction $K\to\infty$, and so $o_K(1)\to\infty$. ∎

## 4. Theorem A: the bare form

> **Theorem A (PA).** For all $m$ and $n$, the following imply each other in the order given, and the last one implies the first with $k$ in place of $n$.
> 1. $A_m$ has an embedding in $A_n$ whose image consists of squares.
> 2. $A_m$ has an embedding $e$ in $A_n$ for which $e(1)$ is a square.
> 3. $o_k(1)=m$ for some $k\le n$.
>
> So SQ is equivalent to LT. The least $n$ for a given $m$ in 1, and in 2, is the least $n$ for which row 1 of $A_n$ has period $2^m$.

*Proof.* From 1 to 2 is trivial.

*From 2 to 3.* Let $e(1)=r*r$. Let $s\in A_n$ with $s*1=r$, and $k=o_n(s)$. By Lemma 1, $L_s:A_k\to A_n$ is an embedding with $L_s(1)=r$. So $L_s(1*1)=r*r=e(1)$. Every $A_i$ is generated by 1. So the subalgebra of $A_n$ generated by $e(1)$ is $e(A_m)$, which has $2^m$ elements. It is also the image under $L_s$ of the subalgebra of $A_k$ generated by $1*1$. By Lemma 1, applied to row 1 of $A_k$, that subalgebra is the image of $A_{o_k(1)}$, which has $2^{o_k(1)}$ elements. Hence $m=o_k(1)$.

*From 3 to 1.* Let $o_k(1)=m$. Row 1 gives an embedding $e(x)=1*x$ of $A_m$ in $A_k$. Its values are squares: $e(1)=1*1$. For $2\le x\le2^m$ put $z=1*(x-1)$. Then
$$
1*x=1*\big((x-1)*1\big)=\big(1*(x-1)\big)*(1*1)=z*(1*1)=(z*1)*(z*1).\qquad∎
$$

**The first hard case.** Row 1 has period 16 for the first time in $A_9$. So $A_4$, with 16 elements, embeds in this way in $A_9$, with 512 elements, and in no smaller table. For $A_5$, with 32 elements, no such $n$ is known without a large cardinal. Assume LT, and let $u_0=1$, $u_{i+1}=1*u_i$. Let $F(i)$ be the largest $n$ for which $u_i$ has the value $2^n$ in $A_n$. In all larger tables $v(u_i)=F(i)$. The table of values gives $F(3)=4$. So $v(1*2^4)=v(u_4)=F(4)$ in all large tables (Dougherty and Jech, Lemma 4.3), and row 1 of $A_n$ has period at least 32 exactly if $n>F(4)$. Hence the least $n$ for $m=5$ is $F(4)+1$. [Dougherty, section 4](https://arxiv.org/pdf/math/9205202), gives what he calls most of a proof that $F(4)>F_9(F_8(F_8(254)))$, where $F_0,F_1,\dots$ is his fast-growing hierarchy. He works with elementary embeddings. That his bounds also hold for the function $F$ on tables is said in the proof of [Theorem 9.1 of Dougherty and Jech](https://arxiv.org/pdf/math/9209202). I took this from them and did not check it.

## 5. Theorem B: all clauses of the lemma

> **Theorem B (PA).** RE is equivalent to LT.

*Proof.* *RE implies LT.* Let $m\ge1$. Clause 1 for $x=1$ gives statement 2 of Theorem A. So for every $m\ge1$ some $k$ has $o_k(1)=m$.

*LT implies RE.* Assume LT and let $m$ be given. We treat the elements of $A_m$ one at a time.

*One step.* Let $K$ be given and $y\in A_K$, $y\neq2^K$. By (T3), $o_K(y)\le K$. By Lemma 4 and (T3) there is $N\ge K$ with $o_N(y)=K$, for the same integer $y$. By Lemma 1, $g(b)=y*b$ is an embedding $A_K\to A_N$. I claim that in $A_N$ the element $r=y$ is a root of $g(y)$ with all clauses:

1. $r*r=y*y=g(y)$.
2. $g(a)=r*a$.
3. $r*g(b)=y*(y*b)=(y*y)*(y*b)=g(y)*g(b)$.
4. Let $v=v(y)<K$. If $v(z)<v$, then $y*z\equiv2^v*z\equiv z$ modulo $2^v$ by (T2) and (T1), so $v(g(z))=v(z)<v(r)$. Next, $y\equiv2^v$ modulo $2^{v+1}$. In $A_{v+1}$ the element $2^v$ has period $2^v$ (Proposition 3.2(d)), so $2^v*2^v=2^{v+1}$ there. Hence $2^{v+1}$ divides $y*y$, if $v+1\le N$. This holds since $v<K\le N$. So $v(g(y))>v(r)$.

*Putting the steps together.* Let $x_1,\dots,x_q$ be the elements of $A_m$ below $2^m$. Put $K_0=m$ and let $e_0$ be the identity of $A_m$. When $e_{i-1}:A_m\to A_{K_{i-1}}$ is built, apply the step to $y_i=e_{i-1}(x_i)$. It is not $2^{K_{i-1}}$, because $e_{i-1}$ is injective and sends $2^m$ to $2^{K_{i-1}}$ by (T1) and Lemma 2. This gives $g_i:A_{K_{i-1}}\to A_{K_i}$. Put $e_i=g_i\circ e_{i-1}$. Let $e=e_q$, $n=K_q$.

Fix $i$ and put $h=g_q\circ\dots\circ g_{i+1}$, an embedding of $A_{K_i}$ in $A_n$, and $r=h(y_i)$. Then $e=h\circ g_i\circ e_{i-1}$.

1. $r*r=h(y_i*y_i)=h(g_i(y_i))=e(x_i)$.
2. $e(a)=h\big(y_i*e_{i-1}(a)\big)=r*h(e_{i-1}(a))$, where $e_{i-1}(a)$ is read in $A_{K_i}$.
3. Apply $h$ to clause 3 of the step, with $b$ replaced by $e_{i-1}(b)$.
4. By Lemma 3, $v(y)<v(x_i)$ gives $v(e_{i-1}(y))<v(y_i)$. Then clause 4 of the step and Lemma 3 for $h$ give $v(e(y))<v(r)<v(e(x_i))$.

Everything is a finite object, and the inductions are on arithmetical statements. ∎

**Why it works.** Laver's lemma is proved by applying $j$ to the statement to be proved. The applied statement asks for a root of $j(j)$, and $j$ is one. Elementarity brings the statement back. That step needs $j$ to respect quantifiers over subsets of $V_\lambda$. The finite proof goes the other way: it *pushes the whole table forward* by row $x$, and $x$ is then a root of its own image. Nothing has to be brought back. So the step that costs I1 does not occur.

## 6. Roots for other words

Let $w(t)$ be a word built from one variable $t$ with $*$. Each such word is $u_1(t)*(u_2(t)*(\cdots(u_p(t)*t)))$ for words $u_i$, $p\ge0$. A **$w$-root** of $x$ is an $r$ with $w(r)=x$.

> **Theorem C (PA).** LT implies: for every $m$ and every finite list of words there are $n$ and an embedding $e:A_m\to A_n$ such that each $e(x)$ has a $w$-root in $A_n$ for each $w$ in the list. Conversely, if this holds for one word $w$ with $p\ge1$ and $u_p(t)=t$, then LT holds.

*Proof.* Assume LT.

*Claim 1. For each word $u$ and integer $x\ge1$ let $u(x)_n$ be the value of $u$ at $x$ in $A_n$. Then $o_n(u(x)_n)\to\infty$.* For $u=t$ this is Lemma 4. Let $u=p*q$ and write $P,Q$ for the values of $p,q$ in $A_n$. Put $K=o_n(P)$. Since $(P*Q)*(P*z)=P*(Q*z)$, and $L_P$ is injective modulo $2^K$, row $P*Q$ has at least as many values as $Q*z$ has modulo $2^K$. By (T2) that is the number of values of row $q(x)_K$ of $A_K$. So $o_n(P*Q)\ge o_K(q(x)_K)$, and $K\to\infty$ by induction.

*Claim 2.* Let $w$ be as above and $c_i=u_i(x)_n$. Put $f_n=L_{c_1}\circ\dots\circ L_{c_p}:A_n\to A_n$. This is a homomorphism with $f_n(x)=w(x)_n$. By Lemma 2 it is a row $d_n$. Let $k_n=o_n(d_n)$, so that $f_n$ has $2^{k_n}$ values. *Then $k_n\to\infty$.* This follows by induction on $p$, as in claim 1: for $f=L_{c_1}\circ g$ the number of values is that of $g$ modulo $2^K$ with $K=o_n(c_1)$, hence that of $g_K$. The case $p=0$ is the identity.

*One step.* Let $x\in A_m$. The maps $f_n$ agree with one another under reduction, so $d_{n+1}\equiv d_n$ modulo $2^n$. By (T3), $k_n\le k_{n+1}\le k_n+1$. Also $k_m\le m$. So there is $N\ge m$ with $k_N=m$. By Lemma 1, $f_N$ gives an embedding of $A_m$ in $A_N$. It sends $x$ to $w(x)_N$, and $x\in A_N$ is a $w$-root of that. Treat all pairs $(x,w)$ one after another as in Theorem B. Embeddings keep the roots already found.

*Converse.* Let $m$ be given and $e(1)=w(r)$. As in Theorem A take $s$ with $s*1=r$ and $K=o_n(s)$. Then $2^m$ is the size of the subalgebra of $A_K$ generated by $w(1)$. By Lemmas 1 and 2 this is the number of values of the homomorphism $f$ of claim 2 for $x=1$ in $A_K$, since $f(1)=w(1)$. The map applied first is $L_{u_p(1)}=L_1$. So $2^m\le2^{o_K(1)}$. As $m$ was arbitrary, LT holds. ∎

The square is $w(t)=t*t$. Others with $u_p(t)=t$ are $t*(t*t)$ and $(t*t)*(t*t)$. The word $(t*t)*t$ is not covered by this converse. It is covered by the next theorem.

**Other rows than row 1.** Words in 1 are built from 1 with $*$. The **depth** of 1 is 0, and the depth of $b*c$ is one more than the larger depth of $b$ and $c$. For a word $a$ write $o_n(a)$ for $o_n$ of its value in $A_n$. By (T2) and (T3) this does not decrease when $n$ grows. Recall $u_0=1$ and $u_{i+1}=1*u_i$.

> **Lemma 5** (Dehornoy; Dougherty and Jech, Lemma 2.7). If $a$ has depth at most $i$, then $a*u_i=u_{i+1}$ in every $A_n$.

*Proof.* Induction on the length of $a$. For $a=1$ this is the definition. Let $a=b*c$. Then $b$ and $c$ have depth at most $i-1$, so $b*u_{i-1}=c*u_{i-1}=u_i$ and $b*u_i=u_{i+1}$. Hence $a*u_i=(b*c)*(b*u_{i-1})=b*(c*u_{i-1})=b*u_i=u_{i+1}$. ∎

> **Theorem E (PA).** Let $d\ge0$ be such that $u_d\ne2^n$ in some $A_n$. This holds for $d\le3$, since $u_3=16$ in $A_5$.
> 1. Let $a$ be a word in 1 of depth at most $d$. Then $o_n(a)$ is unbounded if and only if LT holds.
> 2. The converse in Theorem C holds for every word $w$ with $p\ge1$ for which $u_p(t)$ has depth at most $d$.
>
> So LT is equivalent to unbounded periods of row 2, and the converse in Theorem C holds for $(t*t)*t$.

*Proof.* *Part 1.* LT implies that $o_n(a)$ is unbounded by claim 1 in the proof of Theorem C.

Assume that LT fails, and let $M$ be the largest value of $o_n(1)$. Then $M\ge1$, since $o_2(1)=1$. Let $n$ be so large that $o_n(1)=M$, and let $k_0<k_1<\dots<k_{M-1}$ be the numbers from the proof of Lemma 3 for the row 1. Since $o_1(1)=0$, we have $k_0\ge1$, and so $k_i\ge i+1$. If $v(u_i)<M$, then $v(u_{i+1})=k_{v(u_i)}>v(u_i)$. If $v(u_i)\ge M$, then $u_{i+1}=2^n$ by (T1), and all later terms are $2^n$ too. So $v(u_M)\ge M$ and $u_{M+1}=2^n$. By (T2) this holds for all smaller $n$ as well.

So there is a least $j$ with $u_j=2^n$ in every $A_n$. All later terms have the same property, and $u_d$ does not have it. So $d\le j-1$. By the choice of $j$ there is $n_0$ with $u_{j-1}\neq2^{n_0}$ in $A_{n_0}$. Let $\ell<n_0$ be its level there. By (T2) its level is $\ell$ in all larger tables. Let $n\ge n_0$. Lemma 5 gives $a*u_{j-1}=u_j=2^n$ in $A_n$. By (T1), $2^{o_n(a)}$ divides $u_{j-1}$, so $o_n(a)\le\ell$. So $o_n(a)$ is bounded.

*Part 2.* As in the converse of Theorem C, for each $m$ there is $K$ such that $2^m$ is the number of values of $f$. The map applied first is the row of $u_p(1)$ in $A_K$. So $m\le o_K(u_p(1))$, and $o_n(u_p(1))$ is unbounded. Use part 1. ∎

*The case of row 2, written out.* If $o_n(1)=M$ for all large $n$, let $k$ be the largest number with $o_k(1)=M-1$ and put $z=1*2^{M-1}$. Then $v(z)=k\ge M$, so $1*z=2^n$. Also $2*z=(1*1)*(1*2^{M-1})=1*(1*2^{M-1})=1*z=2^n$. So $o_n(2)\le k$ for all $n>k$.

*The condition on $d$.* Where the condition fails, part 2 fails too. Suppose $u_d=2^n$ in every $A_n$. Then LT fails (Dougherty and Jech, Theorem 4.4). Let $x\in A_n$ and $s*1=x$, $K=o_n(s)$. By Lemma 1, $u_d(x)=s*u_d(1)=s*2^K=2^n$, where $u_d(t)$ is $u_d$ with $t$ in place of 1. So $w(t)=u_d(t)*t$ has $w(x)=x$ for all $x$, and the identity of $A_m$ already has all $w$-roots. So for this $w$ the converse holds if and only if $u_d\ne2^n$ in some $A_n$. Dougherty and Jech say, after Theorem 9.1, that a $d$-huge cardinal gives such an $n$. For a fixed $d$ one such $n$ can be checked by a finite computation. So if there is a $d$-huge cardinal, PA proves Theorem E for this $d$ without the condition.

## 7. Without tables the closure is free

> **Theorem D (ZFC, and much less).** Let $S$ be a set with a left distributive operation $\cdot$ in which $a\cdot b=a\cdot c$ implies $b=c$. Then $S$ is contained in such an algebra $G$ in which for every $x$, every one-variable word $w$ and every finite $F\subseteq G$ there is an $r$ with $w(r)=x$, all members of $F$ of the form $u_1(r)\cdot(\cdots(u_p(r)\cdot b))$, and, if $w(t)=t\cdot t$, also $r\cdot b=x\cdot b$ for all $b\in F$. If $S$ is countable, so is $G$.

*Proof.* Let $x\in S$ and $w$ be given. The map $\varphi=L_{u_1(x)}\circ\dots\circ L_{u_p(x)}$ is an injective homomorphism $S\to S$ with $\varphi(x)=w(x)$. Let $S'$ be a copy of $S$, with $y'$ the copy of $y$, and embed $S$ in $S'$ by $y\mapsto\varphi(y)'$. The image of $x$ is $w(x)'=w(x')$. So $r=x'$ is a $w$-root of it. The image of $b$ is $u_1(r)\cdot(\cdots(u_p(r)\cdot b'))$. If $w(t)=t\cdot t$, then $r\cdot(r\cdot b')=(r\cdot r)\cdot(r\cdot b')$, which is the last clause. Repeat this along a sequence of stages (transfinite, if $S$ is uncountable), take unions at limits, and treat every pair $(x,w)$ again and again, so that each finite $F$ is present before some treatment of its pair. Injectivity of left multiplication passes to unions. ∎

This applies to the free left distributive algebra on one generator, which ZFC proves to be cancellative. So *clauses 1 to 3 of the square root lemma, for finitely many elements at a time, have no strength as statements about algebras*. Clause 4 speaks of critical points. A bare algebra has no levels, so Theorem D says nothing about it. The difference to the tables is one of room. In a cancellative algebra each $L_x$ maps the algebra into itself injectively. In $A_m$ no $L_x$ with $x\neq2^m$ does, by the remark after Lemma 2. The table must be placed in a larger one, and that larger ones of the right kind exist is LT.

## 8. Strength, checks, judgement

**Upper bound.** I3 proves LT (Laver, published), so it proves RE and SQ. I1 is not needed.

**Lower bound.** Over PA, RE and SQ give everything LT gives. By a [preprint of Hu](https://hexagonmath.org/pdf/2612.03816v1#page=2), LT is equivalent to $\Sigma_1$ reflection for ZFC with an $n$-huge cardinal for each standard $n$. That claim is a draft in this repository (see [its page](../../../principles/lt.md)), and I did not check it. What is published and needs no preprint: LT is not provable in primitive recursive arithmetic ([Dougherty and Jech, Theorem 9.1](https://arxiv.org/pdf/math/9209202)). Theorems A and B are stated over PA. To carry this over to SQ and RE one needs only the direction to LT: RE gives an embedding for which $e(1)$ is a square, and statement 2 of Theorem A gives statement 3. Each step there is an argument about one finite table, by induction on a primitive recursive condition. So it should go through in primitive recursive arithmetic, and then SQ and RE are not provable there either. I did not write out the formal proof. This remark is a draft.

**Computer checks.** [check_roots.py](check_roots.py) with argument 14 ran for about 0.1 seconds and used tables up to $A_{14}$. It printed the following.

* The law holds for all triples in $A_0,\dots,A_5$. For $m\le4$ and $n\le6$ the homomorphisms and embeddings $A_m\to A_n$ are exactly the rows named in Lemma 2.
* Exponents of the period of row 1 for $n=0,\dots,14$: 0, 0, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4.
* Least $n$ in Theorem A, for both statements, for $m=0,\dots,4$: 0, 2, 3, 5, 9. This agrees with the theorem.
* Least $n$ for RE: 0, 2, 5 for $m=0,1,2$, and none up to 14 for $m=3$.
* The construction in the proof of Theorem B, with the least $N$ at each step, ends at $n=2$ for $m=1$. For $m=2$ the result depends on the order in which the elements are treated. The order 1, 2, 3 ends at $n=13$, by the steps 3, 4, 13. The order 3, 1, 2 ends at $n=6$, by the steps 4, 5, 6. The other four orders need $n>14$. The least $n$ for RE is 5, so no order is optimal, and the best one misses by one.
* Lemma 5 holds for $i\le3$ and $n\le14$. In $A_5$ the words $u_0,\dots,u_4$ are 1, 2, 12, 16, 32.
* For $2\le n\le14$ let $k$ be the largest number with $o_k(1)=o_n(1)-1$. Then $o_n(2)\le k$, with equality for $n=2,3,4,7,8$.

These are finite checks. They do not support anything about larger $m$.

**Against the [criteria](../../../method/criteria.md).**

| criterion | verdict |
|---|---|
| 1, simple to ask | SQ: yes, one line once Laver tables are known. RE: four clauses. |
| 3 and 4, finite, not a model | yes |
| 10, strength from the cardinal's own ability | No. The ability of I1 is to bring a statement *back* along j, and the finite form does not use it. |
| 14 and 15, below LT, new strength | No. It is equivalent to LT. |

**Decision.** Do not add RE or SQ as principles. SQ, and unbounded periods of row 2 (Theorem E), are each worth a line among the equivalent forms of LT. It is close to known ones: Dougherty and Jech, Theorem 4.4, already test the iterated squares $v_{k+1}=v_kv_k$ of 1, which are equal to the words $u_{k+1}=1u_k$. I did not find the embedding form in the two papers opened or in one web search. That is not a claim of priority.

**What the collapse teaches about the search.** Suppose a finite statement asks that equations $w(r)=x$ in one unknown be solved after an embedding, and the solution may be the old element itself. Then pushing forward solves it, and LT is enough. A shadow of I1 that goes beyond LT has to forbid the push. Keeping single elements fixed is too much (section 9, item 2). Keeping some levels fixed might be a way.

## 9. What is not shown

1. **No finite statement beyond LT.** This note does not show that no finite shadow of I1 can exceed LT. It shows that the clauses of the square root lemma, read after an embedding, do not.
2. **Roots that fix something.** In RE the whole table moves. Ask in addition that $e(a)=a$ for some given $a<2^m$. Then $d*a=a$ for the row $d$ of $e$. If $d<2^n$, row $d$ increases strictly from $d+1$ during its period $2^m$, so $d*a\ge d+a>a$. So $d=2^n$, $m=n$, and $e$ is the identity. But 1 is not a square in $A_m$ for $m\ge1$, so this naive form is false. Levels can be kept fixed instead: clause 4 holds with $v(e(y))=v(y)$ in a single step for levels below that of $x$. Whether a form with fixed levels for several steps gives more than LT is open and was not studied.
3. **Other words.** Theorem E leaves the converse for words with $u_p$ of depth 4 or more conditional: PA has to know that $u_d\ne2^n$ in some $A_n$. For $d=4$ the first such $n$, if there is one, is $F(4)+1$. By the bound quoted in section 4 it is far too large to be reached by computing tables. The first text of this note asked whether unbounded periods of row 2 give LT. They do. The project's question whether [row 1 has at most the period of row 2](../../../principles/l2.md) in every table stays open here. Theorem E speaks only of both being unbounded.
4. **Least sizes for RE.** Nothing is proved about the least $n$ for $m=3$, except $n>14$ by computer.
5. **Square-root descent.** Nothing here decides whether [D₂](../../../principles/root-descent.md) gives back LT. In D₂ a later root is a root only after reduction to a smaller table, and the argument of Theorem A uses a root in one table for an embedded copy of a table of prescribed size.
6. **The first hard case** in section 4 rests on a growth bound from the literature, and on LT.

## 10. Changes after review

Two readers wrote [report a](../../../reviews/search-large-notions/review-a.md) ("holds as written") and [report b](../../../reviews/search-large-notions/review-b.md) ("holds with repairs named"). Neither found a gap in a proof. No statement or proof of Lemmas 1 to 4 and Theorems A to D was changed. The number in the report is in brackets.

1. **Theorem D and the "same closure"** (a1, b3). The first text said that the closure of the lemma is provable for all cancellative algebras, and that the algebra in the lemma has no strength. That was false as stated, because clause 4 has no counterpart in an algebra without levels. Both sentences are withdrawn and now speak of clauses 1 to 3. Nothing depended on them.
2. **Row 2** (a2, b1). The first text called it unknown whether unbounded periods of row 2 give LT. Both readers proved that they do, separately and by the same argument, and both gave the extension to words of small depth. This is now Theorem E. The proof here was written out again. Lemma 5 is proved, and the argument no longer quotes Theorem 4.4 of Dougherty and Jech for the existence of $j$.
3. **The order of the steps** (b2). The first text said that the construction needs $n>11$ for $m=2$. That is true only for the order 1, 2, 3. The script now tries all orders, and section 8 gives the numbers.
4. **Which embeddings are roots** (b4, and a remark in a). The summary could be read as giving an I1 root to every I1 embedding. That is false. Section 1 now says why.
5. **The element $2^m$** (b5). Section 2 now says why RE leaves it out.
6. **Primitive recursive arithmetic** (b6). Section 8 now says which directions are needed and that they are not written out as formal proofs.
7. **The pointer to rows one and two** (b7). It said that the page is related to the question on row 2. The inequality there gives only that row 2 is unbounded if row 1 is, which Lemma 4 gives anyway. The sentence is replaced.

Report a also has a remark on the page for rows one and two itself. That page was not changed here. The [ledger entry](../../../ledger/2027-01-01-claude-research-search-large-notions.md) passes the remark on.

## 11. Changes after a further reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/search-large-notions/review-c.md). That reader went through the whole repaired note. The verdict is "holds as written" for Lemmas 1 to 5 and Theorems A to E. Every finding of reports a and b is answered in the text. No lemma, theorem or proof was changed.

1. **A false sentence after (T3).** It said that the period stays the same for every $a>2^n$ with $a\neq2^{n+1}$. That fails for $a>2^{n+1}$: for $a=5$ and $n=1$, $o_1(5)=o_1(1)=0$ and $o_2(5)=o_2(1)=1$. It is true for $2^n<a<2^{n+1}$, and the sentence now says so. Nothing depended on it.
2. **A detail in the proof of Theorem E.** The proof uses $v(1*y)=k_{v(y)}$ for $y=u_i$, which may be larger than $2^M$. Lemma 3 has it for $y<2^M$. It holds whenever $v(y)<M$, because row 1 depends only on $y$ modulo $2^M$ and the level does not change under this reduction.

Two additions. Both are a **draft**: nobody but their writer has read them.

* *The condition on $d$ is also needed for part 1 of Theorem E.* Suppose $u_d=2^n$ in every $A_n$. Then $o_n(u_d)=n$ is unbounded, and LT fails. So part 1 is false for $a=u_d$.
* *Row 1 is the first to reach period 32.* Let $a$ be a word in 1 of depth at most 3. If $o_n(a)\ge5$, then $o_n(1)\ge5$. *Proof.* Since $o_n(a)\le n$, we have $n\ge5$, and so $v(u_3)=4$ in $A_n$. Suppose $o_n(1)\le4$. Then $a*u_3=u_4=1*u_3=2^n$ by Lemma 5 and (T1). So $2^{o_n(a)}$ divides $u_3$, and $o_n(a)\le4$. ∎ In particular row 2 has period at most 16 in every table in which row 1 has.

## Sources opened

* V. Dimonte, [I0 and rank-into-rank axioms](https://arxiv.org/pdf/1707.02613), 2017: Lemma 6.22 with its proof and the remarks around it. The lemma is due to R. Laver, *Implications between strong large cardinal axioms*, which I did not open.
* R. Dougherty and T. Jech, [Finite left-distributive algebras and embedding algebras](https://arxiv.org/pdf/math/9209202): parts of sections 2 to 4, and section 9 with Theorem 9.1.
* R. Dougherty, [Critical points in an algebra of elementary embeddings](https://arxiv.org/pdf/math/9205202): section 1 and the beginning of section 4.
