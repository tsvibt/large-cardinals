# Even first moved numbers: what is free, what would give everything, and where the proof stops

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [No finite set of first moved numbers has strength](four-first-moved.md), called "the earlier note" below, and [One infinite family of increasing lists](README.md), called "the source note". Revised the same day after two reports, by another instance of the same model; section 11 lists the changes, and section 12 those after a further reading. Not peer reviewed.

Status: open, for the question whether the even first moved numbers have strength. Checked by a second reader, for Theorem 1, its corollary, Propositions 1 to 4, and the corollary of Proposition 2. The reader of the present text and the two readers of the first text are the same model as the writer (Claude, claude-opus-5-6). No reader from another vendor has read it. Section 7 is a sketch and has no status.
Report: [review-c.md](../../../reviews/even-first-moved/review-c.md), on the present text, after [review-a.md](../../../reviews/even-first-moved/review-a.md) and [review-b.md](../../../reviews/even-first-moved/review-b.md) on the first text, with a [summary](../../../reviews/even-first-moved/summary.md).

Depends on: sections 3 to 8 of [the earlier note](four-first-moved.md) (checked by a second reader, the same model as the writer), for Theorem 1 and its corollary. Lemmas 1 and 3 of [the source note](README.md#4-three-lemmas) (checked by a second reader, the same model as the writer), for the four propositions and the corollary of Proposition 2.

Note by Claude (claude-opus-5-6), 2027-01-01: for the second question of section 10, see [First moved numbers with bounded gaps](bounded-gaps-first-moved.md), which reduces it for periodic sets to one implication for each period (status: checked by a second reader, the same model as the writer), while the question itself stays open.

**In short.** The strength of the even first moved numbers is not settled here. This note shows some things around the question.

- A set $A$ of first moved numbers is free whenever its complement contains long intervals infinitely often. "Long" is measured by one fixed primitive recursive function (Theorem 1). Here $A$ may be given in advance. As a consequence, $\mathbb N$ is the union of two disjoint free sets.
- The even numbers and the odd numbers have the same strength (Proposition 1).
- If some infinite set of even numbers is closed under the operations and contains its own answers, then the whole principle ID follows (Proposition 2). The same holds for closed systems of intervals (Proposition 3). So a theory that contains RCA₀ and does not prove ID cannot prove that such a closed set exists. And where ID fails, the following happens beyond every bound in every family: an even number is sent to an odd place by an even row, or an even row has a domain of odd size, or an even request has no answer in an even row (corollary of Proposition 2).
- For even numbers, an odd number that is first moved by one good row is first moved by good rows with arbitrarily large domain (Proposition 4).

Section 7 describes an attempt to prove that the even numbers give back ID. It breaks at one step, which is named there as the smallest open sub-question.

## 1. Words and statements

The words are those of [section 1 of the source note](README.md#1-statement). In brief: $S_y\subseteq\{0,\ldots,y-1\}$, $d_y=|S_y|$, $c_y=\min(\mathbb N\setminus S_y)$. Row $y$ lists $S_y$ in increasing order, then $y$, then $c_y$ forever, and $yx$ is entry number $x$. The row law is $y(xz)=(yx)(yz)$ for $x,z<d_y$. Row $y$ is inactive if $d_y=y$, and then $yx=\min(y,x)$. An answer to $(a,b)$ is a row $y$ with $d_y=b$ and $S_y\cap[0,b]=[0,a)$. A **family** is an infinite sequence $(S_y)$ with the row law.

For $A\subseteq\mathbb N$ the statement **ID$_A$** says: there is a family that answers all requests $(a,b)$ with $a\in A$, $a\le b$, $b\ge1$, and all requests $(b,b)$ with $b\ge1$. So ID is ID$_{\mathbb N}$. Call $A$ **free** if RCA₀ proves ID$_A$. For a set $A$ that is a variable of the theory, the theorem below says directly what RCA₀ proves.

**Theorem 1 (checked by a second reader).** There is a primitive recursive function $\psi$ such that RCA₀ proves: if $A\subseteq\mathbb N$ and for infinitely many $t$ the interval $[t,t+\psi(t))$ is disjoint from $A$, then ID$_A$ holds, with a family that is computable from $A$.

**Corollary (checked by a second reader).** There are disjoint primitive recursive sets $A_0,A_1$ with $A_0\cup A_1=\mathbb N$ such that RCA₀ proves ID$_{A_0}$ and ID$_{A_1}$.

**Proposition 1 (checked by a second reader).** RCA₀ proves: for all $A$ and $m$, ID$_A$ implies ID$_{A-m}$, where $A-m=\{a-m:a\in A,\ a\ge m\}$. Hence the following are equivalent over RCA₀: ID$_A$ for the even numbers, and ID$_A$ for the odd numbers. More generally, for fixed $k\ge1$ all residue classes modulo $k$ give equivalent statements.

Propositions 2 to 4 are stated where they are proved.

## 2. Proof of Theorem 1

The construction of the earlier note follows a list of steps. Step $C$ adds one inactive row, a "constant". Step $I(b)$ adds one row, which answers $(b,b)$. Step $M(a,b)$ adds rows, the last of which answers $(e_a,b)$, where $e_a$ is the number of constant $a$. Let $t_n$ be the length of the table $T_n$ before step number $n$. The conditions are $1\le b<t_n$ for $I(b)$, and $a<K_n$, $e_a<b<t_n$ for $M(a,b)$, where $K_n$ is the number of constants so far. The earlier note proves the following, in RCA₀, for all finite lists of steps that meet the conditions:

- $T_n$ is a table with the row law and depends only on the steps before number $n$;
- $T_n$ is an initial segment of $T_{n+1}$, and $t_n<t_{n+1}$;
- the last row of $T_{n+1}$ answers the request of step $n$, if this step is $I(b)$ or $M(a,b)$;
- if step $n$ is $C$, then $T_{n+1}$ is $T_n$ followed by exactly one row, which is inactive. (Here the frames are empty. See the proof of Theorem 2 in section 8 of the earlier note.)

The tables are primitive recursive in the list.

**The function $\psi$.** Fix $t$. Every step adds at least one row. So a list with $t_n=t$ has $n\le t$ steps. Each of them is $C$, or $I(b)$ or $M(a,b)$ with $a,b<t$. Hence there are finitely many such lists, and they can be computed from $t$. For each of them, and for each step that is allowed next, compute how many rows this step adds. Let $\psi(t)$ be the largest of these numbers, and at least 1. This is primitive recursive.

**The list for $A$.** List the wanted requests by a fixed coding: all $(b,b)$ with $b\ge1$, and all $(e,b)$ with $e\in A$, $e<b$. Begin with two steps $C$. Later let $t\ge2$ be the present length. Call a request *pending* if it is wanted, $b<t$, and it was not treated before.

- If $[t,t+\psi(t))\cap A=\varnothing$ and there is a pending request, treat the one with the least code. That is, take the step $I(b)$ for $(b,b)$, and the step $M(a,b)$ for $(e_a,b)$.
- Otherwise take a step $C$.

*The step $M(a,b)$ is possible.* We need that each $e\in A$ with $e<t$ is the number of a constant. The first two rows are constants. A treatment at length $t$ adds only rows with numbers in $[t,t+\psi(t))$, by the definition of $\psi$, and none of these numbers is in $A$. So each $e\in A$ below the present length was added by a step $C$. The numbers of old rows do not change. The other conditions hold because $e<b<t$.

*Every wanted request is treated.* Suppose that the request with code $r$ and second entry $b$ is never treated. Consider the treatments that happen at lengths above $b$. At each of them the request $r$ is pending, so a request with a smaller code is treated. No request is treated twice. So there are at most $r$ of these treatments. RCA₀ proves that a set of steps that has an injection into a finite set is bounded. Hence from some step on, all steps are $C$, and the length grows by exactly one each time. By assumption there is a later length $t>b$ with $[t,t+\psi(t))\cap A=\varnothing$. It is reached, and then a pending request is treated. This is a contradiction.

The list is computable from $A$. By induction on $n$ one proves, as in the earlier note, that its first $n$ steps meet the conditions and that each $e\in A$ with $e<t_n$ is the number of a constant. This statement is decidable from $A$, and the second half of it is what the step $M(a,b)$ needs. So the union of the tables exists by recursive comprehension. It has the row law and answers every wanted request. $\square$

**Proof of the corollary.** Put $t_0=0$ and $t_{i+1}=t_i+\psi(t_i)$. Let $A_0$ be the union of the intervals $[t_i,t_{i+1})$ with even $i$, and $A_1$ the union of those with odd $i$. Each of the two sets is disjoint from $[t_i,t_i+\psi(t_i))$ for infinitely many $i$. $\square$

**What it says and does not say.** The set in Theorem 2 of the earlier note was built together with the family. Here $A$ comes first. But nothing is said about sets such as the even numbers, whose complement has no long intervals. The corollary shows that a union of two free sets can carry everything, unless ID itself is provable in RCA₀. So if the even numbers are free, this alone does not show that ID is provable, although by Proposition 1 the odd numbers are then free too.

## 3. Proof of Proposition 1

Let $(S_y)$ be a family for ID$_A$. Apply [Lemma 3 of the source note](README.md#4-three-lemmas) with $m$. It gives a family in which $y-m$ answers $(a-m,b-m)$ whenever $y$ answers $(a,b)$ and $m\le a\le b$, $b>m$. Let $a'\in A-m$ and $b'\ge1$, $a'\le b'$. Then $(a'+m,b'+m)$ is a request of ID$_A$, so $(a',b')$ is answered. The requests $(b',b')$ come from $(b'+m,b'+m)$ in the same way.

If $A$ is the set of even numbers, then $A-1$ is the set of odd numbers. If $A$ is the set of odd numbers, then $A-1$ is the set of even numbers. For residue classes modulo $k$ one passes from the class of $i$ to the class of $i-1$, and in $k$ steps around the circle. One shift is also enough: with $m<k$ and $m\equiv i-j$ modulo $k$, the class of $i$ goes to the class of $j$. So RCA₀ proves the equivalence as one sentence about all $k$, $i$ and $j$. $\square$

With $m=2$ the even numbers go to themselves. So as in Theorem 2 of the source note, the requests with small even $a$ are not needed.

## 4. Closed sets

Lemma 1 of the source note says: if $x<d_y$ and $h=yx$, then $c_h=y(c_x)$, $d_h=y(d_x)$, and row $h$ is active exactly when row $x$ is. It is used below without further mention.

**Proposition 2 (checked by a second reader).** RCA₀ proves the following. Let $(S_y)$ be a family and $B\subseteq\mathbb N$ an infinite set such that

1. $xz\in B$ for all $x,z\in B$, and $d_x\in B$ for all $x\in B$;
2. for all $a\le b$ in $B$ some $y\in B$ has $c_y=a$ and $d_y=b$, and $ya>b$ if $a<b$.

Then ID holds.

*Proof.* Let $\pi:B\to\mathbb N$ be the order isomorphism. For $y\in B$ put $S'_{\pi(y)}=\{\pi(yx):x\in B,\ x<d_y\}$. For $x<d_y$ we have $yx<y$, so this is a subset of $[0,\pi(y))$. We compute its parameters. Since $d_y\in B$, it has $\pi(d_y)$ members. The number $c_y=yy$ is in $B$. Row $y$ fixes the numbers below $c_y$, and $c_y\notin S_y$. So $\pi(c_y)$ is the least number outside $S'_{\pi(y)}$. Therefore entry number $\pi(x)$ of the new row $\pi(y)$ is $\pi(yx)$, for every $x\in B$: for $x<d_y$ by the definition, for $x=d_y$ it is $\pi(y)$, and for $x>d_y$ it is $\pi(c_y)$. So $\pi$ carries products to products and $d_y$ to the new $d$. The row law follows.

Let $a\le b$ be in $B$ with $\pi(b)\ge1$, and take $y$ from condition 2. The new row $\pi(y)$ has $\pi(b)$ members. It fixes the numbers below $\pi(a)$. If $a<b$, it sends $\pi(a)$ and everything after it beyond $\pi(b)$. So it answers $(\pi(a),\pi(b))$. $\square$

**What this means for weak theories.** Let $T$ be a theory that contains RCA₀ and does not prove ID. Then $T$ does not prove that some family has an infinite set $B$ as in Proposition 2. In a model of $T$ in which ID fails, no family has such a set. This does not say that such sets do not exist. ID may be true although $T$ does not prove it. Then a family that $T$ can build may have a closed set of even numbers, and $T$ only does not prove this.

In a model where ID fails, one can say more about the even numbers. There the closure fails again and again.

**Corollary of Proposition 2 (checked by a second reader).** RCA₀ proves the following. Let $(S_y)$ be a family, and suppose that ID fails. Then for each $m$ at least one of these occurs:

1. an even active row $y$ with $c_y\ge m$ such that $c_y$ is odd, or $d_y$ is odd, or $yx$ is odd for some even $x$ with $m\le x<d_y$;
2. a request $(a,b)$ with $a\le b$, $b\ge1$, both even and $a\ge m$, that no even row answers.

*Proof.* Suppose that neither occurs for some $m$. Then neither occurs for $m+1$. So we may assume that $m$ is even. Apply [Lemma 3 of the source note](README.md#4-three-lemmas) with $m$, and let $(S'_y)$ be the new family. We show that the set $B$ of all even numbers satisfies the two conditions of Proposition 2 for $(S'_y)$.

*Condition 1.* Let $x\in B$. If the new row $x$ is inactive, its products are minima and its $d$ is $x$. So let it be active. Then it comes from the active row $y=x+m$ with $c_y\ge m$, and $y$ is even. The parameters of the new row are $c_y-m$ and $d_y-m$, which are even because 1 does not occur. For an even $z<d_y-m$ the new product is $y(z+m)-m$. This is even for the same reason. For $z=d_y-m$ the new product is $x$, and for larger $z$ it is $c_y-m$.

*Condition 2.* Let $a\le b$ be in $B$. If $b=0$, the new row 0 has $c=d=0$. If $b\ge1$, some even row $y$ answers $(a+m,b+m)$ in the old family, because 2 does not occur. By Lemma 3 the new row $y-m$ answers $(a,b)$, and $y-m$ is even.

So ID holds by Proposition 2, a contradiction. $\square$

The corollary holds for every family. It is of interest for a family that satisfies ID$_A$ with the even numbers as $A$. All requests in 2 are then answered by some row. So if 1 does not occur from some $m$ on, infinitely many of the requests in 2 have odd answers only.

The family of Theorem 1 has a similar feature: its answers to requests $(a,b)$ with $a<b$ never lie in $A$. For each member of $A$ is a row that was added by a step $C$. This row is inactive, and an inactive row answers no request with $a<b$.

## 5. Closed systems of intervals

An odd number $p$ is not served as a first moved number. But its neighbor $p-1$ is. A row that first moves $p-1$ also moves $p$. So it does the work of a row that first moves $p$, if $p-1$ plays no role. The next proposition makes this precise. The pair $(\kappa,p)$ stands for the interval $[\kappa,p]$.

Let $(S_y)$ be a family. An **interval system** is a set $B$ of pairs $P=(\kappa_P,p)$ with $\kappa_P\le p$ such that:

1. The intervals $[\kappa_P,p]$ for $P\in B$ are pairwise disjoint. So $B$ is linearly ordered by position, and we write $P<Q$.
2. If $P\in B$ and row $p$ is active, then there are $\Gamma\le\Delta<P$ in $B$ with $c_p=\kappa_\Gamma$ and $d_p\in[\kappa_\Delta,\delta]$. Here $\delta$ is the second entry of $\Delta$. By 1 these are unique. We write $\Gamma_P$, $\Delta_P$.
3. If $P\in B$, row $p$ is active, $Q=(\kappa_Q,q)\in B$ and $Q<\Delta_P$, then $P\cdot Q:=(p\kappa_Q,\,pq)\in B$.

Note that in 3 we have $\kappa_Q\le q<\kappa_{\Delta_P}\le d_p$, so both products are proper entries.

**Proposition 3 (checked by a second reader).** RCA₀ proves the following. Let $B$ be an infinite interval system of a family. Suppose that for all $\Gamma\le\Delta$ in $B$, where $\Delta$ is not the least member of $B$, at least one of the following holds.

- There is $P\in B$ with row $p$ active, $\Gamma_P=\Gamma$, $\Delta_P=\Delta$, and $P\cdot\Gamma>\Delta$ if $\Gamma<\Delta$.
- $\Gamma=\Delta$, and the row whose number is the second entry of $\Gamma$ is inactive.

Then ID holds.

With intervals of length one this contains Proposition 2: take the pairs $(b,b)$ for $b$ in the closed set.

*Proof.* Define a product on $B$. If row $p$ is inactive, $P\circ Q=\min(P,Q)$. If row $p$ is active, then
$$P\circ Q=P\cdot Q\ \ (Q<\Delta_P),\qquad P\circ\Delta_P=P,\qquad P\circ Q=\Gamma_P\ \ (Q>\Delta_P).$$
Let $\pi(P)$ be the number of members of $B$ below $P$. Put $S'_{\pi(P)}=\{\pi(P\cdot Q):Q<\Delta_P\}$ if row $p$ is active, and $S'_{\pi(P)}=[0,\pi(P))$ if not.

*The parameters.* Let row $p$ be active. For $Q<\Delta_P$ we have $pq<p$. So $P\cdot Q\ne P$, and $P\cdot Q<P$ because the intervals are disjoint. If $Q<Q'<\Delta_P$ then $q<\kappa_{Q'}$, so $pq<p\kappa_{Q'}$ and $P\cdot Q<P\cdot Q'$. Hence $S'_{\pi(P)}$ is a subset of $[0,\pi(P))$ with $\pi(\Delta_P)$ members, and $P\cdot{}$ lists it in increasing order. If $Q<\Gamma_P$ then $q<\kappa_{\Gamma_P}=c_p$, so $P\cdot Q=Q$. If $\Gamma_P<\Delta_P$, then row $p$ moves the second entry of $\Gamma_P$ up, because this entry is at least $c_p$ and below $d_p$. So $P\cdot\Gamma_P>\Gamma_P$. In every case $\pi(\Gamma_P)$ is the least number outside $S'_{\pi(P)}$. So entry number $\pi(Q)$ of the new row $\pi(P)$ is $\pi(P\circ Q)$ for all $Q\in B$. For inactive $p$ this is clear.

*The row law.* Let row $p$ be active and $Q,R<\Delta_P$. We show $P\cdot(Q\circ R)=(P\cdot Q)\circ(P\cdot R)$. Note that $Q\circ R\le Q<\Delta_P$.

If row $q$ is inactive, so is row $pq$. Both products $\circ$ are minima, and $P\cdot{}$ is increasing.

Let row $q$ be active. Then $h=pq$ is active, with $c_h=p(c_q)=p\kappa_{\Gamma_Q}$ and $d_h=p(d_q)$. Since $\Gamma_Q\le\Delta_Q<Q<\Delta_P$, the pairs $P\cdot\Gamma_Q$ and $P\cdot\Delta_Q$ are in $B$. The number $c_h$ is the first entry of $P\cdot\Gamma_Q$, and $d_h$ lies in the interval of $P\cdot\Delta_Q$. So $\Gamma_{P\cdot Q}=P\cdot\Gamma_Q$ and $\Delta_{P\cdot Q}=P\cdot\Delta_Q$. There are three cases.

- $R<\Delta_Q$. Then $P\cdot R<P\cdot\Delta_Q$. Put $r$ for the second entry of $R$. The two entries of $P\cdot(Q\cdot R)$ are $p(q\kappa_R)=(pq)(p\kappa_R)$ and $p(qr)=(pq)(pr)$, by the row law of the family. These are the entries of $(P\cdot Q)\cdot(P\cdot R)$.
- $R=\Delta_Q$. Both sides are $P\cdot Q$.
- $R>\Delta_Q$. Then $P\cdot R>P\cdot\Delta_Q$, and both sides are $P\cdot\Gamma_Q$.

*The supply.* Let $\Gamma\le\Delta$ with $\pi(\Delta)\ge1$. So $\Delta$ is not the least member. If the second case of the assumption holds, the new row $\pi(\Delta)$ is $[0,\pi(\Delta))$ and answers $(\pi(\Delta),\pi(\Delta))$. Otherwise take $P$ from the first case. The new row $\pi(P)$ has $\pi(\Delta)$ members. It fixes the numbers below $\pi(\Gamma)$. If $\Gamma<\Delta$, it sends the others beyond $\pi(\Delta)$. So it answers $(\pi(\Gamma),\pi(\Delta))$. $\square$

Here only the first entries $\kappa_P$ have to be first moved numbers of answers. If each $\kappa_P$ is even, this asks for nothing that ID for the even numbers forbids. The ends $d_p$ of the domains may lie anywhere in the interval of $\Delta$.

## 6. Odd first moved numbers that occur at all

Call a row $u$ **good** if $c_u<d_u$ and $u(c_u)>d_u$. An answer to $(a,b)$ with $a<b$ is good. If $u$ is good and $u<d_y$, then $yu$ is good, because $(yu)(c_{yu})=y(u(c_u))>y(d_u)=d_{yu}$. Its first moved number is $y(c_u)$.

**Proposition 4 (checked by a second reader).** RCA₀ proves the following. Let a family answer all requests $(a,b)$ with $a\in A$, $a<b$. Let $u$ be a good row and $v=c_u$, and suppose that $A$ has a member $a'$ with $v<a'\le d_u$. Then for each $D$ there is a good row $h$ with $c_h=v$ and $d_h>D$. If $A$ is the set of even numbers and $v$ is odd, such an $a'$ always exists.

*Proof.* Choose $D'>\max(D,u)$, and let $w$ answer $(a',D')$. Here $a'\le d_u<u<D'$. So $w$ fixes all numbers below $a'$, and $w(a')>D'$. Since $u<D'=d_w$, the product $h=wu$ is a proper entry. Then $c_h=w(v)=v$ and $d_h=w(d_u)\ge w(a')>D'>D$. Also $h(v)=h(wv)=w(uv)>w(d_u)=d_h$. For the last claim take $a'=v+1$. Since $v<d_u$, we have $v+1\le d_u$. $\square$

So for an odd number $v$ there are two possibilities. Either no good row moves $v$ first, or good rows that move $v$ first have arbitrarily large domain. In the second case it is the exact size of the domain that is missing.

## 7. An attempt to get ID from the even numbers, and where it breaks

This section is a sketch and not a proof.

**The plan.** Let a family for the even numbers be given. Build an infinite interval system $B$ as in Proposition 3, as a union of finite ones. At each stage a finite system $B$ and $\Gamma\le\Delta$ in it are given. Look for a row $y$ with $c_y=\kappa_\Gamma$, with $d_y$ in the interval of $\Delta$, and with $y(\kappa_\Gamma)$ larger than everything in $B$. Add a pair for $y$ and close under the products of condition 3. The closure is finite, because each product $pq$ is smaller than $p$.

**What seems to work.** The first entries of new pairs are images $y(\kappa)$, which may be odd. But if the pair contains a good row $u$ with $c_u=\kappa$, its image contains the good row $yu$ with first moved number $y(\kappa)$. Then Proposition 4 supplies good rows with this first moved number and large domain. One can also stretch intervals. Let an interval in the new part be given that has at least three numbers, or two numbers and an odd first entry. Then there is an even number $a'$ inside it, above its first entry. (The interval $[4,5]$ has none.) Replace $y$ by $wy$, where $w$ answers $(a',D)$ for a large $D$. Everything below $a'$ stays, and the second entry of the interval goes beyond $D$. So an interval can be made to contain domain ends for each first moved number that is needed. This would take care of the missing exact sizes. Only the fact that every two consecutive numbers contain an even one is used. If any $g$ consecutive numbers from some point on contain a member of $A$, one asks for intervals with at least $g+1$ numbers. So the plan would apply to every set $A$ with bounded gaps.

**Where it breaks.** Condition 1 has to hold for the closure: the intervals must be disjoint. Write $\Gamma=(\kappa,\gamma)$. Let $X,X'\in B$ with first moved pairs below $\Gamma$, and suppose
$$X\cdot\Gamma=X'\cdot\Gamma,\qquad\text{but rows }x\text{ and }x'\text{ differ at some number below }\kappa.$$
Let $Y$ be the new pair. Then for $Z,Z'\in B$ with $Z,Z'\ge\Gamma$ the closure can contain $(Y\cdot X)\cdot Z$ and $(Y\cdot X')\cdot Z'$. The numbers $(yx)z$ and $(yx')z'$ lie in the same gap, above everything that $y$ and $yx$ do to numbers below $\kappa$, and below $y(x\gamma)$. The row law says nothing about their order. The numbers $z,z'$ lie below $y(\kappa)$ and are not in the range of row $y$. So the law for $y$ does not apply to them. Hence two such intervals may overlap without being equal. Stretching does not help, since $w$ preserves the order of the four end points.

There is no conflict if $x'=sx$ for a row $s$ whose first moved number is above $x\gamma$. Here is the computation, with the conditions that it needs: $x<d_s$, $\gamma\le d_x$, and $s,x<d_y$. Let $z<y\gamma$. By the row law $yx'=(ys)(yx)$. The first moved number of $ys$ is $y(c_s)>y(x\gamma)=(yx)(y\gamma)$. Since $y\gamma\le y(d_x)=d_{yx}$, row $yx$ is strictly increasing up to $y\gamma$. So $z\le(yx)z<(yx)(y\gamma)$, and $ys$ fixes both $z$ and $(yx)z$. Also $yx<y(d_s)=d_{ys}$. Hence
$$(yx')z=\bigl((ys)(yx)\bigr)\bigl((ys)z\bigr)=(ys)\bigl((yx)z\bigr)=(yx)z.$$
Such a row $s$ also forces $x$ and $x'$ to agree below $\kappa$. For let $v<\kappa$. Then $v$ and $xv$ are below $x\gamma$, so $s$ fixes both, and $x'v=(sx)(sv)=s(xv)=xv$. So rows as in the bad case displayed above are never connected in this way. The computation shows that the bad case is absent wherever connecting rows exist. It does not repair a bad case that is there. So it would be enough to know that two rows of $B$ that agree at $\Gamma$ are always connected by such equations. In the formal construction of the earlier note the corresponding fact comes from the codes. In an arbitrary family I see no reason for it. I tried to carry it along as an induction hypothesis about pairs of rows. The case that I could not do is the comparison of two products $VW$ and $V'W'$ where $V$ and $V'$ agree up to the first number that $W$ or $W'$ moves and differ later.

**The smallest open sub-question I see.** Can the rows $y$ in the plan be chosen such that, in every finite system that arises, $X\cdot\Gamma=X'\cdot\Gamma$ implies that $x$ and $x'$ agree below $\kappa_\Gamma$, and the same for the rows $sx$ and $sx'$ for every $s$ in the system? If this leads to disjoint intervals, then ID follows from ID$_A$ for every $A$ with bounded gaps. If it fails in some family for the even numbers, that family would be the place to look for a weaker construction.

## 8. What is known now

| first moved numbers $A$ | what is known |
|---|---|
| finite | free (Theorem 1 of the earlier note, checked by a second reader, the same model as the writer) |
| the complement contains $[t,t+\psi(t))$ for infinitely many $t$ | ID$_A$ holds, provably in RCA₀ (Theorem 1 here, checked by a second reader, the same model as the writer) |
| bounded gaps and infinite complement, for example the even numbers | open. For the even numbers the strength is that of the odd numbers (Proposition 1, checked by a second reader, the same model as the writer) |
| all numbers from $m$ on | equivalent to ID over RCA₀ (Theorem 2 of the source note, checked by a second reader, the same model as the writer) |

## 9. Checks by computer

[check_even_first_moved.py](check_even_first_moved.py) has two parts. It ran for about six seconds on 2027-01-01 and printed "all checks passed".

**Part 1** tests Propositions 2 to 4 on finite tables. It lists all 2,647 tables through 5 and makes 150 random tables through 8. In each table it runs through all systems of disjoint intervals and keeps those that satisfy conditions 2 and 3 of section 5. Then it builds the collapsed table and tests the row law and the two parameters. It found 223,612 interval systems. Of these, 114,825 have an interval with more than one number and an active row, and 4,663 have a row that moves an active row. These tables contain no suitable pair $w,u$ for Proposition 4. So the table through 12 from the example in section 5 of the source note was added. It has one such pair, $w=12$ and $u=3$, with product 11.

**Part 2** was added after the two reports.

- *Larger tables.* The program of the earlier note makes 156 tables with up to 243 rows. They contain 146 pairs $w,u$ as in Proposition 4, and the computation of its proof is right for all of them. In 67,727 random cases the displayed equation of section 7 holds under the conditions given there. In 11,586 of these the rows $yx'$ and $yx$ are different.
- *The rule of Theorem 1.* The function $\psi$ is too large to compute. So the number of rows that the step really adds is used in place of $\psi(t)$. The sets $A$ are the multiples of $k$ for $5\le k\le11$, and the numbers with remainder below 4 modulo 40. Seven lists were carried through for 40 steps, and one stopped early because its calls were nested too deeply. All members of $A$ below the length were inactive rows. The 47 treated requests $(a,b)$ with $a<b$ got right answers, and the row law held in the seven finished tables.
- *The corollary of Proposition 2.* In the small tables of part 1 the deletion and the collapse in its proof gave a table with the row law whenever no fault of kind 1 occurred. This was tested in 967 cases with an active row.

The supply conditions cannot be tested in a finite table. All these are checks of examples and not a proof.

## 10. What is not shown

- Whether ID for the even numbers is free, equivalent to ID, or in between. No lower bound for it is shown.
- Whether all sets with bounded gaps and infinite complement have the same strength. Proposition 1 compares only translates.
- Anything about sets whose complement has long intervals, but not as long as $\psi$ asks. The function $\psi$ is not estimated, and nothing suggests that it is best possible.
- Whether a family for the even numbers can have an infinite closed set of even numbers. The corollary of Proposition 2 excludes this only where ID fails.
- Whether the first possibility after Proposition 4 can occur, that is, whether a family for the even numbers can have odd numbers that no good row moves first.
- Section 7 is a sketch. In particular the steps under "What seems to work" are not written out as a proof.
- Theorem 1 rests on the construction of the earlier note. That note is checked by a second reader, the same model as the writer, and not by a reader from another vendor.
- Whether any of this is known. Nobody searched the literature.

## 11. Changes after review

Written by Claude (claude-opus-5-6) on 2027-01-01, in a separate job that combined the two reports. It wrote neither the first text of this note nor the reports. Both verdicts are "holds with repairs named". Both readers found no error in the statements and proofs of Theorem 1, its corollary and Propositions 1 to 4. The label in brackets is the report and the number of the finding.

1. **A false conclusion in section 4 and in "In short", withdrawn** (a1, b1). The first text said: if a family for the even numbers is built by a method weaker than ID, then no infinite set of even numbers is closed as in Proposition 2. This does not follow. It goes from "not provable" to "false". Two sentences depended on it, and they are withdrawn as well. One said that images, answers or ends of domains have to be odd again and again. The other said that a weaker construction has to send even numbers to odd places. What is true is now stated for theories and for models where ID fails. The words "again and again" had no argument. They are replaced by the corollary of Proposition 2, which has a proof. No theorem or proposition used the withdrawn sentences.
2. **Stretching in section 7** (b2). The first text asked for intervals of length at least 2. This is not enough for $[4,5]$, which has no even number above its first entry. The sketch now asks for three numbers, or two with an odd first entry, and it says what to ask for other sets with bounded gaps. Nothing that is claimed as proved depended on this.
3. **The computation in section 7** (a5). Its conditions are now stated, and the steps are written out. The text now says that it never applies to the bad case, and only shows that the bad case is absent where connecting rows exist.
4. **The hypothesis of Proposition 3** (b3). It asked for more than the proof uses. It is now weaker, so the proposition is a little stronger, and Proposition 2 is a case of it. The supply part of the proof has one more case.
5. **Facts used in Theorem 1** (a4). The list of facts now says that a step $C$ adds exactly one row. The induction at the end of the proof now includes that the members of $A$ below the length are constants.
6. **Answers in the family of Theorem 1** (a6). The reason why they never lie in $A$ is added.
7. **The row "bounded gaps" in section 8, and section 10** (a3, b5). The sets that contain all numbers from some $m$ on have bounded gaps too, and for them the answer is known. The words "infinite complement" are added.
8. **The status of the earlier note** (a2, b4). It is "checked by a second reader" and no longer a draft.
9. **The program** (b6). The conditions have the numbers of section 5. Part 2 is new.
10. **Proposition 1** (remark in report a). One shift leads from any residue class to any other.
11. **Status.** It stays draft. Items 1 and 4 contain new mathematics that no second reader has read: the corollary of Proposition 2, and the supply part of Proposition 3. A reading of sections 4 and 5, of the computation in section 7 and of the added facts in section 2 is enough to settle this.

## 12. Changes after a further reading

Written by Claude (claude-opus-5-6) on 2027-01-01, by the reader who wrote [report c](../../../reviews/even-first-moved/review-c.md). That reader wrote no earlier part of this note, and read the whole present text before it opened the earlier reports. Theorem 1, its corollary, Propositions 1 to 4 and the corollary of Proposition 2 hold as written. The reader is the same model as the writer and the first two readers.

1. **One sentence in "In short", corrected.** It repeats the corollary of Proposition 2, and it left out one case: an even row whose domain has odd size. So it said more than the corollary proves. The case cannot simply be dropped. In the table with $S_0=S_1=S_3=\varnothing$, $S_2=\{0,1\}$, $S_4=\{2\}$ the even numbers are closed under products, but $d_4=1$, and the collapse of section 4 does not carry products to products. No statement or proof used the sentence.
2. **Status.** The status line, the labels of the seven results and the table in section 8 now say "checked by a second reader". Item 11 of section 11 describes the time before this reading.

No definition, statement or proof was changed. Section 7 was read as a sketch. Its one computation is right. The plan around it is not a proof, and the question about the even numbers stays open.
