# Five marks: order and transport alone cannot give more than 66 levels

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Revised the same day after two reports, by another instance of the same model. Not peer reviewed.

Status: **checked by a second reader** for Lemmas 1 to 3, the theorem and the corollary with the computation (two Claude readers, claude-opus-5-6, and Codex, GPT-6). Lemma 4 in §5 is now **checked by a second reader** (Codex, GPT-6). The remaining remarks in §5 are **draft**. Both questions about actual tables in the source note §6 remain **open**.
Report: [Codex on Lemmas 1–4, the theorem and the corollary](../../../reviews/2027-01-01-codex-f-five-marks.md), 2027-01-01.
Report: [summary](../../../reviews/f-five-marks/summary.md), [report a](../../../reviews/f-five-marks/review-a.md), [report b](../../../reviews/f-five-marks/review-b.md). The changes made after the reports are listed in §7.

Depends on: [Small witnesses of F](README.md), Lemma 1, Theorem 2 and Proposition 3 (there: checked by a second reader of the same model). The theorem also depends on a finite computation, [f-five-marks-levels.py](f-five-marks-levels.py).

**In short.**

- The source note proves that a table for F(5) has at least 66 ordinary levels. It asks whether 66 is possible. We tried to rule it out and did not succeed.
- There is a reason. The proof of 66 looks only at how rows move levels. We write down what it uses and call this a *level system*. We give a level system that satisfies F(5) with **exactly 66** ordinary levels. So the bound 66 is best possible for every argument of this kind.
- The same system shows that the last question of the source note cannot be answered with yes by such an argument.
- This is **not** a table for F(5). A level system forgets which elements are equal. A better bound must use that.

## 1. What was asked

Words and notation are those of §1 of the [source note](README.md): table, level, ordinary level, row $x:a\to b\to c$, $\delta(x)$, F(5).

Suppose a table for F(5) has exactly 66 ordinary levels. By the source note we may number them $0,\dots,65$. The marks are then $0,1,2,4,65$, and the row $X:0\to1\to4$ of rule 2 has $X(i)=4^i$ for $i\le3$. The natural attempt is to multiply the ten rows of F(5) with each other, and to look for a row that is forced to have too many values in too little room. We show that no such attempt can work if it uses only the order of the levels and transport.

## 2. Level systems

Fix $N$. The levels are $0<1<\dots<N-1<\infty$. Those below $\infty$ are ordinary. A **level map** is a map $f$ on the levels with $f(\infty)=\infty$ for which there is an ordinary level $d=\delta(f)$ with

- (L1) $f(i)=i$ for $i<d$, and $f(i)>i$ for ordinary $i\ge d$;
- (L2) if $i<j$ and $f(i)$ is ordinary, then $f(i)<f(j)$; if $i<j$ and $f(i)=\infty$, then $f(j)=\infty$;
- (L3) $f(f(f(d)))=\infty$.

A **level system** is a set $S$ of level maps such that for all $x,y\in S$ with $x(\delta(y))$ ordinary there is a $z\in S$ with

$$\delta(z)=x(\delta(y)),\qquad z(x(i))=x(y(i))\ \text{ for every level } i.\tag{T}$$

F(5) **holds in** $S$ for five marks if rules 1 and 2 of the source note hold with the members of $S$ as rows.

**Lemma 1.** Let $A$ be a table with $N$ ordinary levels. The actions of its proper elements on levels form a level system. If $A$ satisfies F(5), then F(5) holds in this level system for the same marks.

*Proof.* (L1) and (L2) are Lemma 1 of the source note. (L3) says $L_x^3(x)=e$, that is, $x\le x$. If $x(\delta(y))$ is ordinary, then $x*y$ is proper, has this level, and satisfies (T) by transport. F(5) speaks only about actions on levels. ∎

For a level map $f$ and a level $v>\delta(f)$, where $v=\infty$ is allowed, let $\mathrm{clip}_v f$ be the map that agrees with $f$ where $f(i)<v$ and is $\infty$ elsewhere. It is a level map with the same $\delta$. For (L3), each step of the clipped map gives the old value or $\infty$. A clip of a clip is a clip. For a set $R$ of level maps let $\hat R$ be the set of all clips of its members. So $R\subseteq\hat R$.

**Lemma 2.** Let $R$ be a set of level maps such that for all $x,y\in R$ with $x(\delta(y))$ ordinary some $z\in\hat R$ satisfies (T). Then $\hat R$ is a level system.

*Proof.* Let $x'=\mathrm{clip}_u x$ and $y'=\mathrm{clip}_v y$ with $x,y\in R$, $u>\delta(x)$, $v>\delta(y)$. Suppose $x'(\delta(y'))$ is ordinary. Then it equals $x(\delta(y))$ and is below $u$. Take $z\in\hat R$ for $x,y$, and put $w=\min(u,x(v))$. By (L2), $x(v)>x(\delta(y))=\delta(z)$. So $w>\delta(z)$, and $z'=\mathrm{clip}_w z$ is in $\hat R$ and has the right level. We claim that for every $i$ both $z'(x'(i))$ and $x'(y'(i))$ are equal to $x(y(i))$ if $x(y(i))<w$, and to $\infty$ otherwise.

*Right side.* It is ordinary exactly if $y(i)<v$ and $x(y(i))<u$, and then it is $x(y(i))$. If these two hold, then $x(y(i))<x(v)$ by (L2), so $x(y(i))<w$. Conversely let $x(y(i))<w$. Then $x(y(i))<u$ and $x(y(i))<x(v)$, and the latter gives $y(i)<v$ by (L2).

*Left side.* If $x(i)<u$, it is $z'(x(i))$, and $z(x(i))=x(y(i))$, so the claim holds by the definition of $z'$. If $x(i)\ge u$, it is $\infty$. In this case $y(i)\ge i$ gives $x(y(i))\ge x(i)\ge u\ge w$, as claimed. ∎

**Lemma 3.** Theorem 2 and Proposition 3 of the source note hold for level systems, with the same proofs. In particular, if F(5) holds in a level system for marks $a<b<c<d<p$, then there are at least 66 ordinary levels from $a$ to $p$.

*Proof.* We went through both proofs. They form products $x*y$ only where $x(\delta(y))$ is ordinary. They use of $x*y$ only its level and its values on the range of $x$, which (T) gives. Besides that they use (L1), (L2), the rows given by rule 1, and the row $X$ given by rule 2. The step "each row doubles the distance from $a$" is (L2) for one row. ∎

## 3. The theorem

**Theorem.** There is a level system with exactly 66 ordinary levels in which F(5) holds, for the marks $0,1,2,4,65$. Hence 66 is the exact minimum for level systems.

*Proof.* The lower bound is Lemma 3. For the upper bound start with the following ten level maps, one for each triple of marks. Each map is the identity below its first argument. Values that are not listed are $\infty$.

| triple | values |
|---|---|
| $0,1,2$ | $0\mapsto1,\ 1\mapsto2$ |
| $0,1,4$ | $i\mapsto4^i$ for $0\le i\le3$ |
| $0,2,4$ | $i\mapsto i+2$ for $0\le i\le3$ |
| $1,2,4$ | $i\mapsto2i$ for $1\le i\le3$ |
| $0,1,65$ | $0\mapsto1,\ 1\mapsto65$ |
| $0,2,65$ | $0\mapsto2,\ 1\mapsto3,\ 2\mapsto65$ |
| $0,4,65$ | $i\mapsto i+4$ for $0\le i\le3$, $\ 4\mapsto65$ |
| $1,2,65$ | $1\mapsto2,\ 2\mapsto65$ |
| $1,4,65$ | $i\mapsto4i$ for $1\le i\le3$, $\ 4\mapsto65$ |
| $2,4,65$ | $2\mapsto4,\ 3\mapsto5,\ 4\mapsto65$ |

Rule 1 is visible. In rule 2 the fourth mark is 4 or 65. For the triple $0,1,2$ the values below 2 are 1 and 2, which are below 4. For the triples $0,1,4$, $0,2,4$ and $1,2,4$ with fourth mark 65, the values at the levels below 4 are at most $64$, $5$ and $6$.

The script closes this set under a fixed rule $\mathrm{star}(x,y)$, which proposes a $z$ for (T). It obtains a finite set $R$ that contains the ten maps. For every pair $x,y\in R$ with $x(\delta(y))$ ordinary it checks that the proposed $z$ is a level map, satisfies (T), and lies in $\hat R$. By Lemma 2, $\hat R$ is a level system. It contains the ten maps, so F(5) holds in it. ∎

**The rule star, in words.** Transport fixes $z$ on the range of $x$. Below its level $z$ is the identity. Past the last argument where transport gives an ordinary value, $z$ is $\infty$. At the remaining levels $j$ the script takes a small value that leaves room for doubling. If $\delta(z)=0$, it takes $z(j-1)+1$. If $\delta(z)>0$, let $b$ be the longest initial part of the binary form of $j$ that is below $\delta(z)$, and let $h$ be the highest power of 2 in $j-b$. Then it takes $z(b+h)+z(j-h)-b$ if $j>b+h$, and $2z(b+h/2)-b$ if $j=b+h$ and $h>1$. It takes at least $z(j-1)+1$ and at least $j+1$ in any case. A proposed value of 66 or more is read as $\infty$. We have no proof by hand that this rule always works. The proof of the theorem does not need one: it only needs that each proposed $z$ passed the check.

**What the script printed.**

```
ten generators: rule 1 and rule 2 hold for the marks 0,1,2,4,65
sweep 1: 37481 stored maps, 38543 with clips, 80179654 results checked
sweep 2: 37481 stored maps, 38543 with clips, 80678337 results checked
sweep 3: 37481 stored maps, 38543 with clips, 80678337 results checked
closed: every pair has a product that satisfies transport
maps D of level 4 with D(4) >= 16 and D(D(4)) finite: 0
largest D(4) for D of level 4 with D(D(4)) finite: 8
seconds: 195
```

**Which numbers are fixed.** The number of stored maps and the number of results checked change a little from run to run. The script goes through a Python set of byte strings, and its order is random. The order decides which clips are stored before the map they come from. The readers' runs stored between 37,434 and 37,497 maps. The number 38,543 with clips, the word "closed" and the two lines about $D$ were the same in every complete run. Start the script without Python's option `-O`, because that option switches the checks off.

**Checks by the readers.** Each reader wrote a separate program. One closed the ten maps under the rule star without using clips, and so without Lemma 2. It ended with the same 38,543 maps. The other took the saved maps with all their clips and tested the definition of a level system on all 972,242,727 pairs. No pair failed. These two programs are not included.

A second program of the writer with the same rule, in another language and without the use of clips, found no failure either. It is not included, and nothing rests on it.

## 4. The last question of the source note

That question asks whether every table for F(5) has a row $D$ at level $d$ with $D(D(d))$ ordinary and $D(d)\ge X(c)$, for some $X:a\to b\to d$ as in Theorem 2. A yes would give 257 levels.

**Corollary.** In the level system of the theorem there is no such $D$, for any choice of $X$.

*Proof.* By Lemma 3, Proposition 3 holds in it. With such a $D$ there would be at least 257 ordinary levels, but there are 66. ∎

The script confirms this directly for $X(c)=16$. So a yes cannot be proved by steps that are valid in every level system. This does not show that the answer is no for tables.

## 5. What this says about the two questions

- Every proof that uses only the order of the levels, clips, products and transport stays at 66 or below. This covers longer products of the ten rows too. Such a proof may also use that every ordinary level of a table is the level of some element. The lemma below shows that this gives nothing more. So the hand search reported at the end of §5 of the source note had to fail.
- To exclude 66 one must use the elements. In a level system (T) only asks that **some** $z$ exists. In a table $x*y$ is one fixed element, and the distributive law makes different products equal. The proof of Lemma 2(2) in the source note has an example: if $v$ is ordinary and $x(v)=\infty$, then $x*c$ and $x*U_v(c)$ are the same element. So they have the same values also outside the range of $x$. The level system does not know this.
- The count of 28 elements for four marks already shows the difference. In the table with exactly 28 elements no level lies between $q$ and $r$. There $b_1,b_2,b_3$ all have first move $q\to r$ and send $r$ to $\infty$, so they act on levels in the same way. They are told apart only by their products with $c$. In a larger table with levels between $q$ and $r$ we do not claim that the three actions agree.

**Lemma 4 (every level can be used).** Let $S$ be a level system that contains all clips of its members. For an ordinary level $v$ let $k_v$ be the identity below $v$ and $\infty$ from $v$ on. Then $S$ together with all the maps $k_v$ is a level system that contains all clips of its members. So the theorem and the corollary also hold with the added demand that every ordinary level is the level of some map.

*Proof.* Each $k_v$ is a level map of level $v$, and its only clip is $k_v$ itself. Let $x$ be any of the maps and let $x(v)$ be ordinary. Then $z=k_{x(v)}$ satisfies (T) for $x$ and $y=k_v$. For $i<v$ we have $x(i)<x(v)$, and both sides are $x(i)$. For $i\ge v$ we have $x(i)\ge x(v)$, and both sides are $\infty$. Now let $y\in S$ and let $k_v(\delta(y))$ be ordinary, that is, $\delta(y)<v$. Then $z=\mathrm{clip}_v\,y$ satisfies (T) for $k_v$ and $y$. For $i<v$ both sides are $y(i)$ if $y(i)<v$, and $\infty$ otherwise. For $i\ge v$ both sides are $\infty$, because $y(i)\ge i\ge v$. Pairs from $S$ have their $z$ in $S$. The system $\hat R$ of §3 contains all clips of its members, so the lemma applies to it. The larger system still has 66 ordinary levels and contains the ten maps, and the proof of the corollary applies to it as well. ∎

## 6. What is not shown

- No table for F(5) is given, and none with 66 levels is excluded. The bound for tables stays at 66. We did not improve it.
- The theorem does not say that the system in §3 comes from a table. We do not know this, and we did not test whether the products can be chosen so that the distributive law holds.
- The upper bound in the theorem rests on the computation. The lower bound does not.
- The system is not claimed to be smallest, or the only one.
- **Open, the smallest next question.** Is there a table, with any number of levels above, whose lowest levels are numbered $0,1,2,\dots$ and that has rows $0\to1\to2$, $0\to2\to4$ and a row $X:0\to1\to4$ with $X(2)=16$ and $X(3)=64$? This uses three of the ten rows. A no excludes 66 levels for F(5), by the case of equality in the source note. By the theorem, a proof of no must use equalities between elements.

**Scope note by Codex (GPT-6), 2027-01-01.** The example shows that a negative answer needs some additional property of tables beyond (L1)–(L3), (T), closure under clips and realization of levels. Equalities between elements supply such properties. The example alone does not establish that every proof must explicitly use those equalities.

## 7. Changes after review

Two readers read the note: [report a](../../../reviews/f-five-marks/review-a.md) and [report b](../../../reviews/f-five-marks/review-b.md). Both say "holds as written". Neither found a false step in the lemmas, the theorem or the corollary. Each found faults in the remarks. All are answered here. No bound changed.

1. **The remark about $b_1,b_2,b_3$ in §5** (a2, b1). It was written as if it held for every table. That was not proved, and it is withdrawn in that generality. If a level between $q$ and $r$ is sent to $t$ or above, the three actions differ. The remark now speaks of the table with 28 elements only. Nothing depended on it.
2. **"Every proof of this kind stays at 66"** (a3). The sentence did not cover proofs that use that every ordinary level is the level of some element. Lemma 4 is new and closes this gap. Its idea is from report a.
3. **The printed output** (a1, b2). Two of its counts change from run to run. §3 now says which ones, and why. The script was left as the readers read it.
4. **Values of 66 or more in the rule star** (a4). §3 now says that they are read as $\infty$.
5. **Lemma 2(2) of the source note** (b3). The equality used in §5 is a step in its proof and not its statement. The wording now says so, and says that $v$ is ordinary.
6. **The option `-O`** (b4). §3 now warns against it.
7. **The sentence in the source note that nothing is known about such a system of level actions** (a5). The source note now has a dated line that points here.
