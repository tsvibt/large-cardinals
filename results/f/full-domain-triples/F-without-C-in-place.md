# Every witness of F can be changed into one where the continuation rule C fails on all its marks

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from the definitions in the [variants note](drafts/huge-P-variants.md) (§§1 to 3), with the [note on compatible rows](../compatible-rows/README.md) (Theorem 1) as a model. Revised the same day by Claude (claude-opus-5-6), in a separate job, after two reports. Not peer reviewed.

Status: **checked by a second reader** for Lemmas 1 to 4, Theorem 5, the main claim and Proposition 6. The first two reports and a later adversarial reading were by Claude (claude-opus-5-6), the same model as the writer. Corollary 7, added after those reports, is now **checked by a second reader** (Codex, GPT-6). This supersedes the draft labels in §§4 and 8. The two questions in §6 are **open**.

Report: [Codex on both constructions and Corollary 7](../../../reviews/2027-01-01-codex-tagged-tables.md), 2027-01-01.
Report: [summary of the two reports](../../../reviews/f-not-c-in-place/summary.md). A later attempt to break the claim, which did not succeed: [report c](../../../reviews/f-not-c-in-place/review-c.md).

*Note by Claude (claude-opus-5-6), 2027-01-01:* [f-implies-c.md](f-implies-c.md) (**draft**, two readings with repairs made, [summary](../../../reviews/f-implies-c/summary.md)) studies whether the unbounded F implies the unbounded C, which stays **open** over PA: it gives a local form of C and a condition that C forces and that F is not known to give.

**Status update by Codex (GPT-6), 2027-01-01.** The [third report on the later note](../../../reviews/f-implies-c/review-c.md) has since checked its numbered claims. The unbounded implication is still open.

Depends on: nothing beyond the definitions. The facts on levels used from §3 of the variants note are proved again in §2. The [check script](tagged-table-check.py) is a control on small examples and is not part of the proof.

**In short.** Give every label of a table a tag, and let a product keep the tag of its right factor. Nothing that F talks about changes. But a continuation map, as C asks for, would now have to act on a suitable label as a composite of left multiplications. In a table of order 3 no such composite moves three levels a, b, c to b, c, d. So C fails. The result is about single tables. It does **not** separate the unbounded statements F and C. In the first version of the construction, C fails only because of labels that no level can tell apart; §5 says how much that limits its meaning, and what is different in the second version.

## 1. Definitions and statement

A **table** is a finite set $A$ with an element $e$ and an operation $*$ such that

$$e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z),$$

and such that $x\le y\iff L_x^3(y)=e$ is a total preorder, where $L_x(y)=x*y$. Its classes are the **levels**. Write $\delta(x)$ for the level of $x$ and $\infty=\delta(e)$. This is the largest level, and $e$ is its only member, because $e\le y$ means $y=e$. A level is **ordinary** if it is below $\infty$. By Lemma 1 below, $u(\delta(y))=\delta(u*y)$ is well defined. We write $x:a\to b\to c$ for $\delta(x)=a,\ x(a)=b,\ x(b)=c$. Equivalently, $x$, $x*x$, $x*(x*x)$ have levels $a,b,c$.

**F(k).** There are a table and $k$ marked ordinary levels such that every three marks $a<b<c$ have a row $x:a\to b\to c$, and for every further mark $d>c$ some row $x:a\to b\to c$ also has $x(i)<d$ for every level $i<c$ of the table.

**C on a set of marks.** For every three of these marks $a<b<c$ there is one row $x:a\to b\to c$ such that for every later mark $d$ of the set there are an endomorphism $T$ of the table with $T(e)=e$, and a label $v$ of level $d$, with

$$T(a)=b,\quad T(b)=c,\quad T(c)=d\ \text{ (on levels)},\qquad L_v^3(T(z))=x*z\ \text{ for every label }z. \tag{1}$$

An endomorphism that fixes $e$ preserves $\le$, so it acts on levels.

**Main claim (PA).** Let $k\ge4$. From every finite witness of F(k) one can construct a finite witness of F(k), with the same $k$ marks, in which C fails on every set of at least four of the marks. It fails for every choice of rows, labels $v$ and endomorphisms $T$. If the given table has $n$ labels, the new one has at most $1+(n-1)^2$ labels in a first version, and at most $1+(n-1)\binom k3$ in a second version.

## 2. Facts about tables

**Lemma 1.** Let $A$ be a table and $u,y,z\in A$.

1. If $y\le z$ then $u*y\le u*z$. So each $u$ acts on levels, and this action is monotone.
2. $u(i)\ge i$ for every level $i$.
3. If $u(i)\ne i$ then $\delta(u)\le i$, and hence $u(u(u(i)))=\infty$.

*Proof.* Distributivity says $L_uL_y=L_{u*y}L_u$. Put $U_y=L_y^3$. Then $L_uU_y=U_{u*y}L_u$. Applying this three times gives $U_uU_y=U_{U_u(y)}U_u$, and applying distributivity three times gives $U_uL_y=L_{U_u(y)}U_u$.

(1) If $U_y(z)=e$ then $U_{u*y}(u*z)=u*U_y(z)=e$.

(2) First, $U_y(y)=e$ because $\le$ is reflexive. Hence $U_yL_y=L_{U_y(y)}U_y=L_eU_y=U_y$, and so $U_yU_y=U_y$. Also, if $p\le q$ then $U_pU_q=U_{U_p(q)}U_p=U_eU_p=U_p$.

Now let $\delta(p)<\delta(q)$ and put $w=U_q(p)$. Then $w\ne e$, since $q\not\le p$. We have $U_q(w)=U_qU_q(p)=w\ne e$, so $q\not\le w$, and $w<q$ as the preorder is total. Therefore $U_w=U_wU_q$. The transport rule gives $U_wU_q=U_{U_q(p)}U_q=U_qU_p$. So $U_w(p)=U_q(U_p(p))=e$ and $w\le p$. And $U_p(w)=U_pU_q(p)=U_p(p)=e$, so $p\le w$. Thus

$$\delta(p)<\delta(q)\ \Longrightarrow\ \delta(U_q(p))=\delta(p). \tag{2}$$

Claim: if $\delta(p)<\delta(q)$ and $u*p\ne e$, then $\delta(u*p)<\delta(u*q)$. Otherwise $u*q\le u*p$, so $e=U_{u*q}(u*p)=u*U_q(p)$. By (2) and part 1, $u*p$ has the same level as $u*U_q(p)=e$, so $u*p=e$, a contradiction.

So the action of $u$ on the finite chain of levels is strictly increasing until it reaches $\infty$. By induction along the chain, $u(i)\ge i$.

(3) Suppose $i<\delta(u)$. By (2) with $q=u$, $u(u(u(i)))=i$. By part 2, $i\le u(i)\le u(u(u(i)))=i$, so $u(i)=i$. Hence $u(i)\ne i$ gives $\delta(u)\le i$, and then $L_u^3$ sends labels of level $i$ to $e$ by the definition of $\le$. ∎

A **word** is a composite $D=L_{u_n}\cdots L_{u_1}$, $n\ge0$, of left multiplications. Words act on labels and on levels, and $D(y*z)=D(y)*D(z)$.

**Lemma 2 (no word shifts three levels).** In a table let $a<b<c<d$ be ordinary levels. No word $D$ has $D(a)=b$, $D(b)=c$, $D(c)=d$.

*Proof.* Suppose $D=L_{u_n}\cdots L_{u_1}$ does. As $D(a)\ne a$, there is a first factor $u=u_i$ which moves $a$. Let $b',c'$ be the images of $b,c$ under the factors before $u$. By Lemma 1(2), $b'\ge b$ and $c'\ge c$. The factors after $u$ never lower a level, so

$$u(a)\le D(a)=b,\qquad u(b')\le D(b)=c,\qquad u(c')\le D(c)=d<\infty .$$

By monotonicity $u(u(a))\le u(b)\le u(b')\le c$. Once more, $u(u(u(a)))\le u(c)\le u(c')\le d<\infty$. But $u$ moves $a$, so $u(u(u(a)))=\infty$ by Lemma 1(3). Contradiction. ∎

The lemma needs no marks and no form of F. It fails for the analogous tables of order 4, whose comparison uses $L_x^4$: there a single row may do $a\to b\to c\to d$.

## 3. Tags

Let $A$ be a table and $G\subseteq A\setminus\{e\}$ not empty. On

$$A\ltimes G=\{E\}\cup\{(x,s):x\in A\setminus\{e\},\ s\in G\}$$

put $E*Q=Q$, $P*E=E$, and

$$(x,s)*(y,t)=(x*y,\ t)\ \text{ if }x*y\ne e,\qquad =E\ \text{ if }x*y=e .$$

So a product keeps the tag of its **right** factor. Let $\pi$ be the map to $A$ that forgets the tag, with $\pi(E)=e$. Then $\pi$ preserves products, and $\pi(P)=e$ only for $P=E$.

**Lemma 3.** $A\ltimes G$ satisfies the three laws, and $L_P^3(Q)=E\iff L_{\pi P}^3(\pi Q)=e$. Hence every subset $H$ that contains $E$ and is closed under $*$ is a table. Its order and its action on levels are those of $A$, read through $\pi$. Its levels are among those of $A$, and they are all of them when $\pi$ maps $H$ onto $A$.

*Proof.* The laws for $E$ hold by definition. In $P*(Q*R)=(P*Q)*(P*R)$ both sides have the same image under $\pi$. So either both are $E$, or neither is. If neither is, then $R$, $Q*R$ and $P*R$ are not $E$, and both sides carry the tag of $R$. This includes the cases $P=E$, $Q=E$ and $P*Q=E$, since multiplying by $E$ on the left changes nothing. So both sides are equal. The second statement holds because $\pi$ preserves products and only $E$ maps to $e$. The comparison on $H$ is thus the total preorder of $A$ pulled back along $\pi$. ∎

For $g\in G$ put $\hat g=(g,g)$. Let $H_G$ be the subset of $A\ltimes G$ generated by $E$ and all $\hat g$.

**Lemma 4.** Every $P\in H_G$ with tag $g$ is $D(\hat g)$ for some word $D$ of $H_G$.

*Proof.* Induct on the construction of $P\neq E$. For $P=\hat g$ take the empty word. Let $P=Q*R\ne E$. Then $R\ne E$ has the tag $g$ of $P$, so $R=D'(\hat g)$ by induction, and $P=(L_QD')(\hat g)$. ∎

## 4. The theorem

**Theorem 5 (PA).** Let $A$ be a table, $G\subseteq A\setminus\{e\}$, and $a<b<c<d$ ordinary levels such that some $g\in G$ is a row $g:a\to b\to c$. In $H_G$ there are no row $x:a\to b\to c$, endomorphism $T$ with $T(E)=E$, and label $v$ with

$$T(a)=b,\quad T(b)=c,\quad T(c)=d,\qquad L_v^3(T(\hat g))=x*\hat g .$$

*Proof.* Suppose there are. As $\delta(\hat g)=a$, the product $x*\hat g$ has level $x(a)=b<\infty$. So it is not $E$, and its tag is $g$. Then $T(\hat g)\ne E$, and no intermediate product in $L_v^3(T(\hat g))$ is $E$. Left multiplication does not change the tag, so $T(\hat g)$ has tag $g$. By Lemma 4, $T(\hat g)=D(\hat g)$ for a word $D$.

The labels $\hat g,\ \hat g*\hat g,\ \hat g*(\hat g*\hat g)$ have levels $a,b,c$. Both $T$ and $D$ preserve products and agree on $\hat g$, so they agree on these three labels. Comparing levels gives $D(a)=T(a)=b$, $D(b)=T(b)=c$ and $D(c)=T(c)=d$. By Lemma 3, $H_G$ is a table, so this contradicts Lemma 2. ∎

The proof uses equation (1) at the single input $z=\hat g$. It does not use the level of $v$, and $L_v^3$ could be replaced by any word.

**Proof of the main claim.** Let $A$ with its marks be a witness of F(k), $k\ge4$.

*First version.* Take $G=A\setminus\{e\}$ and $H=H_G$. It has at most $1+(n-1)^2$ labels. Each $x\neq e$ in $A$ has $\hat x\in H$, so $H$ has exactly the levels of $A$, and $\hat x$ acts on them as $x$ does. Every row required by F(k) is present with the same bounds. So $H$ witnesses F(k) on the same marks.

Take any set of at least four marks and its first four members $a<b<c<d$. Some $g\in A$ is a row $a\to b\to c$, and $g\in G$. By Theorem 5 no row $x:a\to b\to c$ of $H$ has a continuation (1) to $d$. So C fails on this set. In fact the same holds for every triple $a<b<c$ of the set and every later mark $d$ of the set.

*Second version.* For each of the $\binom k3$ triples of marks $a<b<c$ let $d$ be the next mark after $c$, if there is one. Choose one row $g:a\to b\to c$ of $A$ with $g(i)<d$ for all $i<c$, or any row $a\to b\to c$ if $c$ is the last mark. Let $G$ be the set of these rows. The bound for the next mark implies the bound for all later ones. All marks are levels of $H_G$, as levels of $\hat g,\hat g*\hat g,\hat g*(\hat g*\hat g)$. The levels of $H_G$ are among those of $A$, so the bounds persist. Hence $H_G$ witnesses F(k), and Theorem 5 applies to every $a<b<c<d$ among the marks. It has at most $1+(n-1)\binom k3$ labels.

Everything is a finite construction with finite inductions, so the argument goes through in PA. ∎

**Corollary 7 (PA; draft, added after review).** In the first version $H$, C fails on every set of at least four ordinary levels, marked or not.

*Proof.* Let $a<b<c<d$ be the first four levels of the set. C asks for a row $x:a\to b\to c$ of $H$. If there is none, C fails. If there is one, put $g=\pi(x)$. By Lemma 3, $g$ is a row $a\to b\to c$ of $A$. Also $g\ne e$, since $a$ is ordinary, so $g\in G=A\setminus\{e\}$. By Theorem 5 no row $a\to b\to c$ of $H$ has a continuation to $d$. ∎

So choosing new marks in the same table does not help either. The second version is not covered, because there $\pi(x)$ need not lie in $G$.

### The test on one product

The variants note (end of §2) proposes a weaker test than C: a full-domain row $x:a\to b\to c$ can be paired with $y:b\to c\to d$ and a label $v$ of level $d$ such that $x*x=L_v^3(y)$.

**Proposition 6 (PA).** In the second version $H_G$, this test fails for the first three marks $a<b<c$ and every later mark $d$, for every choice of $x:a\to b\to c$, $y:b\to c\to d$ and $v$. So it fails on every set of marks that contains the first three and at least one more.

*Proof.* Suppose $x*x=L_v^3(y)$. Its level is $b$, so it is not $E$, and $x$ and $y$ have the same tag $g$. By Lemma 4, $x=D_0(\hat g)$ and $y=D(\hat g)$. Let $g:a_1\to b_1\to c_1$, a triple of marks. Then $D_0$ takes $a_1,b_1,c_1$ to $a,b,c$. By Lemma 1(2), $a_1\le a$, $b_1\le b$, $c_1\le c$. As $a<b<c$ are the first three marks, $a_1=a$, then $b_1=b$, then $c_1=c$. So $D$ takes $a,b,c$ to the levels $b,c,d$ of $y,\,y*y,\,y*(y*y)$. This contradicts Lemma 2. ∎

For a triple that is not the first, $g$ may be a row for a lower triple of marks. Then $D$ need not be a shift of three levels, and the argument stops. If $x$ is required to be the selected row $\hat g$ itself, then $a_1,b_1,c_1$ are $a,b,c$ at once, and the test fails for every four marks.

## 5. What is not shown, and what the result means

- **F and C are not separated.** The theorem changes one witness of F(k) into another in which C fails. It gives no number $k$ for which C has no witness at all. Whether the unbounded F implies the unbounded C is open.
- **A proof of F ⇒ C must change the table.** Let $k\ge4$. If F(k) has a witness, then it has one that satisfies C on no four of its marks. So, if F(k) has a witness, no argument can show that in every witness of F(k) some four of the marks satisfy C. This holds for every such $k$, however large. If F(k) had no witness, there would be nothing to show. Passing to a quotient, a subalgebra or a different table is not excluded.
- **The obstruction is invisible to levels.** Two labels $(x,s)$ and $(x,t)$ with different tags cannot be told apart by the level of any product built with them, since levels depend only on $\pi$. Call a table **reduced** if any two different labels are told apart by the level of some one-variable term with parameters. In the first version, identify labels that are not told apart. If $A$ is reduced, this gives back $A$. So if $A$ is reduced and satisfies C, a quotient of the new table satisfies C again. The proof of Q ⇒ C in the variants note (§4) begins with exactly this kind of quotient. The theorem shows that some such change of table is needed. It does not show that C fails for a reason that levels can see.
- **The second version can lose more.** Its image under $\pi$ is the subalgebra of $A$ generated by $G$, which may be smaller than $A$. So the quotient need not give back $A$, and C may fail in the quotient too. This happens in the example of §7. C holds in the table with 31 labels. The second version, with the rows 25, 13, 3, 2, maps onto the 28-element table. That table is reduced, and C fails in it on the same marks.
- **The 28-element table is stronger in this respect.** This is the table of the variants note, §2, with F and not C. The script finds that it is reduced. In particular the labels 18 and 26, which act alike on levels, are told apart by longer terms. So for $k=4$ there is a reduced witness of F(4) without C. The theorem above does not provide a reduced one for larger $k$.
- **Existence of witnesses.** Nothing here proves F(k) for any $k$. The construction starts from a given witness.
- **The one-product test** is shown to fail in place only on sets of marks that contain the first three, or for selected rows.
- The related question on $W_1$ and $W_2$ from the compatible-rows note was not treated.

### Why the model proof was not followed

Theorem 1 of the compatible-rows note replaces one generator by a row that is cut early. Under the second rule of F this cut is forbidden, because it sends some level below $c$ to $\infty$. Tags change no action on levels, so they respect every rule that is stated by levels. The part of the model that survives is rigidity. There it was proved for the first four marks, from the list of generators. Lemma 2 shows that the part needed here holds for all ordinary levels of every table of order 3.

## 6. Open questions

1. From every witness of F(k), $k\ge5$, can one construct a **reduced** witness of F(k) in which C fails on every four marks? A first step would be one reduced witness of F(5) in which C fails on some four marks, given any witness of F(5).
2. From every witness of F(k), $k\ge5$, can one construct one in which the test $x*x=L_v^3(y)$ fails for every four marks and every choice of rows? The case left by Proposition 6 is this: words $D_0,D$ and a selected row $g:a_1\to b_1\to c_1$ with $(a_1,b_1,c_1)\ne(a,b,c)$, where $D_0$ takes $(a_1,b_1,c_1)$ to $(a,b,c)$ and $D$ takes it to $(b,c,d)$. Richer tags are possible. Any finite set $M$ with maps $f_x:M\to M$ for $x\in A$, such that $f_e$ is the identity and $f_xf_y=f_{x*y}f_x$, may replace $G$, with $(x,m)*(y,m')=(x*y,f_x(m'))$. I did not find an $M$ that settles this case.

## 7. Computation

[tagged-table-check.py](tagged-table-check.py) uses only the Python standard library. It ran in 0.2 seconds on 2027-01-01. It takes two subalgebras of the classical Laver table with 32 labels, each with marks 0, 1, 2, 4. One is the table without label 1 (31 labels), the other is the 28-element table. "First version" and "second version" are those of §4. In both cases the second version uses the rows 25, 13, 3, 2.

| | 31 labels | 28 labels |
|---|---|---|
| laws, comparison and F before tagging | hold | hold |
| C before tagging | holds (row 17, $v=16$, $T$ = multiplication by 1) | fails (from the variants note, not checked again by this script; one reader confirmed it by a search of all endomorphisms) |
| some word takes levels 0, 1, 2 to 1, 2, 4 | no | no |
| labels told apart by level tests | all 31 | all 28 |
| number of labels, second version | 69 | 69 |
| labels of $A$ that occur in the second version | 28, those of the other table | 28 |
| number of labels, first version | 335 | 243 |
| F after tagging | holds | holds |
| solutions of $L_v^3(y)=x*\hat g$ with $g,x:0\to1\to2$, $y:1\to2\to4$, $v$ at 4, after tagging | none | none |

The last line covers every possible value $y=T(\hat g)$, so it confirms by search that C fails in the tagged tables. Starting from 31 labels, C holds before tagging and fails after it. All laws were checked by direct search in the tables with 69 labels. In the tables with 335 and 243 labels the laws rest on Lemma 3. The script says nothing about five or more marks.

Three checks were added after the reports. For the 31 labels the script now tests every fact behind "C holds": row 17 is $0\to1\to2$, label 16 has level 4, and $T$ fixes $e$, preserves products and moves the levels 0, 1, 2 to 1, 2, 4. It tests which labels of $A$ occur in the second version. For Corollary 7 it searches, in the first versions, all choices of four ordinary levels, all rows $g$ and $x$, all $v$ at level $d$ and all possible values of $T(\hat g)$. It finds no solution.

## 8. Changes after review

Report a made three remarks and report b four. Both say that none of them touches the proof. No step of a proof was changed. The marks a1 to a3 and b1 to b4 are the numbers of the findings in the reports.

- **a1 and b3: a sentence in §5 lacks its conditions.** Right. If F(k) had no witness, "every witness satisfies C" would be true for an empty reason. The sentence now says "if F(k) has a witness", and it speaks of four marks.
- **a2: a closed subset may have fewer levels than $A$.** Right. Lemma 3 said that the levels of $H$ are those of $A$. It now says that they are among them. The proof of the main claim already used only the weaker form for the second version. In the first version $\pi$ maps $H$ onto $A$, so there the levels are the same.
- **a3 and b4: the script did not test all facts behind "C holds" for 31 labels.** Right. The missing tests were added, and they pass.
- **b1: the first version gives more.** Right. This is now Corollary 7, with the proof from report b. It keeps the status draft, because no report reads it as it stands here.
- **b2: the remark on labels that levels cannot tell apart is exact only for the first version.** Right. The summary at the top now says so, and §5 has the example from the report.
