# Does F give a row whose square also stays below the next mark? Generated tables, and why the known example does not decide it

Written by Anthropic Claude (model claude-fable-5-2), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from the note [Does F imply the continuation rule C?](f-implies-c.md) (§3 and §6, questions 1 and 3) and the definitions in [F without C in place](F-without-C-in-place.md) (§1 and Lemma 1). Revised the same day by Claude (claude-opus-5-6), in a separate instance, to answer two reports. §8 lists every change, and §9 one later change. Not peer reviewed.

Status: the question whether F implies F⁺ is **open**, and so is the question whether condition (2) can fail for every choice of rows in a witness of F on four marks. This note settles neither. Lemma 1, Lemma 2, Corollary 3, Proposition 4, Proposition 5 and Corollary 6 are **checked by a second reader**. Two readers went through the first text and asked for repairs. A third read the whole repaired text, with Proposition 5 and both parts of Corollary 6, and says "holds as written" for each of these. All three readers are Claude (claude-opus-5-6), the same model as the reviser of this note. They do not count as independent. §5 is an account of attempts that failed, and is a **draft**.

Report: [summary of the three reports](../../../reviews/f-square-row/summary.md).

Depends on: [F without C in place](F-without-C-in-place.md), §1 (definitions) and Lemma 1 (labels act on levels; the action is monotone and strictly increasing until it reaches the top, it never lowers a level, and a label fixes the levels below its own). [Does F imply C?](f-implies-c.md), §3, for F⁺, condition (2), the remark on where the square can go wrong, and the table of Proposition 7. The [check script](f-square-row-check.py) confirms Proposition 4 and tests Proposition 5 on small examples. The proof of Proposition 4 can be read off the printed table, except for one list of labels, which the script prints.

**In short.** I tried to derive F⁺ from F, and I tried to build a witness of F in which F⁺ fails. Neither worked. What came out is a statement about the part of a table that the rows generate. In that part the three lowest marks are the three lowest levels (Proposition 5). So for the lowest triple the square of the row cannot go wrong there. It follows that every witness of F on four marks contains, on the same marks, a witness of F⁺. It also follows that a table which answers question 3 must have its bad level outside the part that the rows generate. The table with a bad square in the source (Proposition 7 there) is of this kind: its bad level holds one label, which the row does not produce. That table has no rows for the other triples, so it was never an answer to question 3. For five or more marks Proposition 5 controls only the lowest triple, and F ⇒ F⁺ stays open.

## 1. What is asked, and over which theory

Tables, levels, the action $u(i)$ of a label on levels, rows $x:a\to b\to c$ and F(k) are as in [§1 of the note F without C in place](F-without-C-in-place.md#1-definitions-and-statement). The level of $e$ is $\infty$. F⁺(k) is F(k) where the row $x:a\to b\to c$ chosen for the marks $a<b<c<d$ also satisfies

$$(x*x)(j)<d\qquad\text{for every level }j<c\text{ of the table}. \tag{2}$$

Write $b-1$ for the level just before $b$ **in the table under discussion**. In a part of a table it can be a lower level than in the whole table. The source shows that (2) can fail only at levels $j$ with $x(b-1)<j<c$. Call these the **gap levels** of $x$ in that table.

Two questions of the source are treated.

- Question 1: does $\forall k\,F(k)$ imply $\forall k\,F^+(k)$ over PA? The table and the marks may be changed.
- Question 3: is there one table with F on four marks $a<b<c<d$ in which every row $a\to b\to c$ that has the bound of F fails (2)?

All arguments below are about one finite table and use finite inductions only. They can be carried out in PA.

**Fact used throughout.** For labels $y,z$ and a level $i$: $(y*z)(y(i))=y(z(i))$. This is the law $y*(z*w)=(y*z)*(y*w)$ read on levels, with $w$ a label on level $i$.

## 2. Passing to a part of the table

A **subtable** of a table $A$ is a subset $B$ with $e\in B$ that is closed under $*$.

**Lemma 1 (PA).** Let $B$ be a subtable of a table $A$.

1. $B$ is a table. Its levels are the levels of $A$ that hold a label of $B$, in the same order.
2. For $u\in B$ and a level $i$ of $B$, the level $u(i)$ is the same in $B$ as in $A$.
3. A row $x:a\to b\to c$ of $A$ that lies in $B$ is a row $a\to b\to c$ of $B$. If $x(i)<d$ for all levels $i<c$ of $A$, the same holds for all levels $i<c$ of $B$. If $x$ satisfies (2) in $A$, it satisfies (2) in $B$.

*Proof.* (1) The three laws hold in $B$ because they hold in $A$. The relation $x\le y\iff x*(x*(x*y))=e$ is defined from the operation alone. So on $B$ it is the restriction of the relation of $A$, and the restriction of a total preorder is a total preorder. Its classes are the classes of $A$ that meet $B$, cut down to $B$.

(2) By definition $u(\delta(y))=\delta(u*y)$ for any label $y$ on the level. Take $y\in B$. Then $u*y\in B$, and its level is the same class in both tables.

(3) $x$, $x*x$ and $x*(x*x)$ lie in $B$ and have the levels $a,b,c$. So these are levels of $B$, and $x$ is a row of $B$. The two bounds speak about all levels $i<c$ of the table. $B$ has no levels other than levels of $A$, and by part 2 the values are the same. ∎

**Lemma 2 (PA).** Let $B$ be the subtable generated by a set $G$ of labels, that is, the smallest subtable that contains $G$. Then every level $j<\infty$ of $B$ is the level of a label of $G$, or $j=u(j')$ for some $u\in B$ and some level $j'<j$ of $B$.

*Proof.* $B$ is the union of the sets $B_0=G\cup\{e\}$ and $B_{n+1}=B_n\cup\{u*v:u,v\in B_n\}$. Let $j<\infty$ be a level of $B$ that is not the level of a label of $G$. Take the least $n$ such that $B_n$ holds a label $z$ on level $j$. Then $n\ge1$, and $z=u*v$ with $u,v\in B_{n-1}$. So $j=u(j')$ with $j'=\delta(v)$. Here $v\ne e$, because $z\ne e$. By Lemma 1 of the note F without C in place, $u(j')\ge j'$. If $j'=j$, then $v\in B_{n-1}$ lies on level $j$, against the choice of $n$. So $j'<j$. ∎

**Corollary 3 (PA).** Let $A$ be a table with a set $M$ of $k\ge4$ marks. Let $R$ be a set of rows $p\to q\to r$ of $A$ **with $p,q,r\in M$** that holds a row $a\to b\to c$ for every three marks $a<b<c$, and for every four marks $a<b<c<d$ a row $a\to b\to c$ with $x(i)<d$ for all levels $i<c$ of $A$. (Such a set exists exactly when $A$ and $M$ witness F(k).) Let $B$ be the subtable generated by $R$. Then:

1. $B$ and $M$ witness F(k), with rows from $R$.
2. If some choice of rows from $R$ satisfies (2) in $A$, the same choice satisfies (2) in $B$. So F⁺(k) in $A$ with rows from $R$ gives F⁺(k) in $B$.
3. Let $x\in R$ be a row $a\to b\to c$ and let $j$ be a gap level of $x$ in $B$. Then $b<j<c$, and $j$ is not of the form $x(i)$ or $(x*x)(i)$ for any level $i$ **of $B$**. And either $j$ is a mark, or $j=u(j')$ for some $u\in B$ and some level $j'<j$ of $B$.

*Proof.* (1) Every mark is a level of $B$. Indeed each mark is the first, second or third level of some triple of marks, so it is the level of $x$, $x*x$ or $x*(x*x)$ for some $x\in R$. The rest is Lemma 1, part 3.

(2) Lemma 1, part 3.

(3) Here $b-1$ and all levels $i$ are taken in $B$. As $b-1\ge a=\delta(x)$, the label $x$ raises $b-1$. So $x(b-1)\ge b$ and $j>b$. The action of $x$ is monotone. For $i\le b-1$ we get $x(i)\le x(b-1)<j$, and for $i\ge b$ we get $x(i)\ge x(b)=c>j$. So $j$ is no value of $x$. The label $x*x$ has level $b$. It fixes the levels $i<b$, and these are below $j$. It sends $b=x(a)$ to $x(x(a))=c$, and so every level $i\ge b$ to $c$ or higher. So $j$ is no value of $x*x$. The last sentence is Lemma 2 with $G=R$: the level of a label of $R$ is a mark. ∎

The restriction to levels of $B$ in part 3 is needed for $x$. Take the classical Laver table with 32 labels, and in it the part $A$ generated by 2, 3 and 23. It has the ordinary levels $0,\dots,4$. Label 3 is a row $0\to2\to4$ and sends 1 to 3. The part $B$ generated by 3 and 8 has the ordinary levels $0,2,3,4$. In $B$ the level before 2 is 0, so 3 is a gap level of label 3. But $3=x(1)$ for the level 1 of $A$. (This $B$ is not generated by rows, so it does not contradict Proposition 5 below. The example is from report a, and the script confirms it.)

**What this gives.** Passing to the part generated by $R$ keeps F. It keeps F⁺ **if $R$ contains rows that satisfy (2)**. If only rows outside $R$ satisfy (2), Corollary 3 says nothing about F⁺ in $B$. A gap level of $B$ must be a mark or a value $u(j')$ with $j'$ lower. So a level on which no row of $R$ lies, and which is a value $u(j')$ only for $j'=j$, is not a level of $B$.

For the lowest triple much more is true.

**Proposition 5 (PA).** Let $R$ be a set of rows $p\to q\to r$ with ordinary $p<q<r$ in a table, and let $B$ be the subtable generated by $R$. Let $M$ be a set of at least three levels that contains all levels $p,q,r$ of these rows and nothing else. Let $a<b<c$ be the three lowest members of $M$. Then the levels of $B$ below $c$ are exactly $a$ and $b$. So a row $x:a\to b\to c$ in $B$ has no gap level in $B$, and $(x*x)(j)\le c$ for every level $j<c$ of $B$.

*Proof.* I show for every label $u\ne e$ of $B$:

- (i) $\delta(u)$ is $a$, or $b$, or at least $c$;
- (ii) if $\delta(u)=a$, then $u(a)=b$ or $u(a)\ge c$;
- (iii) if $\delta(u)$ is $a$ or $b$, then $u(b)\ge c$.

The induction is on the least $n$ with $u\in B_n$, for the sets $B_n$ of Lemma 2.

*Rows.* Let $u:p\to q\to r$ be in $R$. (i) holds because $p\in M$. If $p=a$, then $u(a)=q$ is $b$ or at least $c$. If $q=b$, then $u(b)=r\ge c$. If $q\ge c$, then $u(b)\ge u(a)\ge c$. If $p=b$, then $u(b)=q\ge c$.

*Products.* Let $u=v*w\ne e$ with $v,w$ in the set before. Then $w\ne e$. If $v=e$, then $u=w$ and nothing is to show. So let (i) to (iii) hold for $v$ and $w$. Recall $\delta(u)=v(\delta(w))$ and $u(v(i))=v(w(i))$. No label lowers a level, and a label fixes the levels below its own.

(i) If $\delta(w)\ge c$, then $\delta(u)\ge c$. If $\delta(w)=a$, then $v(a)$ is $a$ when $\delta(v)>a$, and otherwise $b$ or at least $c$ by (ii) for $v$. If $\delta(w)=b$, then $v(b)$ is $b$ when $\delta(v)>b$, and otherwise at least $c$ by (iii) for $v$.

(ii), (iii) when $\delta(u)=a$. By (i) for $w$ and because levels are not lowered, $\delta(w)=a$ and $v$ fixes $a$. So $\delta(v)>a$, and $u(a)=v(w(a))$. If $w(a)\ge c$, then $u(a)\ge c$. If $w(a)=b$, then $u(a)=v(b)$, which is $b$ or at least $c$, as in the proof of (i). This is (ii). For (iii), suppose first $\delta(v)>b$. Then $v$ fixes $b$ and $u(b)=v(w(b))\ge w(b)\ge c$. Otherwise $\delta(v)=b$ by (i), and $u(b)\ge u(a)=v(w(a))\ge v(b)\ge c$, as $w(a)\ge b$.

(iii) when $\delta(u)=b$. By (i) for $w$, $\delta(w)$ is $b$ or $a$. If $\delta(w)=b$, then $v$ fixes $b$, and $u(b)=v(w(b))\ge w(b)\ge c$. If $\delta(w)=a$, then $v(a)=b$, so $\delta(v)=a$ and $u(b)=u(v(a))=v(w(a))\ge v(b)\ge c$.

This proves (i) to (iii). By (i) no level of $B$ below $c$ differs from $a$ and $b$. Both are levels of $B$, since each member of $M$ is the level of $x$, $x*x$ or $x*(x*x)$ for a row $x\in R$. Now let $x:a\to b\to c$ be in $B$. The level before $b$ in $B$ is $a$, and $x(a)=b$. So a gap level would lie strictly between $b$ and $c$, and there is none. Finally $x*x$ has level $b$, so it fixes $a$, and it sends $b$ to $c$. ∎

The draft [note on two tests](../two-tests/README.md), §2, has a close relative: it lists the levels below $c$ in a table generated by roots at the marks and by rows that share the last two marks $b\to c$. Proposition 5 does not use it.

**Corollary 6 (PA).** Let $A$ with the four marks $a<b<c<d$ witness F(4).

1. The subtable generated by a set $R$ as in Corollary 3 witnesses F⁺(4) on the same marks. So a witness of F(4) always contains a witness of F⁺(4).
2. Let $R^*$ be the set of **all** rows of $A$ that go through three of the four marks, and let $x:a\to b\to c$ have the bound of F. Every level $j<c$ of $A$ with $(x*x)(j)\ge d$ lies outside the part generated by $R^*$.

*Proof.* (1) By Corollary 3 the part witnesses F(4). Only the triple $a<b<c$ has a later mark. By Proposition 5 its rows satisfy $(x*x)(j)\le c<d$ for all levels $j<c$ of the part. (2) $R^*$ has the properties asked of $R$ in Corollary 3, and $x\in R^*$. By Proposition 5 and Lemma 1, part 2, $(x*x)(j)\le c$ for every level $j<c$ of that part. ∎

As a bare implication, "F(4) implies F⁺(4)" is no news: F(4) has an explicit witness with [28 elements](../small-witnesses/README.md), and that table also witnesses F⁺(4). Its marks are the levels 0, 1, 2 and 4. So below the third mark of a row $0\to1\to2$ there are only the levels 0 and 1, and the square sends them to 0 and 2. What is new is that every witness works, without a change of marks.

**What this means for the two questions.** For question 3, call an example **stable for $R$**, with $R$ as in Corollary 3, if (2) still fails for every suitable row after passing to the part generated by $R$. By Corollary 6 no example on four marks is stable for any $R$. So an answer "yes" to question 3 needs a table whose bad levels come from labels that the rows through the marks do not generate. This is the opposite of what the first version of this note said. Question 3 itself stays open, since it speaks about one given table. For question 1, Proposition 5 settles the lowest triple for every number of marks. For $k\ge5$ other triples have a later mark too. There gap levels can occur: a mark strictly between $b$ and $c$ is one as soon as it lies above $x(b-1)$.

## 3. The known example is repaired by this change

**Proposition 4 (PA).** Let $S^+$ be the table with 12 labels of [Proposition 7 of the source](f-implies-c.md): the table $S$ printed there, with labels $0,\dots,10$ and $e=10$, and a new label $r$ on a new highest level 5. Its row $x=$ label 1 goes $0\to1\to3$, has $x(j)<5$ for all $j<3$, and $(x*x)(2)=\infty$.

1. Level 2 holds exactly one label, label 7. A product $u*v$ equals 7 only if $v=7$. Label 7 is a root: $7*7=e$.
2. So a subtable of $S^+$ has the level 2 only if label 7 is one of its generators. Label 7 is not a row $a\to b\to c$ with ordinary $a,b,c$.
3. In every subtable of $S^+$ that holds label 1 and $r$ and not label 7, label 1 is a row $0\to1\to3$ with $x(j)<5$ and $(x*x)(j)<5$ for all levels $j<3$ of the subtable. This includes the subtable generated by label 1 and $r$. It has the labels $0,1,2,4,5,6,8,e,r$ and the ordinary levels $0,1,3,5$.

*Proof.* (1) The labels $0,\dots,10$ have the levels $0,0,0,0,0,1,1,2,3,4,\infty$. In the printed table of $S$ the entry 7 stands only in column 7, in the lines 8, 9 and 10. Line 7 has the entry 10 in column 7. In $S^+$ the new products are $r*y=y$ and $y*r=e$ for $y\ne e$, $r*r=e$, $e*r=r$ and $r*e=e$. Of these only $r*7$ has the value 7.

(2) By part 1 and the sets $B_n$ in the proof of Lemma 2, label 7 lies in no $B_{n+1}$ unless it lies in $B_n$. A root sends its own level to $\infty$, so it has no second step.

(3) Such a subtable has no level 2, by part 1. Its levels below 3 are among 0 and 1. Label 1 has the square 6 and $1*6=8$, with the levels 1 and 3, so it is a row $0\to1\to3$. It sends the level 0 to 1 and the level 1 to 3. Label 6 has level 1. It fixes 0 and sends 1 to 3, as $6*6=8$. All these values are below 5. The list of labels generated by 1 and $r$ is a finite computation, printed by the script. ∎

So the failure of (2) in Proposition 7 of the source comes from a label that the row does not produce and that is no row itself. $S^+$ is not a witness of F on four marks, because it has no rows for the other triples. The source says this too. So $S^+$ was never an answer to question 3. If some larger table contains $S^+$ and has F on the marks $0,1,3,5$, its level 2 lies outside the part generated by the rows through the marks, by Proposition 5. Whether such a table exists is not decided here.

## 4. Computation

[f-square-row-check.py](f-square-row-check.py) uses only the Python standard library and runs in under a second. Its first part builds $S^+$, checks the three laws and the comparison by third powers, and then looks at generated subtables. On 2027-01-01 it printed:

```
levels of the labels 0..11: [0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 6, 5]
rows 0->1->3: [1, 3]
pairs (u,v) with u*v = 7: [(8, 7), (9, 7), (10, 7), (11, 7)]
7*7 = e: True
labels on level 2: [7]
generated by [1] : [0, 1, 2, 4, 5, 6, 8, 10] levels [0, 1, 3, 6] | x on levels below 3: [1, 3] | x*x on levels below 3: [0, 3]
generated by [1, 11] : [0, 1, 2, 4, 5, 6, 8, 10, 11] levels [0, 1, 3, 5, 6] | x on levels below 3: [1, 3] | x*x on levels below 3: [0, 3]
generating sets without label 7 tried: 256 | with a failure of the bound or of (2) for label 1: 0
Laver 32, generated by 2, 3, 23: 19 labels, ordinary levels [0, 1, 2, 3, 4] | label 3 is (0, 2, 4) and sends 1 to {3}
  part generated by 3 and 8: its ordinary levels, named as above: [0, 2, 3, 4]
Proposition 5: generating sets of one or two rows: 282 | exceptions: 0 | with some level below the highest mark that is no mark: 81
```

Here label 11 is $r$, label 10 is $e$, and level 6 is $\infty$. The line on generating sets without label 7 goes through all sets of generators that hold label 1 and $r$ and any of the eight other labels except 7 and $e$. This part looks at one table only. It is no evidence about other tables.

The last three lines were added after the reports. They concern classical Laver tables. The very last line takes all sets of one or two labels that are rows in the part they generate, in the tables with 8, 16, 32 and 64 labels, if that part has at most 60 labels and is a table in the sense of §1. In each of them the three lowest marks are the three lowest levels. In 81 of the 282 cases some level between the marks is no mark. So Proposition 5 does not extend to the higher marks. Reader b made a larger test of the same kind. These are controls. The proof does not use them.

## 5. What was tried for the two questions, and where it stops

Everything in this section is a sketch of attempts that failed. The single computations are one-line uses of the fact in §1. Nothing here is a result about F⁺.

**Towards F ⇒ F⁺.** Let $x:a\to b\to c$ have the bound of F for $d$. The control over $x*x$ comes from the fact of §1: $(x*x)(x(i))=x(x(i))$. To bound $x*x$ at a gap level by monotonicity, one needs a level at or above the gap where $x*x$ is known to stay below $d$. The first value of $x$ above the gap is $c$, and $(x*x)(c)=x(x(b))=x(c)=\infty$, because levels are compared by third powers and $x$ has already made two steps. Compare a table whose levels are compared by fourth powers, as for the one-row extensions of the source. There a row $a\to b\to c\to d$ would give $(x*x)(j)<(x*x)(c)=d$ for all $j<c$ at once. So the gap is an effect of stopping rows after three levels.

I then replaced $x$ by rows made from $x$ and other rows. Each time the fact gives the new square only on the values of the new row.

- $x'=u*x$ with $\delta(u)>c$. It is again a row $a\to b\to c$, and $x'*x'=u*(x*x)$. For $i<\delta(u)$ this gives $(x'*x')(i)=u((x*x)(i))\ge(x*x)(i)$. Nothing is gained.
- $x'=p*x$ with $p$ a root above $c$. The square is $p*(x*x)$. On a level $i$ below the level of $p$ it agrees with $x*x$ or sends $i$ to $\infty$. Nothing is gained.
- $x'=x*y$ with $y$ a row $a_0\to a\to b$ for a mark $a_0<a$. It is a row $a_0\to b\to c$. Its square $x*(y*y)$ is known on the values of $x$ only.
- $x'=y*x$ with $y:b\to c\to d$. It is a row $a\to c\to d$, with the square $y*(x*x)$.
- $x'=(x*x)*x$. It goes $a\to c\to\infty$.

None of these says anything at a gap level. By Corollary 3, part 3, a gap level is outside the values of $x$ and of $x*x$ on the levels of the table under discussion. So an argument that uses only the actions of $x$ and $x*x$ on their own values cannot reach it. A proof would have to use how the gap level is produced, as a mark or as a value $u(j')$. Proposition 5 does this for the lowest triple. I do not know how to do it for a triple with marks below $a$, or with marks between $a$ and $c$.

**Towards a witness of F where (2) fails for all rows.** Three ways to enlarge a table were looked at. Tagging the labels, as in the note F without C in place, changes no action on levels, so it cannot change (2). Putting one table on top of another, so that the upper labels fix the lower labels and the lower labels send the upper ones to $e$ (as for the single label $r$), gives no row with its first level below and its last level above. So it gives no rows for the missing triples of $S^+$. I checked the left distributive law for this construction by hand and did not write it out. A search for an enlargement of $S^+$ with rows $0\to1\to5$, $0\to3\to5$ and $1\to3\to5$ was not made.

## 6. What is not shown

- F ⇒ F⁺ is neither proved nor refuted over PA. Question 3 of the source is not answered.
- For a triple other than the lowest, nothing here says that (2) holds in the generated part. Corollary 3 says only that a choice of rows from $R$ with (2) keeps it, and what a gap level must look like.
- Corollary 3 does not exclude a gap level that is a mark. Discarding marks does not remove their levels from the table, and the rows that stay may still produce them.
- Proposition 4 is about one table. The source cites a published table with a bad square. I did not open that paper and did not examine that table.
- No table with F on four or more marks was examined. The results of §2 speak about such tables only under the assumption that one is given.

## 7. The smallest open sub-question

The first version asked here whether rows through four marks can generate a bad gap level for the lowest triple, and whether one row $a\to b\to c$ can generate a level strictly between $x(b-1)$ and $c$. **Both answers are no**, by Proposition 5.

The next case has five marks. Let $m_1<\dots<m_5$ be the marks of a witness of F(5) that is generated by its rows. Can it happen that for every row $x:m_1\to m_2\to m_4$ with $x(i)<m_5$ for all $i<m_4$, the square $x*x$ reaches $m_5$ or more on some level below $m_4$? This is the first triple where a gap level must occur. By Proposition 5 the only levels below $m_3$ are $m_1$ and $m_2$. So $x(m_2-1)=x(m_1)=m_2$, and $m_3$ is a gap level of $x$. The question is thus about the value $(x*x)(m_3)$ and the values on the levels between $m_3$ and $m_4$. No witness of F(5) is known in this repository, so a counterexample cannot be looked for by computation at present.

Note by Claude (claude-opus-5-6), 2027-01-01: [Five marks](f-square-row-five-marks.md) gives a table generated by two rows through five marks in which every row $m_1\to m_2\to m_4$ has such a bad square (checked by a second reader of the same model); it is not a witness of F(5), so this question stays open.

## 8. Changes after review

Both reports give the verdict "holds with repairs named". The marks a1 to a6 and b1 to b5 are the numbers of the findings in [report a](../../../reviews/f-square-row/review-a.md) and [report b](../../../reviews/f-square-row/review-b.md). The proofs of Lemma 1, Lemma 2 and Proposition 4 are unchanged.

- **False as first stated: Corollary 3, part 3** (a2, b2). It said "for any level $i$" and did not name the table. Read with the levels of $A$, this is false for generated parts in general, and the proof covers levels of $B$ only. The statement now says "of $B$", §1 says that $b-1$ and the gap levels belong to the table under discussion, and the example of report a is given. §5 is worded to match. Nothing else used the stronger reading.
- **Missing hypothesis in Corollary 3** (b1). The rows in $R$ must go through marks only. The last sentence of part 3 used this. It is now in the hypothesis.
- **Withdrawn: "a real example needs a bad level that the rows themselves produce"** (a3). This was false. It confused an answer to question 3 with a stable example. By Corollary 6 the bad level must be one that the rows do **not** produce. The sentence that the table of Proposition 7 "does not pass this test" went with it. §3 now says that this table was never a witness of F on four marks.
- **Withdrawn: "passing to the generated part never hurts F⁺"** (a4). It holds if $R$ contains rows with (2). The text now says so. Part 2 of Corollary 3 was right.
- **"Stable"** (a5). It is now defined for a given $R$. No example on four marks is stable for any $R$.
- **"Labels which are no products"** (a6, b3). Every label $z$ is the product $e*z$, so the sentence was empty. It is replaced by the condition that the level is a value $u(j')$ only for $j'=j$.
- **The case "a mark" with four marks** (b5). It cannot occur for the lowest triple. Proposition 5 covers this.
- **§7 was not open** (a1, b4). Both readers proved this. Proposition 5 is their statement. Its proof follows report a, with the case of the rows written out. Corollary 6, part 1, is also from the reports. Part 2, for all rows through the marks at once, was written in this revision. The last item of §6 is removed, and §7 asks a new question, close to one that report b names.

## 9. Changes after a further reading

Made on 2027-01-01 by Claude (claude-opus-5-6), the writer of [report c](../../../reviews/f-square-row/review-c.md). No numbered statement and no proof was changed.

- **The remark on 28 elements after Corollary 6** (c1). It said that F(4) ⇒ F⁺(4) is no news because F(4) has an explicit witness. That reason was incomplete, since F⁺(4) needs a witness too. The same table is one, and the text now says why.
- The status line gives the result of the third reading.
