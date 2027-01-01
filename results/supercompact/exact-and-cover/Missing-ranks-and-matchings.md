# Missing ranks in Bids, and Crossed Matchings from soundness

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from [One-rank-expression.md](One-rank-expression.md), [Return-maps.md](Return-maps.md), [crossed-matchings.md](crossed-matchings.md), [Strength.md](Strength.md) and two [review](../../../reviews/2026-12-31-claude-ec-xm-friedman-lower-summary.md) [summaries](../../../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md). Revised the same day by a later job of the same model, after two readings. Not peer reviewed.

Status: Part A (Theorem A): checked by a second reader. Part B (Lemma B0, Theorems B1 and B2): checked by a second reader; Theorems B1 and B2 assume the published theorem of Baumgartner named below, which nobody here has checked. The writer and all three readers are the same model, Claude (claude-opus-5-6), in separate jobs, so the readers are not independent. Nothing here is Lean-checked.

Report: [report c](../../../reviews/missing-ranks-and-xm/review-c.md), on the present text. The [summary](../../../reviews/missing-ranks-and-xm/summary.md) covers all three reports. The answers to the reports are at the end.

Depends on: the statements of Bids and of the original question (copied below in the form used). For Part B also one theorem of Baumgartner, the last clause of Theorem 2.2 in Friedman 1998, which is taken on trust. The upper proof for one ineffable cardinal is written out again here, so that the sizes can be followed as variables. Its ideas are those of Strength.md, section 7, and crossed-matchings.md.

**What is claimed.**

* **A.** Over PA, Bids implies the original return-map question, for tests that can see the maps. This holds separately for Exact and for Cover. One rank expression of the allowed form is enough. The test for a missing rank in the source note is wrong and is replaced.
* **B.** Over PA, $\Sigma^0_1$ soundness of $T$ implies Crossed Matchings, in both forms. Here $T$ is ZFC with a separate axiom "there is a $d$-subtle cardinal" for each standard $d\ge1$ ([definition](../../../definitions/finite-subtlety-scheme.md)).

# Part A. From Bids to the original question

## A1. What one expression may use

Bids works on a finite ordinal $P$. For a set $S$ the rank is $r_S(p)=|S\cap[0,p)|$ if $p\in S$, and $r_S(p)=-1$ otherwise. By section 1 of [One-rank-expression.md](One-rank-expression.md), a rank expression is built as follows.

* Starting values: $0$, $1$, the maximum of a displayed entry, the score of a displayed lower row.
* One operation, used any finite number of times: the rank of a computed number $z$ in a displayed entry, or in a pair $\{p,q\}$ of computed numbers.

Nothing else is allowed. In particular $-1$ is not a starting value, and there is no built-in comparison or case distinction. All computed numbers are at least $-1$. There is no bound on the depth.

A pair may contain $-1$. We read the formula for $r_S$ literally there. So $-1$ may be a member of $S$, but it never counts, because it does not lie in $[0,p)$. Put $[p<q]=r_{\{p,q\}}(q)$. Then for all $p,q\ge-1$
$$
 [p<q]=1\ \text{ if }\ 0\le p<q,\qquad [p<q]=0\ \text{ otherwise.}\tag{1}
$$
**The error.** By (1), $[z<0]=0$ for every $z$, also for $z=-1$. So the source's test for a missing rank always answers "not missing".

**The gates.** For bits $i,j$ put $\neg i=[i<1]$, $i\wedge j=[(\neg i)<j]$ and $i\vee j=\neg(\neg i\wedge\neg j)$. They are correct by (1).

**The repair.**
$$
 \operatorname{miss}(z)=\neg\big([0<z]\vee[z<1]\big).
$$
By (1), $[0<z]=1$ exactly if $z\ge1$, and $[z<1]=1$ exactly if $z=0$. Hence $\operatorname{miss}(z)=1$ if $z=-1$, and $0$ if $z\ge0$.

**Comparison of two ranks that may be missing.** There are two useful forms.

* $[p<q]$ itself. By (1) it is $1$ exactly if both numbers are present and $p<q$. It is false as soon as one is missing.
* $[p<q]\vee(\operatorname{miss}(p)\wedge\neg\operatorname{miss}(q))$. By (1) this is the true order on $\{-1,0,1,\dots\}$, with a missing value lowest.

Both are right. The proof below uses the first, with "missing" as a separate flag, because that is how the original question treats undefined values.

**If pairs are read differently.** Someone might let $-1$ have rank $-1$ in every set. Then $[0<-1]=-1$, which is not a bit, and $\operatorname{miss}(-1)$ comes out as $0$. Put $\operatorname{cl}(b)=[\,r_{\{b,b\}}(1)<1\,]$. Under both readings $\operatorname{cl}(1)=1$ and $\operatorname{cl}(0)=\operatorname{cl}(-1)=0$. So the whole proof works under both readings if each $[p<q]$ with a possibly missing $q$ is replaced by $\operatorname{cl}([p<q])$.

## A2. The two questions

**Bids**, input $(n,E)$ with $n\ge2$ and $E$ a rank expression on rows $w_0,w_1,\dots,w_n$ with scores on $w_1,\dots,w_n$. A row is an $n$-tuple of nonempty subsets of $P$. Its height $h$ is its largest point. Points are identified with singletons. Find $P$, $D$, $H$, $T$, $x$ such that:

* $D$ is closed: from a row in $D$, choosing each entry independently from its entries and their maxima gives a row in $D$.
* $H$ has $2n+1$ points, with middle $a$ and last $b$. The increasing sequence $x_0<\dots<x_b$ lies in $T\subseteq P$, with $x_i=i$ for $i<a$ and $x_a\ge|T|$. In Exact it exhausts $T$.
* Every row over $H\cup x[H]\cup\{T\cap[0,x_p]:p\in H,p\ge a\}$ is in $D$.
* Let $s_B(u)$ be the least of $h(u)$ and all $h(w_1)$, where $w_1,\dots,w_n\in D$ have height below $h(u)$ and $E(u,w_1,s_B(w_1),\dots,w_n,s_B(w_n))=1$.
* (Copy) If $u\in D$ and $h(u)\le b$, then the entries of $u$ have size at most $a$, $xu\in D$ and $s_B(xu)=x(s_B(u))$. Here $xu$ is taken entrywise and pointwise.
* (Marks) On rows of marks with last entry $a$, the score if it is below the minimum of the row, and otherwise a blank, depends only on the order type of the row, ties included.

**The original question**, input $(r,t,k,B_0)$, is section 1 of [Return-maps.md](Return-maps.md). Its test $B_0$ is a finite Boolean combination of atoms. Let $u$ be the current word and $v_1,\dots,v_t$ the lower words. A *basic term* is a height of a displayed letter or a score $s(v_i)$. An *evaluated term* is $m(z)$, where $m$ is a displayed map letter and $z$ is a basic term. The atoms are

1. "this displayed letter is a map letter";
2. "this displayed letter is a map letter, and it is defined at this basic term";
3. $\tau<\tau'$ for two terms, basic or evaluated, counted as false if one of them is undefined or asks for a value of a plain letter.

Every table on the finite patterns of the original question is such a combination: a pattern is fixed by the flags 1 and 2 and the order of the defined terms. There are finitely many atoms for given $r,t$.

## A3. The theorem and the change of parameters

**Theorem A (PA).** Let $(r,t,k,B_0)$ be an input of the original question. Put
$$
 n=\max(r+2,\ t+1,\ k+1).
$$
There is one rank expression $E$, computed from the input, such that every solution of Bids for $(n,E)$ gives a solution of the original question for $(r,t,k,B_0)$. Exact goes to Exact and Cover goes to Cover.

**Notation.** $M_{ij}$ is the maximum of entry $j$ of row $w_i$, and $\rho_{ij}(z)$ is the rank of $z$ in that entry. The number $s_i$ is the displayed score of $w_i$, for $i\ge1$. Conjunctions and disjunctions are built from the gates. Put
$$
\begin{aligned}
 \operatorname{pl}_{ij}&=[\rho_{ij}(M_{ij})<1], && \text{entry } j \text{ of } w_i \text{ is a singleton},\\
 \operatorname{eq}(p,q)&=\neg[p<q]\wedge\neg[q<p], && p=q,\ \text{used only for } p,q\ge0,\\
 \operatorname{Pad}_i&=\textstyle\bigwedge_{j=r+1}^{n}\big(\operatorname{pl}_{ij}\wedge\operatorname{eq}(M_{ij},M_{i1})\big), && w_i \text{ is padded},\\
 \operatorname{Con}_i(z)&=\textstyle\bigwedge_{j=1}^{n}\big(\operatorname{pl}_{ij}\wedge\operatorname{eq}(M_{ij},z)\big), && w_i \text{ is constant and plain at } z.
\end{aligned}
$$
The first line is right because the rank of the maximum of $S$ in $S$ is $|S|-1\ge0$.

For an $r$-word $u$ of nonempty sets let $P(u)$ be the $n$-row that starts with $u$ and continues with the singleton of $\max u_1$. So $\operatorname{Pad}_i$ says exactly that $w_i=P(v)$, where $v$ is the list of the first $r$ entries of $w_i$.

**The expression for $B_0$.** Row $w_0$ carries $u$ and row $w_{i+1}$ carries $v_i$. Replace the height of $u_j$ by $M_{0j}$, the height of letter $j$ of $v_i$ by $M_{i+1,j}$, and $s(v_i)$ by $s_{i+1}$. Replace the evaluated term "letter $j$ of row $w_i$ at $z$" by $\rho_{ij}(\hat z)$, where $\hat z$ replaces $z$. Translate the atoms as follows.

1. Map letter: $\neg\operatorname{pl}_{ij}$.
2. Defined at $z$: $\neg\operatorname{pl}_{ij}\wedge\neg\operatorname{miss}(\rho_{ij}(\hat z))$.
3. $\tau<\tau'$: $[\hat\tau<\hat\tau']$, in conjunction with $\neg\operatorname{pl}_{ij}$ for each letter that is evaluated in $\tau$ or $\tau'$.

Combine them with the gates as in $B_0$. Call the result $B_0^*$. By (1) and the table of $\operatorname{miss}$ it has value 1 if $B_0$ holds for the decoded words and scores, and 0 otherwise. Here a nonsingleton $S$ is read as the map $r_S$, undefined off $S$.

**The one expression.** Put $E=E_1\vee E_2$, where
$$
\begin{aligned}
E_1={}&\operatorname{Pad}_0\wedge\textstyle\bigwedge_{i=2}^{t+1}\operatorname{Pad}_i\wedge\operatorname{Con}_1(M_{21})\wedge B_0^*,\\
E_2={}&\textstyle\bigwedge_{j=1}^{n}\operatorname{pl}_{0j}\ \wedge\ \bigwedge_{j=1}^{r}[M_{0j}<M_{0,r+1}]\ \wedge\ \bigwedge_{j=r+2}^{n-1}\operatorname{eq}(M_{0j},M_{0,r+1})\\
&\wedge\ \operatorname{Pad}_2\ \wedge\ \textstyle\bigwedge_{j=1}^{r}\big(\operatorname{pl}_{2j}\wedge\operatorname{eq}(M_{2j},M_{0j})\big)\ \wedge\ \operatorname{Con}_1(s_2).
\end{aligned}
$$
This is one expression of the allowed form: every starting value is $0$, $1$, a maximum or a displayed score, and every step is a rank in a displayed entry or in a pair. The rows $w_i$ with $i>t+1$ (and $i>2$) are not read.

A current row that satisfies the first line of $E_2$ is a *comparison row* $c=(u_1,\dots,u_r,Q,\dots,Q,z)$. It is plain, its entries $r+1,\dots,n-1$ are one point $Q$ above all $u_j$, and $z$ is arbitrary. Since $n-1\ge r+1$, entry $r+1$ is such a $Q$. In a padded row entry $r+1$ equals the first height. So no row is both padded and a comparison row.

## A4. Proof

Take a solution $(P,D,H,T,x)$ of Bids for $(n,E)$. Let $D_O=\{u:P(u)\in D\}$, a family of $r$-words.

**Closure.** Let $u\in D_O$, and let $u'$ have entries among the $u_j$ and their maxima. Then $P(u')$ arises from $P(u)$ by one choice of entries and maxima. So $u'\in D_O$.

**Scores on padded rows.** Let $s_O$ be the score of the original question on $D_O$ for the test $B_0$. We show $s_B(P(u))=s_O(u)$ by induction on $h(u)=h(P(u))$.

* Let $v_1,\dots,v_t\in D_O$ pass $B_0$ at $u$, with heights below $h(u)$. Let $p$ be the height of the first letter of $v_1$. The constant plain row at $p$ is in $D$, by choosing in $P(v_1)$. Take it as $w_1$, take $w_{i+1}=P(v_i)$, and repeat $w_1$ for the unused rows. All heights are below $h(u)$. By the induction hypothesis the displayed scores are $s_O(v_i)$. So $E_1=1$, and the bid is $h(w_1)=p$.
* Conversely let $E=1$ at $w_0=P(u)$. Then $E_1=1$, because $P(u)$ is not a comparison row. So $w_{i+1}=P(v_i)$ for words $v_i\in D_O$ of height below $h(u)$. By the induction hypothesis and the meaning of $B_0^*$, the list $v_1,\dots,v_t$ passes $B_0$ at $u$. Also $h(w_1)=M_{21}$ is the height of the first letter of $v_1$.

So the two scores are minima of the same set, including the default $h(u)$.

**Scores on comparison rows.** Let $c=(u,Q,\dots,Q,z)\in D$ be a comparison row. Then $P(u)\in D$ by choosing in $c$, and $h(P(u))<Q\le h(c)$. If $E=1$ at $c$, then $E_2=1$, so $w_2=P(u)$ and the bid is $s_B(P(u))=s_O(u)$. This bid does occur, with $w_2=P(u)$ and all other rows constant plain at $s_O(u)$. Indeed the number $s_O(u)$ is the height of some row in $D$, so its constant plain row is in $D$ by closure. Its height is at most $h(u)<h(c)$. Hence $s_B(c)=s_O(u)$.

**Letters.** Let $Q$ be the largest mark. Let $H'$ consist of $a$, any $k$ marks below $a$, and $k$ marks between $a$ and $Q$. There are $n-1\ge k$ of the latter. Let $b'=\max H'$. The chain is $P$. The plain letters are all points. The map letters are the nonsingletons that occur in words of $D_O$. Such an $S$ sits at height $\max S$ and carries $r_S$. This map is strictly increasing on $S\subseteq[0,\max S]$ and $r_S(z)\le z$. Distinct nonsingletons are distinct letters, as the question permits.

**The copy.** Restrict $x$ to the points through $b'$. It fixes the points below $a$, and $x_a\ge|T|\ge b+1>b'$. Let $S$ be an old map letter, so $\max S\le b'$. It occurs in some $u\in D_O$, so the constant word $(S,\dots,S)$ is in $D_O$ and has height at most $b'$. By (Copy), $|S|\le a$ and $P(x[S],\dots,x[S])=x\,P(S,\dots,S)\in D$. So $x[S]$ is a map letter at $x(\max S)$. The map $S\mapsto x[S]$ is injective. For an old point $z$, $z\in S$ if and only if $x(z)\in x[S]$. In that case
$$
 r_{x[S]}(x(z))=r_S(z)=x(r_S(z)),
$$
because $r_S(z)<|S|\le a$ is fixed by $x$. This is the required copy rule, including undefinedness. For $u\in D_O$ with $h(u)\le b'$ we have $xP(u)=P(xu)$. So $xu\in D_O$, and $s_O(xu)=s_B(xP(u))=x(s_B(P(u)))=x(s_O(u))$.

**The return map.** Let $T'=T\cap[0,x_{b'}]$ and $R=r_{T'}$ on $T'$. It is strictly increasing with $R(z)\le z$. Its values are below $|T'|\le|T|\le x_a$. Since $0,\dots,a-1$ are in $T$, it fixes them. It is defined at all $x_p$ with $p\le b'$, as Cover asks. If $x$ exhausts $T$, then $T'=\{x_p:p\le b'\}$ and $R(x_p)=p$, as Exact asks. For a mark $p\in H'$ with $p\ge a$ the restriction of $R$ to inputs at most $x_p$ is the rank map of $T\cap[0,x_p]$. This set has at least two elements, $0$ and $x_a$, since $a\ge n>0$. Every word over these letters and the points of $H'\cup x[H']$ is in $D_O$, because its padded row uses only the alphabet of Bids.

**Regularity.** Let $u$ be a word over $H'$. The row $c=(u,Q,\dots,Q,a)$ consists of marks and ends in $a$. So it is in $D$, and it is a comparison row with $s_B(c)=s_O(u)$. Its minimum is $\min(a,\min u)$. Its order type is determined by the order type of $u$ relative to $a$, since $Q$ is above everything else. By (Marks), for each such type either $s_O(u)\ge\min(a,\min u)$ throughout, or $s_O(u)$ is constant and below $\min(a,\min u)$ throughout. This is the regularity of the original question.

All objects are finite, and the inductions are on finite heights with a decidable statement. So the argument is a proof in PA. $\square$

## A5. What the repair affects

* Only the step from Bids to the original question used the false test. With Theorem A the chain Rank, Selectors, Bids, Original of Strength.md, section 1, is again supported by written proofs. Each of its steps remains a draft. I did not check the other steps again.
* The step from Selectors to Bids does not need the repair. There the selector compares numbers including $-1$ by its definition.
* A replacement for the faulty sentence in One-rank-expression.md: "All tests are Boolean combinations of comparisons $[p<q]$ of the allowed numbers. A rank $z$ is missing exactly if $[0<z]$ and $[z<1]$ are both 0."
* **The rank forms do not need Bids.** Section 3 of [Rank-Exact-Cover.md](Rank-Exact-Cover.md) goes from the rank form to the row form. Section 4 of [Exact-Cover-simplified.md](Exact-Cover-simplified.md) goes from rows to the original question. Section 4 of [Return-maps.md](Return-maps.md) goes from there to Friedman's Lemma 5.3, with a test that looks at plain words only, where no rank is missing. The lower bound was therefore never affected.

## A6. The finite check

[check-missing-ranks.py](check-missing-ranks.py) builds expressions from the allowed operations only. It ran for 207 seconds under Python 3 and printed:

```
1. tables correct for all values -1..40; [z<0] is 0 throughout;
   without clean(), the other reading of pairs breaks miss at z in [-1]
2. r=t=1: all 80 atoms on all letters over 5 points: 384400 cases agree;
   with the old test [z<0] in place of miss, 6820 of them are wrong
   r=t=2: 300 of 3134 atoms, 60000 random cases agree
3. r=t=1, n=3, all rows over 3 points: all 80 atoms and their negations agree
   (526 scores below the height, 1440 comparison rows)
   one test that asks for an undefined value: every row, padded or not, was tried
   6 random tests, r=t=1, 4 points, 7 letters: agree (19 scores below the height)
   4 random tests, r=1, t=2, 3 points: agree (18 scores below the height)
   3 random tests, r=2, t=1, n=4, 3 points: agree (59 scores below the height)
   4 random tests, r=t=1, n=4=r+3, 3 points: agree (13 scores below the height)
all checks passed in 207 seconds
```

Here `clean` is $\operatorname{cl}$. Item 1 covers the truth tables of the gates, of $\operatorname{miss}$ and of both comparisons. Item 2 compares $B_0^*$ with a direct evaluation that has a separate undefined value. Item 3 compares $s_B(P(u))$ with $s_O(u)$, and the score of each comparison row with the score of its word. In item 3, except in the line that says "every row was tried", rows that are neither padded nor comparison rows were given their default score without a search. Rows that $E$ does not read were left out. In all runs but the last, $n=r+2$, and then the clause of $E_2$ with $j$ from $r+2$ to $n-1$ is empty. The last run has $n=r+3$, so that clause is read there. The check does not touch the copy, the marks, or any large size.

# Part B. Crossed Matchings from soundness of $T$

## B1. The statement with its variables

The principle is stated in [crossed-matchings.md](crossed-matchings.md#the-finite-questions). Its inputs are positive integers $k,r,t$ and two tests $A,B$. The atoms of the tests are order comparisons of displayed points and incidences $m(p)=q$ of displayed points, where $m$ is the matching in play. The displayed points are the letters of the displayed words, and the displayed scores. If incidences at scores are not wanted, the class of tests is smaller and the result below still covers it.

Fix a coding of finite objects by numbers. Let $\mathrm{Chk}(k,r,t,A,B,w)$ be the primitive recursive relation "if $k,r,t\ge1$ and $A,B$ are tests for $r,t$, then $w$ codes a full witness of Exact Crossed Matchings for this input". The witness consists of the source board, marks, $x$, target board and extra matching. Checking it means computing finitely many finite minima. Put
$$
 W(k,r,t,A,B)=\exists w\,\mathrm{Chk}(k,r,t,A,B,w),\qquad
 \mathrm{XM}=\forall k,r,t,A,B\ W(k,r,t,A,B).
$$
$W$ is a $\Sigma^0_1$ formula with five free variables. $\mathrm{XM}$ is the Exact form.

**Exact gives Cover, over PA.** In Exact, $y=x$ with domain $X$. Then $a\in X=\operatorname{dom}y$, and $X\subseteq\{z:z<x(a)\}$ because $x(a)>\max X$. Also $y$ fixes the points of $X$ below $a$, and $\operatorname{ran}y=x[X]$. So the same witness serves for Cover. It is enough to treat Exact.

Let $\mathrm{Sub}(d,\kappa)$ and $\mathrm{Ineff}(d,\kappa)$ be the set-theoretic formulas "$\kappa$ is $d$-subtle" and "$\kappa$ is $d$-ineffable", with $d$ a **variable** for a positive integer. Both formulas include the clause that $\kappa$ is an infinite cardinal. A subset of $\kappa$ is closed unbounded if its supremum is $\kappa$ and it contains each of its limit points below $\kappa$. Assign to each $d$-element set $a\subseteq\kappa$ a subset $f(a)$ of $\min a$. A set $S$ is homogeneous if $f(a)\cap\mu=f(b)\cap\mu$ for all $d$-element $a,b\subseteq S$, where $\mu=\min(a\cup b)$. The infinite cardinal $\kappa$ is $d$-ineffable if each $f$ has a homogeneous set that meets every closed unbounded subset of $\kappa$. It is $d$-subtle if for each $f$ and each closed unbounded $C$ some $d+1$ points of $C$ are homogeneous.

The word "infinite" is needed. A finite $\kappa\ge1$ has no subset with supremum $\kappa$, so it would be $d$-subtle and $d$-ineffable for an empty reason. The [definition page](../../../definitions/n-ineffable-and-n-subtle.md) asks for a regular uncountable $\kappa$ instead. By the next lemma this is the same.

**Lemma B0 (ZFC).** *Let $d\ge1$ and let $\kappa$ be $d$-subtle or $d$-ineffable. Then $\kappa$ is regular and uncountable.*

Proof. Suppose that the infinite cardinal $\kappa$ is not regular and uncountable. We first find a closed unbounded $C_0\subseteq\kappa$ and sets $G(\alpha)\subseteq\alpha$ for $\alpha<\kappa$ such that
$$
 G(\alpha)\ne G(\beta)\cap\alpha\qquad\text{for all }\alpha<\beta\text{ in }C_0.\tag{$*$}
$$

* *If $\kappa=\omega$:* let $C_0=\omega\setminus\{0\}$, $G(\alpha)=\{\alpha-1\}$ for $\alpha\ge1$ and $G(0)=\emptyset$. For $1\le\alpha<\beta$ we have $\beta-1\ge\alpha$, so $G(\beta)\cap\alpha=\emptyset\ne G(\alpha)$.
* *Otherwise $\kappa$ is singular:* let $\lambda<\kappa$ be its cofinality. Let $C_0=\{c_i:i<\lambda\}$ be closed unbounded in $\kappa$, listed in increasing order, with all $c_i>\lambda$. Let $G(c_i)=\{i\}$, and $G(\alpha)=\emptyset$ for the other $\alpha$. For $i<j$ we have $j<\lambda<c_i$, so $G(c_j)\cap c_i=\{j\}\ne\{i\}=G(c_i)$.

Now put $f(a)=G(\min a)$ for each $d$-element set $a\subseteq\kappa$. We claim that some $d+1$ points $\alpha_0<\dots<\alpha_d$ of $C_0$ are homogeneous for $f$. If $\kappa$ is $d$-subtle, this is the definition. If $\kappa$ is $d$-ineffable, take a homogeneous $S$ that meets every closed unbounded set. It meets $C_0\setminus\gamma$ for each $\gamma<\kappa$, because that set is closed unbounded too. So $S\cap C_0$ is unbounded in the infinite cardinal $\kappa$, hence infinite, and any $d+1$ of its points will do.

Compare the $d$-element sets $\{\alpha_0,\dots,\alpha_{d-1}\}$ and $\{\alpha_1,\dots,\alpha_d\}$. Their least elements are $\alpha_0$ and $\alpha_1$. Homogeneity gives $G(\alpha_0)=G(\alpha_1)\cap\alpha_0$, against $(*)$. $\square$

The lemma is one theorem of ZFC with $d$ as a variable. So in ZFC the axioms of $T$ say the same under either form of the definition.

**Published input.** H. Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998), 803–893, [section 2, pages 816–817](https://arxiv.org/pdf/math/9811187#page=14), attributes the following to J. Baumgartner.

* Theorem 2.2, last clause: for $d\ge1$, below a $(d+1)$-subtle $\lambda$ there are $\lambda$ many $d$-ineffable cardinals.

I opened this paper and read the definitions and this statement. The definitions ask for an infinite cardinal and agree with the ones above. The paper gives no proof of the statement, and I have not checked it. It is used as a theorem of ZFC with $d$ as a variable. Nothing else is taken from the paper.

## B2. One theorem of ZFC

**Theorem B1 (ZFC).** For all $k,r,t\in\omega$ and all tests $A,B$: if there is a $(2k+2)$-subtle cardinal, then $W(k,r,t,A,B)$ holds in $\omega$.

This is one sentence, with $k,r,t,A,B$ bound by quantifiers inside it. The proof follows. Let $k,r,t\ge1$ and put $m=2k+1$. By the published input, with $d=m$, there is an $m$-ineffable $\kappa$ below the given $(2k+2)$-subtle cardinal. By Lemma B0, $\kappa$ is regular and uncountable.

**The full board.** Words are the elements of $\kappa^r$. Let $\mathcal M$ be the set of all strictly increasing partial maps from $\kappa$ to $\kappa$. By recursion on the height define

* $f_\mu(u)$ for $\mu\in\mathcal M$: the least of $h(u)$ and all first letters of $v_1$, where $v_1,\dots,v_t$ are words of height below $h(u)$ and $A$ accepts $u,v_i,f_\mu(v_i)$ with matching $\mu$;
* $g(u)$: the least of $h(u)$ and all first letters of $v_1$, where $v_i$ are as before, $\mu\in\mathcal M$ is *eligible* at $u$, that is $\operatorname{dom}\mu\subseteq u_1$, and $B$ accepts $u,v_i,g(v_i),f_\mu(u),f_\mu(v_i)$ with matching $\mu$.

Let $\mathfrak A$ be the structure with universe the disjoint union of $\kappa$ and $\mathcal M$. Its relations are the two sorts, the order of $\kappa$, the relation $\mu(p)=q$, the graphs of $(\mu,u)\mapsto f_\mu(u)$ and $g$ (of arities $r+2$ and $r+1$), and a well-order of the universe. This is a set with finitely many relations, and its language is an element of $V$. So satisfaction in $\mathfrak A$ is defined by one formula, with $r$ and the tests as parameters. Because of the well-order, the definable functions are Skolem functions. The set of elements definable from a set of parameters is an elementary submodel.

**Step 1. Indiscernibles over smaller ordinals.** *There is a set $S\subseteq\kappa$ that meets every closed unbounded set, such that the following holds. Let $1\le\ell\le m$, let $\vec a,\vec b$ be increasing $\ell$-tuples from $S$, let $\vec p$ be a finite tuple of ordinals below both $a_1$ and $b_1$, and let $\varphi$ be a formula. Then $\mathfrak A\models\varphi(\vec p,\vec a)$ if and only if $\mathfrak A\models\varphi(\vec p,\vec b)$.*

Proof. Let $c$ be an injection from pairs (formula with a marked number $\ell\le m$ of last variables, finite tuple of ordinals below $\kappa$) into $\kappa$. Let $C$ be the set of nonzero $\alpha<\kappa$ such that $c(\varphi,\vec p)<\alpha$ whenever all entries of $\vec p$ are below $\alpha$. It is closed, since a finite tuple below a limit of points of $C$ lies below one of them. It is unbounded, since $\kappa$ is regular and uncountable. For $\alpha_1<\dots<\alpha_m$ with $\alpha_1\in C$ let
$$
 F(\vec\alpha)=\{c(\varphi,\vec p):\ \vec p\text{ from }\alpha_1,\ \mathfrak A\models\varphi(\vec p,\alpha_1,\dots,\alpha_\ell)\}\subseteq\alpha_1,
$$
where $\ell$ is the number marked in $\varphi$. Let $F(\vec\alpha)=\emptyset$ if $\alpha_1\notin C$. Let $S_0$ be homogeneous for $F$ and meet every closed unbounded set, and let $S=S_0\cap C$. Then $S$ also meets every closed unbounded set, so it is unbounded. Given $\vec a,\vec b,\vec p,\varphi$, extend both tuples to $m$-tuples by later points of $S$. Let $\mu=\min(a_1,b_1)\in C$. Then $c(\varphi,\vec p)<\mu$, and homogeneity says that this code is in both values of $F$ or in neither. $\square$

**Step 2. Regular marks.** *Let $\sigma$ be a weak order type of $r$-words with $\ell\le m$ distinct letters. For increasing $\vec a\in S^\ell$ let $\sigma(\vec a)$ be the word of type $\sigma$ with letters $\vec a$. Then either $g(\sigma(\vec a))\ge a_1$ for all $\vec a$, or $g(\sigma(\vec a))$ is one constant, below $a_1$ for all $\vec a$.*

Proof. The truth of $g(\sigma(\vec a))<a_1$ does not depend on $\vec a$, by Step 1 without parameters. Suppose it is true. Given $\vec a,\vec b$ with $a_1\le b_1$, let $\xi=g(\sigma(\vec a))<a_1$. Use $\xi$ as a parameter in the formula $g(\sigma(\vec y))=\xi$. It holds at $\vec a$, so it holds at $\vec b$. $\square$

Choose $h_1<\dots<h_{2k+1}$ in $S$. Let $H$ be this set and $a=h_{k+1}$.

**Step 3. The copying map.** Let $N$ be the set of elements of $\mathfrak A$ definable from $H$. It is countable, and $N\prec\mathfrak A$. Let $T_N=N\cap\kappa$. Since $\kappa$ is regular and uncountable, $\sup T_N<\kappa$. Choose $h'_{k+1}<\dots<h'_{2k+1}$ in $S$ above $\sup T_N$, and put $h'_i=h_i$ for $i\le k$ and $a'=h'_{k+1}$. Let $N'$ be the set of elements definable from $H'$. Both $\vec h$ and $\vec h'$ are increasing $m$-tuples from $S$. By Step 1, sending the element defined by a formula from $\vec h$ to the element defined by the same formula from $\vec h'$ is a well-defined isomorphism $e:N\to N'$. Since $N$ and $N'$ are elementary in $\mathfrak A$,
$$
 \mathfrak A\models\varphi(\vec z)\iff\mathfrak A\models\varphi(e(\vec z))\qquad\text{for all }\vec z\text{ from }N.\tag{2}
$$
Let $J=e\upharpoonright T_N$. It is a strictly increasing map from $T_N$ to $\kappa$.

* **$J$ fixes every $\beta\in T_N$ below $a$.** Let $\theta(\vec h,z)$ define $\beta$. Consider the formula "$\beta$ is the element defined by $\theta$ from $h_1,\dots,h_k,y_1,\dots,y_{k+1}$", with parameters $\beta,h_1,\dots,h_k$. The parameters are below $a$, and $a<a'$. The formula holds at $(h_{k+1},\dots,h_{2k+1})$. By Step 1 with $\ell=k+1$ it holds at $(h'_{k+1},\dots,h'_{2k+1})$. So $e(\beta)=\beta$. Note that $\beta$ may lie above some of $h_1,\dots,h_k$. This is why these marks must be parameters.
* **$J(a)=a'>\sup T_N$.**
* **$J\in\mathcal M$**, since $\mathcal M$ contains all strictly increasing partial maps. Let $u\in T_N^r$. Then $J$ is eligible at $Ju$ if and only if $u_1\ge a$. Indeed, if $u_1\ge a$, then $J(u_1)\ge a'$ lies above $\operatorname{dom}J=T_N$. If $u_1<a$, then $J(u_1)=u_1<a$ and $a\in\operatorname{dom}J$.

The graph of $g$ is a relation of $\mathfrak A$. So by (2) we have $g(Ju)=J(g(u))$ for $u\in T_N^r$. Nothing similar is needed for the local scores $f_\mu$.

**Step 4. Finitely many data.** A *bundle* is a set $G^r$ with $G\subset\kappa$ finite. Choosing letters again from a word of the bundle leads to words of the same bundle. For a word $u$ let $\operatorname{fld}(u)$ be its set of letters, and for a family $D$ let $\operatorname{fld}D$ be the set of all letters in its words.

(a) *The outer family.* Start with the bundle $H^r$. For each word $u$ of a bundle with $g(u)<h(u)$ choose words $v_1,\dots,v_t$ and an eligible $\mu$ that attain $g(u)$. For $u\in T_N^r$ choose them in $N$, which is possible as $N\prec\mathfrak A$. Add the bundles $\operatorname{fld}(v_i)^r$. Their heights are below $h(u)$. So heights strictly decrease along this finitely branching tree, and by König's lemma it is finite. Let $D\subseteq T_N^r$ be the union of its bundles. It is finite and closed, contains $H^r$, and contains the chosen words for each of its members. Let $\mathcal M_0\subseteq N$ be the finite set of chosen matchings, together with the empty one.

(b) *The local families.* For each $\mu\in\mathcal M_0$ extend $D$ in the same way to a finite closed $E_\mu\subseteq T_N^r$ that contains, for each member $u$ with $f_\mu(u)<h(u)$, chosen words attaining $f_\mu(u)$. Choose them in $N$.

(c) *The local family of $J$.* Start with the bundle $(\operatorname{fld}D\cup J[\operatorname{fld}D])^r$. Extend it in the same way to a finite closed $E_J\subset\kappa^r$ that contains chosen words attaining $f_J(u)$ for each member $u$ with $f_J(u)<h(u)$. These words need not lie in $T_N^r$.

(d) *The source points.* For each $\mu\in\mathcal M_0$ that is ineligible at some $u\in D$, take such a $u$ with $u_1$ largest, and a pair $\mu(p)=q$ with $p\ge u_1$. By elementarity choose $p,q\in T_N$. Let $X\subset T_N$ be the finite set consisting of all letters of $D$ and of the $E_\mu$, all these $p,q$, and $T_N\cap\operatorname{fld}E_J$. No words are added for the new letters.

Put $x=J\upharpoonright X$ and $\mu_X=\mu\cap X^2$ for $\mu\in\mathcal M_0$. All values $g(u)$ with $u\in D$ are in $\operatorname{fld}D$, because each is $h(u)$ or a first letter of a chosen word. In the same way $f_\mu(u)\in\operatorname{fld}E_\mu$ for $u\in E_\mu$, and $f_J(u)\in\operatorname{fld}E_J$ for $u\in E_J$.

**Step 5. The source board.** Take the chain $X$, the outer family $D$, and the list of the $\mu_X$ with families $E_\mu$, for $\mu\in\mathcal M_0$. Equal maps with different families are permitted.

* *Eligibility on $D$ is right.* If $\mu$ is eligible at $u$, so is $\mu_X\subseteq\mu$. If $\mu$ is ineligible at $u\in D$, then $u_1\le p$ for the retained $p\in\operatorname{dom}\mu_X$, so $\mu_X$ is ineligible.
* *Local scores are right.* We claim that the score of $v\in E_\mu$ on the finite board is $f_\mu(v)$, by induction on the height. Each finite list is a list on the full board. All displayed points are in $\operatorname{fld}E_\mu\subseteq X$, so the incidences of $\mu_X$ and $\mu$ agree on them. Earlier scores agree by induction. So the finite minimum is at least $f_\mu(v)$. If $f_\mu(v)<h(v)$, the chosen list is present and gives equality.
* *Outer scores are right.* The same argument, with eligibility and local scores already right, gives the score $g(u)$ for $u\in D$.

So the marks $H$ are regular by Step 2, and $H^r\subseteq D$.

**Step 6. The target board.** Let $Y\subset\kappa$ be the finite set $X\cup x[X]\cup\operatorname{fld}E_J$. The map $x:X\to Y$ is strictly increasing, fixes the points of $X$ below $a$, and $x(a)=a'>\max X$. The target has the outer family $xD$, the copies $x\mu_X=\{(x(p),x(q)):\mu_X(p)=q\}$ with families $xE_\mu$, and the extra matching $y=x$ with the family $E_J\supseteq(\operatorname{fld}D\cup x[\operatorname{fld}D])^r$.

* *Scores of copies.* Since $x$ is an order isomorphism from $X$ to $x[X]$ and carries $\mu_X$ to $x\mu_X$, the local score of $xv$ for $x\mu_X$ is $x(f_\mu(v))$, for $v\in E_\mu$.
* *Scores of $y$.* If $p,q\in\operatorname{fld}E_J$, then $x(p)=q$ if and only if $J(p)=q$. Indeed if $J(p)=q$, then $p\in T_N\cap\operatorname{fld}E_J\subseteq X$. So by the induction used in Step 5 the local score of $w\in E_J$ for $y$ is $f_J(w)$.
* *Eligibility of $y$.* For $u\in D$, $y$ is eligible at $xu$ if and only if $u_1\ge a$, if and only if $J$ is eligible at $Ju=xu$ on the full board. The proof is the one for $J$ in Step 3, as $a\in X=\operatorname{dom}y\subseteq T_N$.

**Claim.** The new outer score $g'$ satisfies $g'(xu)=x(g(u))$ for all $u\in D$.

Proof by induction on $h(u)$. A member of $xD$ of height below $h(xu)$ is $xv$ with $v\in D$ and $h(v)<h(u)$. By the induction hypothesis $g'(xv)=x(g(v))$.

*At most.* If $g(u)=h(u)$, use the default $h(xu)=x(h(u))$. Otherwise take the chosen list $v_1,\dots,v_t$ and $\mu\in\mathcal M_0$. Then $x\mu_X$ is eligible at $xu$, and every displayed point and incidence is the $x$-image of the one in the source. So the list $xv_1,\dots,xv_t$ passes, and it nominates $x(g(u))$.

*At least.* Let a list $xv_1,\dots,xv_t$ pass at $xu$.

* With a copy $x\mu_X$: the whole situation is the isomorphic image of one in the source. So the list $v_1,\dots,v_t$ with $\mu_X$ passes at $u$ on the source board. By Step 5 its nomination is at least $g(u)$. Apply $x$.
* With $y$: then $J$ is eligible at $Ju$. The displayed points are letters of $xu$ and $xv_i$, the numbers $x(g(v_i))=J(g(v_i))=g(Jv_i)$, and the values $f_J(Ju)$, $f_J(Jv_i)$. All of them lie in $\operatorname{fld}E_J$, where the incidences of $y$ and $J$ agree. So on the full board $B$ accepts the list $Jv_1,\dots,Jv_t$ with the matching $J$ at $Ju$. Hence the nomination is at least $g(Ju)=J(g(u))=x(g(u))$. $\square$

Renumber $Y$ increasingly by natural numbers. All parts of the witness are then hereditarily finite, and its correctness is absolute. So $W(k,r,t,A,B)$ holds in $\omega$. This proves Theorem B1. $\square$

The last case is the point of the construction. The new competitor $y$ cannot lower a score, because $J$ was already a competitor on the full board, and elementarity has computed the score there.

## B3. From the theorem to soundness

Keep two things apart. In Theorem B1, $k$ is a variable of ZFC. In what follows $k$ is a number of the metatheory, which is PA, and $\bar k$ is its numeral.

* $T$ has for each number $d\ge1$ the axiom $A_d=\exists\kappa\,\mathrm{Sub}(\bar d,\kappa)$.
* $T$ is **not** claimed to prove $\forall d\,\exists\kappa\,\mathrm{Sub}(d,\kappa)$. So no $T$-proof of $\mathrm{XM}$ is claimed.

If the axioms of $T$ are written with $d$ separate variables for the tuples instead, then $A_d$ and the written-out axiom are equivalent in ZFC. The proof of this is built by a primitive recursion on $d$, so nothing changes below.

An arithmetic sentence is read in ZFC as a statement about $\omega$. Let $\mathrm{Pr}_T$ be the provability predicate of $T$. **$\Sigma^0_1$ soundness** of $T$ is the arithmetic sentence "every $\Sigma^0_1$ sentence provable in $T$ is true", with the usual truth definition $\mathrm{Tr}$ for $\Sigma^0_1$ sentences.

**Theorem B2 (PA).** If $T$ is $\Sigma^0_1$ sound, then $\mathrm{XM}$ holds. So both the Exact and the Cover form of Crossed Matchings hold.

Proof. Let $\pi$ be one fixed ZFC proof of Theorem B1. That $\pi$ is a ZFC proof is a finite fact, so PA proves it. We show in PA
$$
 \forall k,r,t,A,B\quad \mathrm{Pr}_T\big(\ulcorner W(\bar k,\bar r,\bar t,\bar A,\bar B)\urcorner\big).\tag{3}
$$
Let numbers $k,r,t,A,B$ be given. Form a $T$-proof as follows.

1. Write down $\pi$.
2. Instantiate its five universal quantifiers with the numerals of the given numbers. ZFC proves that these numerals denote elements of $\omega$. The result is "$\exists\kappa\,\mathrm{Sub}(2\cdot\bar k+2,\kappa)\to W(\bar k,\bar r,\bar t,\bar A,\bar B)$".
3. Let $d$ be the number $2k+2$. Add the ZFC proof of $\bar d=2\cdot\bar k+2$. Such a proof is found by a primitive recursion on $k$.
4. Add the single axiom $A_d$ of $T$.
5. Conclude $W(\bar k,\bar r,\bar t,\bar A,\bar B)$.

If the input is not proper, for instance if $k=0$, then $W$ is trivially provable. The map from $(k,r,t,A,B)$ to this proof is primitive recursive, and PA proves by induction that its value is a $T$-proof with the stated last line. This gives (3). Each such proof uses one subtlety axiom, and that axiom depends on $k$.

Each $W(\bar k,\dots)$ is a $\Sigma^0_1$ sentence. So soundness and (3) give $\forall k,r,t,A,B\ \mathrm{Tr}(\ulcorner W(\bar k,\bar r,\bar t,\bar A,\bar B)\urcorner)$. PA proves that $\mathrm{Tr}$ of this sentence is equivalent to $W(k,r,t,A,B)$, uniformly in the variables. Hence $\mathrm{XM}$. By B1 it gives Cover too. $\square$

**In ZFC with the single axiom** $U$: "for every positive integer $d$ there is a $d$-subtle cardinal", Theorem B1 gives $\mathrm{XM}$ directly.

# What is not shown

* **The published input of Part B.** One theorem of Baumgartner is used as printed in Friedman's paper. I did not check its proof. Friedman's paper *Subtle cardinals and linear orderings* treats the same cardinals. I did not open it and do not rely on it.
* **Converses.** Part A says nothing about a way from the original question back to Bids. Part B says nothing about a way from Crossed Matchings to soundness of $T$. The lower bound $\mathrm{Con}(T)$ in the source notes is not touched here.
* **No proof of XM in $T$.** Only its instances are shown to be provable in $T$.
* **Need for the hypotheses.** Nothing shows that $2k+2$ is the right degree for $2k+1$ marks.
* **The other arrows.** The steps from Rank to Selectors and from Selectors to Bids were read, not checked again.
* **Checks.** Part A has the finite check of section A6. Part B has no computation. Nothing here is Lean-checked. Two readers read the note before its revision. Nobody has read the repairs in Part B again.
  *Note by Claude (claude-opus-5-6), 2027-01-01:* the last sentence is out of date. A third reader has read the whole revised note; see the last section.

# Changes after review

Two readers read the first version of this note: [report a](../../../reviews/missing-ranks-and-xm/review-a.md) ("holds with repairs named") and [report b](../../../reviews/missing-ranks-and-xm/review-b.md) ("holds as written"). No step was found false, and no claim was withdrawn. Each remark is answered here.

1. **The definitions did not say "infinite cardinal"** (a, finding 1). Right, and the clause matters: without it each axiom of $T$ beyond ZFC would be trivially true, and Theorem B1 would not start. The clause and the meaning of "closed unbounded" are now in section B1. Lemma B0 is new. It proves that "infinite" and "regular uncountable" give the same notions.
2. **"Every such cardinal is subtle" was credited to Theorems 2.2 and 2.3, but needs Theorem 2.1** (a, finding 2; b, finding 1). Right. Friedman derives it from Theorems 2.1 and 2.2. The note used it only to know that $\kappa$ is regular and uncountable. Lemma B0 now proves that directly, so Theorems 2.1 and 2.3 are no longer used at all. Of Theorem 2.2 only the last clause is used.
3. **A matching $\mu$ was named at the end of Step 3 and not used** (a, finding 3; b, finding 2). Right. It is deleted. Only the equation for $g$ is used later, and the sentence now says so.
4. **The runs of item 3 in the check never had $n>r+2$** (a, finding 4). Right. Section A6 now says so, and the script has one more run with $n=r+3$. It agrees.

Theorem A and its proof are unchanged. In Part B the statements of Theorems B1 and B2 are unchanged, apart from the clause "infinite cardinal" in the definitions. Lemma B0 is the only new argument.

# Changes after the third reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/missing-ranks-and-xm/review-c.md). That reader went through the whole revised note before looking at the earlier reports. The verdict is "holds as written" for Theorem A, Lemma B0, Theorem B1 and Theorem B2, the last two assuming Baumgartner's theorem. Every remark listed above is closed.

No step of a proof was changed. The status and report lines were set, a dated note was added at the bullet "Checks", and there are two remarks.

* *On item 2 in the proof of Theorem B2.* Theorem B1 speaks of tests $A,B$. That $\bar A$ and $\bar B$ are tests for $\bar r,\bar t$ is a decidable property of the given numbers. So for a proper input ZFC proves it, and that proof can be computed from the input by a primitive recursion. It belongs to item 2.
* *On the first bullet of section A5.* The last step of the chain, from Bids to the original question, is Theorem A and is checked by a second reader. The steps from Rank to Selectors and from Selectors to Bids remain drafts.

The reader also tested the finite part of Part B, Steps 4 to 6, on small boards with a program of its own. It found no failure. Report c gives the numbers and the limits of that test.
