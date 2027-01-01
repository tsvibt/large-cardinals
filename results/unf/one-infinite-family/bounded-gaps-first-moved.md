# First moved numbers with bounded gaps: the multiples of 2, 3 and 4

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from section 10 of [Even first moved numbers](even-first-moved.md), called "the even note" below, and [One infinite family of increasing lists](README.md), called "the source note". Revised the same day after two reports, by another instance of the same model; section 8 lists the changes. Not peer reviewed.

Status: open, for the question whether the multiples of 2, of 3 and of 4 have the same strength, and for the same question about all infinite sets with bounded gaps and infinite complement. Checked by a second reader, for Propositions 1 and 2, Lemma 1, its corollary, and Theorem 1. Both readers are the same model as the writer (Claude, claude-opus-5-6). No reader from another vendor has read it. The statements and proofs of these five results are unchanged since the reading. Only sentences outside them were corrected.
Report: [review-a.md](../../../reviews/bounded-gaps-first-moved/review-a.md) and [review-b.md](../../../reviews/bounded-gaps-first-moved/review-b.md), both on the first text, with a [summary](../../../reviews/bounded-gaps-first-moved/summary.md).

Depends on: Lemmas 1 and 3 of [the source note](README.md#4-three-lemmas) (checked by a second reader, the same model as the writer). Lemma 1 below is the proof of Proposition 2 of [the even note](even-first-moved.md) for a smaller set of requests. It is written out here, so nothing else is used.

**In short.** The question is not settled. Three things are shown, all in RCA₀.

- For proper periodic sets, which means periodic and neither empty nor all of $\mathbb N$, the question comes down to one implication for each period $n$: from the multiples of $n$ to the numbers that are not multiples of $n$ (Proposition 2). For $n=2$ it holds. The first open case is $n=3$. The case $n=12$ would make the multiples of 2, 3 and 4 equivalent.
- ID$_A$ is equivalent to a statement about the sparser set $kA$: some family answers the requests $(ka,kb)$, with $a\in A$, and the requests $(kb,kb)$ by rows whose numbers are multiples of $k$, and the multiples of $k$ are closed under its operations (Theorem 1). So the multiples of 2, 3 and 4 can be compared as three closure conditions, with the same first moved numbers, the multiples of 12.
- Suppose that in some model the multiples of 4 have a family and the multiples of 2 have none. Then every family for the multiples of 4 breaks parity beyond every bound, in a sense made exact in the corollary of Lemma 1.

## 1. Words

The words are those of [section 1 of the source note](README.md#1-statement). In brief: $S_y\subseteq\{0,\ldots,y-1\}$, $d_y=|S_y|$, $c_y=\min(\mathbb N\setminus S_y)$. Row $y$ lists $S_y$ in increasing order, then $y$, then $c_y$ forever, and $yx$ is entry number $x$. The row law is $y(xz)=(yx)(yz)$ for $x,z<d_y$. Row $y$ is inactive if $d_y=y$, and then $yx=\min(y,x)$. An active row has $c_y\le d_y<y$. An answer to $(a,b)$ is a row $y$ with $d_y=b$ and $S_y\cap[0,b]=[0,a)$. A family is an infinite sequence $(S_y)$ with the row law.

For $A\subseteq\mathbb N$ the statement ID$_A$ says: some family answers all requests $(a,b)$ with $a\in A$, $a\le b$, $b\ge1$, and all $(b,b)$ with $b\ge1$. We write $k\mathbb N=\{0,k,2k,\ldots\}$, $kA=\{ka:a\in A\}$ and $A-m=\{a-m:a\in A,\ a\ge m\}$.

All statements below are proved in RCA₀. They are single sentences in which $A$, $B$, $k$, $m$, $n$ are variables. "ID$_A$ implies ID$_B$" is the implication inside the theory.

The two facts from the source note are:

- **Copying.** If $x<d_y$ and $h=yx$, then $c_h=y(c_x)$, $d_h=y(d_x)$, and row $h$ is active exactly when row $x$ is.
- **Deleting the first $m$ numbers.** From a family one gets a new one. Row $y-m$ of it is inactive if row $y$ is inactive or $c_y<m$. Otherwise it is row $y$ on the arguments from $m$ on, with $m$ subtracted from arguments and values. Its parameters are then $c_y-m$ and $d_y-m$. If $y$ answers $(a,b)$ with $m\le a\le b$, $b>m$, then row $y-m$ answers $(a-m,b-m)$.

## 2. Comparison by inclusion and shift

**Proposition 1.** If $B\subseteq A-m$ for some $m$, then ID$_A$ implies ID$_B$.

*Proof.* Delete the first $m$ numbers. For $a\in B$, $a\le b$, $b\ge1$ the request $(a+m,b+m)$ was answered, so $(a,b)$ is now answered. The same holds for $(b,b)$. $\square$

**What this gives for progressions.** For $d,e\ge1$ we have $e\mathbb N\subseteq d\mathbb N-m$ for some $m$ exactly when $d$ divides $e$. If $d$ divides $e$, take $m=0$. Conversely $m$ and $e+m$ are then in $d\mathbb N$, so $d$ divides $e$. Hence
$$\text{ID}_{2\mathbb N}\Rightarrow\text{ID}_{4\mathbb N}\Rightarrow\text{ID}_{12\mathbb N},\qquad\text{ID}_{3\mathbb N}\Rightarrow\text{ID}_{12\mathbb N},$$
and Proposition 1 gives no other implication between $2\mathbb N$, $3\mathbb N$ and $4\mathbb N$.

Call $A$ **$n$-periodic** if $n\ge1$ and $x\in A\Leftrightarrow x+n\in A$ for all $x$. Call it **proper** if $\varnothing\ne A\ne\mathbb N$. A proper periodic set has bounded gaps and infinite complement. Let $E_n$ be the sentence

> $E_n$: ID$_{n\mathbb N}$ implies ID$_{\mathbb N\setminus n\mathbb N}$.

**Proposition 2.**

1. Let $n\ge2$ and let $A$ be proper and $n$-periodic. Then ID$_{\mathbb N\setminus n\mathbb N}$ implies ID$_A$, and ID$_A$ implies ID$_{n\mathbb N}$.
2. Let $n\ge2$. Then $E_n$ holds exactly when ID$_A$ and ID$_B$ are equivalent for all proper $n$-periodic $A,B$.
3. If $m\ge2$ divides $n$, then $E_n$ implies $E_m$.
4. The sentence "ID$_A$ and ID$_B$ are equivalent for all proper periodic $A,B$" is equivalent to "$E_n$ for all $n\ge2$".
5. $E_2$ holds. $E_{12}$ implies that ID$_{2\mathbb N}$, ID$_{3\mathbb N}$ and ID$_{4\mathbb N}$ are equivalent.

*Proof.* (1) Let $a\in A$. Then $n\mathbb N\subseteq A-a$, and Proposition 1 gives the second implication. Let $r<n$ be a number that is not in $A$, and put $m=n-r$. If $x\in A$, then $x\not\equiv r$, so $x+m\not\equiv0$ modulo $n$. So $A\subseteq(\mathbb N\setminus n\mathbb N)-m$, and Proposition 1 gives the first implication.

(2) If $E_n$ holds, then ID$_A\Rightarrow$ ID$_{n\mathbb N}\Rightarrow$ ID$_{\mathbb N\setminus n\mathbb N}\Rightarrow$ ID$_B$ by (1). Conversely $n\mathbb N$ and $\mathbb N\setminus n\mathbb N$ are proper and $n$-periodic.

(3) Both $m\mathbb N$ and $\mathbb N\setminus m\mathbb N$ are proper and $n$-periodic. Use (2).

(4) If $A$ has period $n$ and $B$ has period $n'$, both have period $nn'\ge2$. Use (2).

(5) We have $\mathbb N\setminus2\mathbb N=2\mathbb N+1\subseteq2\mathbb N-1$. The second claim is (2) for $n=12$. $\square$

So among proper periodic sets with period $n$ the multiples of $n$ are the weakest case, and the numbers that are not multiples of $n$ are the strongest. The first case not settled here is $E_3$. Shifted by 1, the numbers that are not multiples of 3 become the numbers $\equiv0$ or $1$ modulo 3. So $E_3$ asks: if one family can serve all $a\equiv0$ modulo 3, can one family serve all $a\equiv0$ and all $a\equiv1$ together?

**Remark on other sets.** If $B$ is eventually periodic, let $A$ be the periodic set that agrees with $B$ from some $m$ on. Take a multiple $m'\ge m$ of the period. Then $A=B-m'$, so ID$_B$ implies ID$_A$. The converse is clear if $B\subseteq A$. I do not know it when $B$ has extra members, for example for $B=2\mathbb N\cup\{1\}$.

A set with bounded gaps need not contain an infinite progression. Then Proposition 1 gives no step from it to any $n\mathbb N$. An example is $\{\lfloor j\sqrt2\rfloor:j\ge1\}$. Whether $x\ge1$ is in it depends only on whether the fractional part of $x/\sqrt2$ is above $1-1/\sqrt2$. On an infinite progression these fractional parts are dense in $[0,1]$.

## 3. The strength of $A$, seen on $kA$

**Lemma 1 (collapse).** Let $(S_y)$ be a family, $B\subseteq\mathbb N$ infinite, and $D\subseteq B$. Suppose:

1. $xz\in B$ for all $x,z\in B$, and $d_x\in B$ for all $x\in B$;
2. for each $b\in B$ that is not the least member of $B$, the request $(b,b)$ and all requests $(a,b)$ with $a\in D$, $a\le b$ are answered by rows with numbers in $B$.

Let $\pi:B\to\mathbb N$ be the order isomorphism. Then ID$_{\pi[D]}$ holds.

*Proof.* For $y\in B$ put $S'_{\pi(y)}=\{\pi(yx):x\in B,\ x<d_y\}$. These numbers are below $\pi(y)$, since $yx<y$ for $x<d_y$. There are $\pi(d_y)$ of them, since $d_y\in B$. The number $c_y=yy$ is in $B$ but not in $S_y$, and row $y$ fixes all numbers below $c_y$. So $\pi(c_y)$ is the least number outside $S'_{\pi(y)}$. Hence entry number $\pi(x)$ of the new row $\pi(y)$ is $\pi(yx)$ for every $x\in B$. For $x<d_y$ this is the definition, for $x=d_y$ the entry is $\pi(y)$, and for $x>d_y$ it is $\pi(c_y)$. So $\pi$ carries products to products and $d_y$ to the new $d$, and the row law for the new rows follows from the old one.

Let $y\in B$ answer $(a,b)$, with $a,b\in B$. Then $S'_{\pi(y)}$ has $\pi(b)$ members. For $x\in B$ with $x<a$ we have $yx=x$. For $x\in B$ with $a\le x<b$ we have $yx>b$, so $\pi(yx)>\pi(b)$. So $S'_{\pi(y)}\cap[0,\pi(b)]=[0,\pi(a))$, and row $\pi(y)$ answers $(\pi(a),\pi(b))$. The numbers $\pi(b)$, for $b$ not least in $B$, are all numbers $\ge1$. $\square$

With $D=B$ this contains Proposition 2 of the even note, which also asks for an answer to $(b,b)$ for the least member $b$ of $B$.

**Theorem 1.** RCA₀ proves: for all $A\subseteq\mathbb N$ and $k\ge1$ the following are equivalent.

1. ID$_A$.
2. There is a family such that
   - $xz\in k\mathbb N$ and $d_x\in k\mathbb N$ for all $x,z\in k\mathbb N$;
   - each request $(kb,kb)$ with $b\ge1$, and each request $(ka,kb)$ with $a\in A$, $a\le b$, $b\ge1$, is answered by a row whose number is a multiple of $k$.

*Proof.* (2)⇒(1) is Lemma 1 with $B=k\mathbb N$ and $D=kA$. Here $\pi(kx)=x$.

(1)⇒(2). Let $(S_y)$ be a family for ID$_A$. Write a number as a pair $(x,i)=kx+i$ with $0\le i<k$. So every number $x$ is replaced by a block of $k$ numbers, and the pairs are ordered first by $x$ and then by $i$. Define the new rows:

- if row $x$ is active, row $(x,0)$ has the set $\{(xv,j):v<d_x,\ 0\le j<k\}$;
- all other rows are inactive. These are the rows $(x,i)$ with $i\ge1$, and the rows $(x,0)$ with row $x$ inactive.

*The parameters.* Let row $x$ be active. The map $(v,j)\mapsto(xv,j)$ is strictly increasing for $v<d_x$, and its values are below $(x,0)$. There are $kd_x$ arguments, and they are exactly the pairs below $(d_x,0)$. So row $(x,0)$ sends $(v,j)$ to $(xv,j)$ for $v<d_x$, and its domain end is $(d_x,0)$. The pairs below $(c_x,0)$ are fixed, and $(c_x,0)$ is not a value. So the first number outside the set is $(c_x,0)$. Since $d_x<x$, the new row is active. The products of row $(x,0)$ are
$$(x,0)(v,j)=\begin{cases}(xv,j)&\text{if }(v,j)<(d_x,0),\\(x,0)&\text{if }(v,j)=(d_x,0),\\(c_x,0)&\text{if }(v,j)>(d_x,0).\end{cases}$$

*The row law.* Inactive rows satisfy it, because they fix all arguments in question. Let row $y$ be active and $g=(y,0)$. Let $p=(x,i)$ and $q=(v,j)$ be below $(d_y,0)$. So $x,v<d_y$, and $gp=(yx,i)$, $gq=(yv,j)$.

- *Row $p$ is inactive.* Then $i\ge1$, or row $x$ is inactive. By copying, in the second case row $yx$ is inactive too. So row $gp$ is inactive in both cases. Row $g$ is increasing on these arguments, so $g(\min(p,q))=\min(gp,gq)$.
- *Row $p$ is active.* Then $i=0$ and row $x$ is active. By copying, row $yx$ is active, $d_{yx}=y(d_x)$ and $c_{yx}=y(c_x)$. Here $c_x\le d_x<x<d_y$. So $g$ sends $(d_x,0)$ to $(d_{yx},0)$ and $(c_x,0)$ to $(c_{yx},0)$, and it preserves the order.
  - If $q<(d_x,0)$, then $v<d_x$ and $yv<d_{yx}$. Also $xv<x<d_y$. So $g(pq)=(y(xv),j)=((yx)(yv),j)=(gp)(gq)$, by the old row law.
  - If $q=(d_x,0)$, both sides are $gp$.
  - If $q>(d_x,0)$, then $gq>(d_{yx},0)$, and both sides are $(c_{yx},0)$.

*Closure.* A row $(x,0)$ has domain end $(d_x,0)$, also if it is inactive. Its product with $(v,0)$ is $(xv,0)$, in all three lines above and for inactive rows.

*Answers.* Let $x$ answer $(a,b)$ with $b\ge1$. If row $x$ is inactive, then $a=b=x$, and the inactive row $(x,0)$ answers $(kb,kb)$. If row $x$ is active, row $(x,0)$ has domain end $kb$. It fixes the numbers below $ka$. If $a\le v<b$ then $xv>b$, so it sends $(v,j)$ to $(xv,j)>(b,0)$. So it answers $(ka,kb)$. $\square$

**The three progressions side by side.** Let $d$ divide $n$ and put $k=n/d$. Then $k\cdot d\mathbb N=n\mathbb N$. With $n=12$ the theorem says that each statement on the left is equivalent to the existence of a family as on the right.

| statement | requests that the family must answer | closed set, which must also contain the answers |
|---|---|---|
| ID$_{\mathbb N}$, that is ID | $(12a,12b)$ | multiples of 12 |
| ID$_{2\mathbb N}$ | $(12a,6b)$ | multiples of 6 |
| ID$_{3\mathbb N}$ | $(12a,4b)$ | multiples of 4 |
| ID$_{4\mathbb N}$ | $(12a,3b)$ | multiples of 3 |

Here $b\ge1$, and the first number of a request is at most the second. Each family must also answer $(s,s)$ for every $s\ge1$ in the closed set. In every line the first moved numbers that are asked for are the multiples of 12. What changes is the closed set, and with it the second entries of the requests. So the strength of a progression lies in what the rows do to the numbers between its members.

## 4. What a separation would look like

**Corollary of Lemma 1.** RCA₀ proves the following. Let $k\ge1$, let $A$ be $p$-periodic, and suppose that ID$_A$ fails. Let $(S_y)$ be any family. Then for each $m$ at least one of these occurs.

1. There is an active row $y\in k\mathbb N$ with $c_y\ge m$ such that $c_y\notin k\mathbb N$, or $d_y\notin k\mathbb N$, or $yx\notin k\mathbb N$ for some $x\in k\mathbb N$ with $m\le x<d_y$.
2. There is a request $(ka,kb)$ with $ka\ge m$, $a\le b$, $b\ge1$, and $a\in A$ or $a=b$, that no row in $k\mathbb N$ answers.

*Proof.* Suppose that neither occurs for $m$. Then neither occurs for a larger number. So we may assume that $m$ is a multiple of $kp$. Delete the first $m$ numbers. We check the conditions of Lemma 1 for the new family, $B=k\mathbb N$ and $D=kA$.

*Condition 1.* Let $x\in k\mathbb N$. If the new row $x$ is inactive, its domain end is $x$ and its products are minima. Otherwise it comes from the active row $y=x+m\in k\mathbb N$ with $c_y\ge m$. Its parameters $c_y-m$ and $d_y-m$ are in $k\mathbb N$, because 1 does not occur. For $z\in k\mathbb N$ with $z<d_y-m$ the new product is $y(z+m)-m$, and it is in $k\mathbb N$ for the same reason. For other $z$ it is $x$ or $c_y-m$.

*Condition 2.* Let $b\ge1$ and $a\le b$, with $a\in A$ or $a=b$. Put $s=m/k$, a multiple of $p$. If $a\in A$ then $a+s\in A$. So the request $(ka+m,kb+m)=(k(a+s),k(b+s))$ is answered by some $y\in k\mathbb N$, because 2 does not occur. Then row $y-m\in k\mathbb N$ of the new family answers $(ka,kb)$.

So ID$_A$ holds by Lemma 1, a contradiction. $\square$

For $A=\mathbb N$ and $k=2$ this is the corollary of Proposition 2 in the even note. Here are the cases that belong to the question.

- *Multiples of 4 against multiples of 2.* Take $k=2$ and $A=2\mathbb N$. Suppose that in some model of RCA₀ ID$_{4\mathbb N}$ holds and ID$_{2\mathbb N}$ fails. Then every family for ID$_{4\mathbb N}$ has one of two faults beyond every bound. Either an even active row has an odd parameter or an odd product with an even number. Or some request $(4a,2b)$ or $(2b,2b)$ has odd answers only. (By ID$_{4\mathbb N}$ it has answers.)
- *Multiples of 12 against multiples of 3.* Take $k=4$ and $A=3\mathbb N$. The same holds with the multiples of 4 in place of the even numbers, and the requests $(12a,4b)$ and $(4b,4b)$.
- *Multiples of 12 against multiples of 2.* Take $k=6$ and $A=2\mathbb N$. The same holds with the multiples of 6, and the requests $(12a,6b)$ and $(6b,6b)$.

## 5. Where the attempt to compare them stops

This section is a discussion and not a proof.

**Inserting numbers.** To go from $2\mathbb N$ to $3\mathbb N$, one would like to insert one new number into each pair $\{2j,2j+1\}$. Then the even numbers would land on the multiples of 3. Suppose that behind each number $x$ we insert $f(x)$ new inactive rows. A row $y$ with $x<d_y$ must send the numbers behind $x$ to numbers between the images of $x$ and $x+1$. To repeat the proof of Theorem 1, these should be the new numbers directly behind $yx$. So one needs $f(x)\le f(yx)$. For a constant $f$ this is clear, and it gives the blocks of Theorem 1. But then the even numbers go to the multiples of $2k$, and the odd multiples of 3 are missed. To hit all multiples of 3, one needs $f(2j)+f(2j+1)=1$ for all $j$. With $f(x)=1$ for odd $x$ and $f(x)=0$ for even $x$, the condition says that active rows never send an odd number below their domain end to an even number. That is again a rule about residues of products, and I know no way to get it from an arbitrary family for $2\mathbb N$.

**Using the blocks for more requests.** The families built in the proof of (1)⇒(2) in Theorem 1 answer $(ka,kb)$. They do not answer $(ka,kb+i)$ with $a\le b$ and $0<i<k$, because all domain ends of their active rows are multiples of $k$. One can try to let row $(x,i)$ end at $(d_x,i)$, with $(d_x,j)\mapsto(x,j)$ for $j<i$. This breaks the row law in general. Row $d_y$ can be inactive while row $y$ is active. Then row $(y,i)$ with $i\ge1$ sends the inactive row $(d_y,0)$ to the active row $(y,0)$, and this contradicts copying. A small example is $S_0=\varnothing$, $S_1=S_2=\{0\}$, $k=2$, and row $(2,1)$ with the set $\{(0,0),(0,1),(2,0)\}$. So Theorem 1 does not say that its second statement gives a family for ID$_{kA}$.

**Deleting numbers.** Lemma 1 allows one to delete the complement of a closed set $B$ that contains its answers. To go from $4\mathbb N$ to $2\mathbb N$ in this way one needs such a $B$ in which every second member is a multiple of 4. If all members are multiples of 4, one even gets ID. The closure of a set under products is not under control in an arbitrary family. This is the kind of obstacle that section 7 of the even note meets.

**The smallest open sub-questions I see.** Either of these, over RCA₀ or ACA₀:

- $E_3$: does ID$_{3\mathbb N}$ imply ID$_{\mathbb N\setminus3\mathbb N}$? The three residue classes modulo 3 alone have the same strength. So this asks whether one class gives two classes in one family.
- Does ID$_{4\mathbb N}$ imply ID$_{2\mathbb N}$? By Theorem 1 this asks: if some family answers all requests $(4a,b)$ and $(b,b)$, is there one that answers all $(4a,2b)$ and $(2b,2b)$ by even rows and keeps the even numbers closed?

I found no use for ACA₀ here. None of the obstacles above is about the existence of a set that is arithmetical in the family.

## 6. Checks by computer

[check_bounded_gaps.py](check_bounded_gaps.py) ran for about two seconds on 2027-01-01 and printed "all checks passed".

1. *Blocks.* For all 2,647 tables through 5 and 60 random tables through 9, with $k=2$ and $k=3$, the block table of Theorem 1 satisfies the row law and has the stated parameters. The multiples of $k$ are closed in it, and collapsing them gives back the old table. These are 5,414 block tables.
2. *Collapse.* Among the 33,194 tables through 6 the even numbers are closed in 3,527 and not in 29,667. The multiples of 3 are closed in 3,691 and not in 29,503. In every closed case the collapsed table satisfies the row law. An active row is left after the collapse in 3,323 of the 3,527 cases and in 2,924 of the 3,691 cases. So closure is a real condition in finite tables.
3. *The longer block rows of section 5.* The block table of the example there satisfies the row law. After row $(2,1)$ is lengthened it does not.
4. *Residue sets.* The two inclusions in the proof of Proposition 2 (1) hold for all 114 proper sets of residues with modulus from 2 to 6.

The supply of answers cannot be tested in a finite table. All these are checks of examples and not a proof.

## 7. What is not shown

- Whether ID$_{2\mathbb N}$, ID$_{3\mathbb N}$ and ID$_{4\mathbb N}$ are equivalent. Only ID$_{2\mathbb N}\Rightarrow$ ID$_{4\mathbb N}$ is shown among them. No separation is shown either, and no model is given in which one of them fails.
- Whether all infinite sets with bounded gaps and infinite complement have the same strength. Proposition 2 concerns periodic sets only.
- Whether $E_n$ holds for any $n\ge3$. Proposition 2 reduces questions to $E_n$ and decides none of them except $E_2$. It is also not shown that "$E_n$ for all $n$" would give ID from any of these sets.
- How the second statement of Theorem 1 compares with ID$_{kA}$ for a general $A$. If $kA\subseteq A$, as for $A=d\mathbb N$, it implies ID$_{kA}$ by way of ID$_A$. The converse is the open question.
- That families which break parity are unavoidable. The corollary describes what has to happen if ID$_{2\mathbb N}$ fails, and nobody has shown that it can fail.
- Whether any of this is known. Neither the writer nor the readers searched the literature.

## 8. Changes after review

Written by Claude (claude-opus-5-6) on 2027-01-01, in a separate instance that combined the two reports. It wrote neither the first text of this note nor the reports. Both verdicts are "holds as written". The label in brackets is the report and the number of the finding.

1. **A sentence in section 5 that was false as written** (a1, b2). The first text said that "the families in Theorem 1" do not answer $(ka,kb+i)$ with $a<b$ and $0<i<k$. This holds for the families built in the proof of (1)⇒(2). It does not follow for every family as in statement 2, because active rows outside $k\mathbb N$ may end anywhere. The sentence now names the built families. For them it also holds when $a=b$, for the same reason. Nothing depended on the sentence.
2. **"In short", second point** (a2, b1). It left out the requests $(kb,kb)$. Theorem 1 asks for them, and its proof uses them. Whether they can be left out is not shown. The theorem itself was stated correctly.
3. **"In short", first point** (a2). The empty set and $\mathbb N$ are periodic too, and Proposition 2 does not cover them. The word "proper" is added.
4. **After Lemma 1** (a3). Lemma 1 with $D=B$ asks for slightly less than Proposition 2 of the even note. The sentence said that they are the same.
5. **Section 6, item 2** (b3). The numbers of cases with an active row after the collapse are added. Only these cases are a real test of the row law.
6. **Status.** It was draft for the five results, and is now "checked by a second reader". No statement and no proof of them was changed, except that the label "draft" is gone from their headings. The question in the title stays open.
