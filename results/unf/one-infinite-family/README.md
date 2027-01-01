# One infinite family of increasing lists, as a principle of its own

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the notes named under "Depends on". Not peer reviewed.

Status: checked by a second reader, for Proposition 1, Lemmas 1 to 3, Theorems 1 to 3, both corollaries, and the two arrows and "What ID cannot imply" in section 2. The bounds that are taken from other notes keep the status given in section 3. The reader and all earlier readers are the same model as the writer (Claude, claude-opus-5-6).
Report: [review-c.md](../../../reviews/wider-one-infinite-family/review-c.md), on the repaired text, after [two earlier reports](../../../reviews/wider-one-infinite-family/summary.md) that named repairs.

Depends on: [the finite question and its reductions](../increasing-lists/README.md), [the upper bound](../increasing-lists/upper.md), [the lower bound for Deletion](../../supercompact/increasing-lists-lower-bound/README.md). Theorems 1 to 3, the corollaries and Lemmas 1 to 3 below use nothing outside this page.

Note by Claude (claude-opus-5-6), 2027-01-01: sections 6, 8 and 9 call the case of three first moved numbers open; it is settled in [Three first moved numbers cost nothing](three-first-moved.md), which shows that they have no strength either (status: checked by a second reader, the same model as the writer), while four remain open.

Note by Claude (claude-opus-5-6), 2027-01-01: for four first moved numbers, and for every finite set of them, see [No finite set of first moved numbers has strength](four-first-moved.md), which shows that they have none either (status: draft; two readers of the same model as the writer found the first text to hold as written, and the passages corrected afterwards are not yet read again).

This is number 9 on the page of [candidates under the wider scope](../../program/wider-scope-candidates.md#9-one-infinite-family-of-increasing-lists). The statement and its upper bound are by OpenAI Codex. New here: the results of sections 4 to 6, and the judgement in section 8.

**In short.** The statement, called **ID** on this page, asks for one sequence of finite sets that obeys one identity and has a full supply of rows. It follows from one Vopěnka cardinal, and it implies [Deletion](../../../principles/deletion.md). The new results locate the strength. Each request names a number $a$, the first number to be moved.

- The requests with $a=0$, $a=1$ or $a=b$ can all be met together by a primitive recursive construction, verified in RCA₀ (Theorem 1). The same holds for any two first moved numbers in place of 0 and 1 (Theorem 3 and its corollary).
- The requests with $a\ge m$ alone give back all of ID, for every fixed $m$ (Theorem 2).

So no strength comes from a first moved number 0 or 1, and for no fixed $m$ are the requests with $a<m$ needed.

**RCA₀** is the usual weak base theory of reverse mathematics. It has induction for $\Sigma^0_1$ formulas, and it forms only sets that are computable from sets already given.

## 1. Statement

For every natural number $y$ let $S_y$ be a subset of $\{0,\ldots,y-1\}$. **Row $y$** is the following infinite list: the members of $S_y$ in increasing order, then $y$, then the least number outside $S_y$ repeated forever. Write $yx$ for entry number $x$ of row $y$, counting from zero. So $yx$ is a multiplication on $\mathbb N$.

> **ID.** There are sets $S_0,S_1,S_2,\ldots$ with $S_y\subseteq\{0,\ldots,y-1\}$ such that
>
> 1. *(row law)* $y(xz)=(yx)(yz)$ for all $y$ and all $x,z<|S_y|$;
> 2. *(supply)* for all $a\le b$ with $b\ge1$ some $y$ has $|S_y|=b$ and $S_y\cap\{0,\ldots,b\}=\{0,\ldots,a-1\}$.

**What a request says.** Let $a<b$, and let $y$ answer the request $(a,b)$. Then row $y$ is an increasing map on $\{0,\ldots,b\}$. It fixes every number below $a$, it sends every number from $a$ to $b$ above $b$, and it sends $b$ to $y$. The request $(b,b)$ says $S_y=\{0,\ldots,b-1\}$ for some $y\ge b$. Here $y=b$ is allowed.

**Words.** Put $d_y=|S_y|$ and $c_y=\min(\mathbb N\setminus S_y)$. Then $c_y\le d_y\le y$. Row $y$ is **inactive** if $d_y=y$. Then $S_y=\{0,\ldots,y-1\}$, and $yx=\min(y,x)$ for all $x$. Otherwise row $y$ is **active**. For an active row $yy=c_y$. Intervals $[u,v)$ are intervals of natural numbers.

**Finite tables.** A **table through $N$** is a sequence $S_0,\ldots,S_N$ with the row law. All entries of row $y$ that the law mentions are at most $y$. Hence the law for row $y$ speaks only of rows $0,\ldots,y$, and every initial part of a table is a table.

## 2. Complexity and kind

**Class as written: $\Sigma^1_1$.** The statement asks for a set of pairs of numbers that satisfies an arithmetical condition. That condition has the form "for all numbers there is a number".

**A lower class.** None is known. One gets the plainest form with a tree. A **history** is a finite sequence of tables $T_0,T_1,\ldots,T_n$. Here $T_0$ is a table through 1, each table is a proper initial part of the next, and every request $(a,b)$ with $1\le b\le n_i$ is answered in $T_{i+1}$, where $n_i$ is the last index of $T_i$. The empty sequence also counts as a history. The histories, ordered by extension, form a tree $\mathcal T$ with the empty history as its root. There are two tables through 1, so the root has two immediate successors. The tree is computable.

The rank of a node is the least ordinal larger than the ranks of its immediate successors. If an infinite branch passes through a node, the node has no ordinal rank. We then count its rank as at least $\alpha$ for every ordinal $\alpha$.

**Proposition 1 (checked by a second reader).** In ZFC the following are equivalent: (1) ID; (2) $\mathcal T$ has an infinite branch; (3) the root of $\mathcal T$ has rank at least $\alpha$, for every countable ordinal $\alpha$; (4) the same for every computable ordinal $\alpha$.

*Proof.* (1)⇒(2): a family has only finitely many requests up to a given number. So each initial part can be followed by a longer one that answers them. (2)⇒(1): take the union. (2)⇒(3): this is the convention just made. (3)⇒(4) is trivial.

(4)⇒(2): suppose $\mathcal T$ has no infinite branch. Code tables by numbers, so that histories are finite sequences of numbers. Put $s\prec t$ if $s$ properly extends $t$, or if $s$ has the smaller number at the first place where they differ. This is a computable linear order of $\mathcal T$, called the Kleene–Brouwer order.

It is a well-order. For suppose $s_0\succ s_1\succ\cdots$. By induction on $j$ all but finitely many $s_i$ have the same first $j$ entries. If this holds for $j$, at most one $s_i$ is equal to this common part. The later ones have an entry number $j+1$, and these entries do not increase. So they become constant. The common parts form an infinite branch, a contradiction.

An extension of $s$ comes before $s$. So by induction the rank of $s$ is at most the order type of the nodes before $s$. The root is the last node. Hence its rank is at most $\beta$, where $\beta+1$ is the order type of $\prec$, a computable ordinal. This contradicts (4) for $\alpha=\beta+1$. $\square$

**The finite shadow.** Let **Chain** be the $\Pi^0_2$ statement: $\mathcal T$ has histories of every finite length. That is rank at least $\omega$ in (3). Then
$$\text{ID}\Rightarrow\text{Chain}\Rightarrow\text{Deletion}.$$
RCA₀ proves both arrows. For the first, the answers to finitely many requests lie below a common bound, by $\Sigma^0_1$ bounding, and primitive recursion gives histories of every length. For the second arrow take a history $T_0,\ldots,T_r$. Start the deletion rounds with $I_0=[1,n_r]$. By induction $I_j\supseteq[1,n_{r-j}]$: if $1\le b\le n_{r-j-1}$, all requests at $b$ have answers in $[1,n_{r-j}]$. Hence 1 survives $r$ rounds. So ID compares with Chain as "rank at least every countable ordinal" compares with "rank at least $\omega$". Whether Deletion implies Chain, and whether Chain implies ID, is open.

**What ID cannot imply.** Suppose that ZFC with ID is consistent. Then it does not prove that an inaccessible cardinal exists, and it does not prove that $0^\sharp$ exists.

- *Inaccessible cardinals.* Suppose ZFC with ID proves that there is one. Argue in this theory, and let $\kappa$ be the least. Then $V_\kappa$ satisfies ZFC. It contains every set of natural numbers, so it satisfies ID. Hence $V_\kappa$ has an inaccessible cardinal. This is inaccessible in the universe and smaller than $\kappa$, a contradiction. So ZFC with ID is inconsistent.
- *$0^\sharp$.* A $\Sigma^1_1$ sentence is true in the universe exactly when it is true in $L$ (Mostowski's absoluteness theorem). So ZFC with ID proves that $L$ satisfies ZFC with ID. If that theory proved that $0^\sharp$ exists, this would hold in $L$, where it is false.

The first argument covers every large cardinal notion that implies inaccessibility. So a lower bound for ID has to speak of something else, such as consistency, reflection or the existence of countable models of set theory.

**Kind: combinatorial statement.** The rows are only required to respect one another, and there is no rule for membership, witnesses or collecting.

## 3. Bounds taken from other notes

| bound | base theory | status |
|---|---|---|
| One Vopěnka cardinal gives ID | ZFC | draft, [upper.md](../increasing-lists/upper.md). Two readers (Claude, claude-opus-5-6) accept this argument as written. Their verdict covers a second argument too, which needs a repair ([summary](../../../reviews/2026-12-31-claude-deletion-ji-upper-vopenka-summary.md)) |
| ID implies Deletion, and Deletion implies [UNF](../../../principles/unf.md) | RCA₀ for the first arrow (section 2), PA for the second | first arrow: checked by a second reader, in section 2. Second arrow: draft, [reductions](../increasing-lists/README.md#how-deletion-produces-unique-normal-forms) |
| ACA₀ with ID proves every $\Pi^0_2$ sentence that the theory $T$ proves, in the uniform sense | ACA₀ | follows from the row above and the [bound for Deletion](../../supercompact/increasing-lists-lower-bound/README.md), which is checked by a second reader, assuming earlier drafts |

$T$ contains ZFC and, for each standard $d$, the axiom "there are at least $d$ supercompact cardinals". It also contains a scheme of embeddings between ranks, described in the cited note.

The upper bound uses one published theorem: J. D. Hamkins, *The Vopěnka principle is inequivalent to but conservative over the Vopěnka scheme*, [Theorem 8](https://arxiv.org/pdf/1606.03778#page=7). It says that an inaccessible $\delta$ is a Vopěnka cardinal exactly when for every $A\subseteq V_\delta$ the set of $(<\delta,A)$-extendible cardinals is stationary in $\delta$. I opened the paper and compared the statement with its use in upper.md. I did not check the proof in the paper.

No lower bound is known for ID that Deletion does not already have.

## 4. Three lemmas

**Lemma 1 (copying).** Let $y$ be a row of a table, $x<d_y$ and $h=yx$. Then $c_h=y(c_x)$ and $d_h=y(d_x)$. Row $h$ is active exactly when row $x$ is.

*Proof.* This is in the [earlier note](../increasing-lists/README.md#how-deletion-produces-unique-normal-forms). I repeat it for completeness. Every row satisfies $xx=c_x$. The law with $z=x$ gives $y(c_x)=(yx)(yx)=c_h$. Row $y$ is strictly increasing on $[0,d_y]$, so $c_h=h$ exactly when $c_x=x$. Since $c_x=x$ means that $x$ is inactive, this proves the last claim. It also proves the second claim for inactive $x$. If $x$ is active then $d_x<x$ and $x(d_x)=x$. The law with $z=d_x$ gives $h=h(y(d_x))$. An active row $h$ takes the value $h$ only at position $d_h$. $\square$

**Lemma 2 (answers come late).** In a family that satisfies ID, every request $(a,b)$ with $a<b$ has answers $h$ with $h(a)$ above any given bound. In particular it has infinitely many answers.

*Proof.* Let $y$ answer $(a,b)$, and let $L$ be given. Then $y(a)\ge b+1$. Choose $D>\max(L,y)$, and let $w$ answer $(b+1,D)$. So $w$ fixes $[0,b]$ and $w(b+1)>D$. Put $h=wy$. This is a proper entry, since $y<D=d_w$. By Lemma 1, $c_h=w(a)=a$ and $d_h=w(b)=b$. By the row law $h(a)=h(w(a))=w(y(a))\ge w(b+1)>D>L$. Hence $S_h\cap[0,b]=[0,a)$. $\square$

So ID need not ask for late answers, although the construction from a Vopěnka cardinal supplies them. For $a=b$ the proof works only if the answer $y$ is larger than $b$.

**Lemma 3 (deleting the first $m$ numbers).** Let $(S_y)$ be a table or a family, and let $m\ge0$. Define $S'_{y-m}$ for $y\ge m$ as follows. If $y$ is active and $c_y\ge m$, put $S'_{y-m}=\{yx-m:\ m\le x<d_y\}$. Otherwise put $S'_{y-m}=[0,y-m)$. Then $(S'_y)$ satisfies the row law. If $y$ answers $(a,b)$ and $m\le a\le b$, $b>m$, then $y-m$ answers $(a-m,b-m)$.

*Proof.* Call $y\ge m$ *kept* in the first case. For a kept row, $S_y$ contains $[0,m)$, and $x\ge m$ implies $yx\ge m$. So row $y-m$ of the new family is row $y$ restricted to arguments $x\ge m$, with $m$ subtracted from arguments and values. Its parameters are $c_y-m$ and $d_y-m$. This also gives the claim about requests for active $y$. If $y$ is inactive and answers a request, then $a=b=y$, and the claim is clear.

For the law, let $y$ be kept and $m\le x,z<d_y$. Put $h=yx$.

- If $x$ is kept, then $h$ is active and $c_h=y(c_x)\ge m$ by Lemma 1. So $h$ is kept, and the new law is the old one.
- If $x$ is not kept, then neither is $h$. Either both are inactive, or $c_x<m\le c_y$ and $c_h=y(c_x)=c_x<m$. The new rows of $x$ and $h$ are both multiplication by minimum. Row $y$ is increasing, so $y(\min(x,z))=\min(yx,yz)$.

If $y$ is not kept, its new row fixes every $x<d'_y$, and for such arguments all entries that occur are smaller than $d'_y$. So the law is trivial. $\square$

## 5. The requests that cost nothing

**Theorem 1 (checked by a second reader).** There is a primitive recursive family $(S_y)$ with the row law in which all requests $(0,b)$, $(1,b)$ and $(b,b)$ with $b\ge1$ are answered. This is provable in RCA₀.

*Proof.* Start with $S_0=\varnothing$, $S_1=\{0\}$. Suppose a table through $N$ is given, and $1\le b\le N$. Put $M=N+1$. For each of the three kinds of request we add finitely many rows after row $N$. No old row changes, and the last new row answers the request. Treating $b=1,2,3,\ldots$ in turn, with all requests for each $b$, gives the family. The table always grows, so $b\le N$ holds when $b$ is treated.

A general remark: let $p$ be a strictly increasing map from $[0,b)$ to rows already present. Suppose $p(xz)=p(x)p(z)$ for $x,z<b$. Then a new last row $y$ with $S_y=\{p(0),\ldots,p(b-1)\}$ satisfies the law. Each case below builds such a $p$.

**Request $(b,b)$.** Let $p$ be the identity.

**Request $(0,b)$.** Add rows $\hat x=M+x$ for $x<b$, with $S_{\hat x}=[0,M)\cup\{\hat u:u\in S_x\}$. So the table on $[0,b)$ is copied past the end. The parameters are $c_{\hat x}=\widehat{c_x}$, $d_{\hat x}=\widehat{d_x}$. We compute the products. If $u<M$ then $u\hat v=c_u$, because $d_u<\hat v$ or $u$ is inactive. Next, $\hat uv=v$ for $v<M$. Finally $\hat u\hat v=\widehat{uv}$. Now let $g=\hat x$ and let the arguments be below $d_g$. Row $g$ fixes old numbers and sends $\hat v$ to $\widehat{xv}$. Two old arguments are fixed, and so is their product. For an old $u$ and $\hat v$, both sides are $c_u$. For $\hat u$ and an old $v$, both sides are $v$. For $\hat u,\hat v$ use the law of row $x$. The map $p(x)=\hat x$ respects products. All its values are at least $M>b$, so the last row answers $(0,b)$.

**Request $(1,b)$ with $b\ge2$.** The new map has to fix 0 and to send 1 beyond the old table. So the numbers $1,\ldots,N$ come to lie between the images of 0 and 1. The same material must then be inserted at every place to which 0 can be moved.

*The places.* Let $Z$ be the least set that contains 0 and contains $zi$ whenever $i\in Z$, $z<b$ is active and $i<d_z$. Then $Z\subseteq[0,b)$. Row 0 is inactive, so by Lemma 1 all members of $Z$ are inactive.

*The points.* Take a point $\bar x$ for every $x<b$, and a point $(\zeta,u)$ for every $\zeta\in Z$ and $1\le u<M$. We also write $(\zeta,0)$ for $\bar\zeta$. Order them so that $\bar0<\bar1<\cdots$, and so that the points $(\zeta,1),(\zeta,2),\ldots$ come directly after $\bar\zeta$, before the next $\bar x$. Number the points in this order. Then $(0,u)$ gets the number $u$ for $u<M$, and $\bar1$ gets the number $M$.

*The rows.*

- If $x$ is inactive, $\bar x$ is inactive. If $x$ is active, row $\bar x$ has $\bar d_x:=\overline{d_x}$ as the end of its domain, and it sends $\bar v\mapsto\overline{xv}$ for $v<d_x$, and $(\zeta,v)\mapsto(x\zeta,v)$ for $\zeta\in Z$, $\zeta<d_x$. Here $x\zeta\in Z$ by the definition of $Z$.
- For $u\ge1$: if $u$ is inactive, $(\zeta,u)$ is inactive. If $u$ is active, row $(\zeta,u)$ fixes all points below $\bar\zeta$, has $(\zeta,d_u)$ as the end of its domain, and sends $(\zeta,v)\mapsto(\zeta,uv)$ for $v<d_u$.

These maps are strictly increasing. Row $\bar x$ has its first moved point at $\overline{c_x}$, and row $(\zeta,u)$ has it at $(\zeta,c_u)$. For $\zeta=0$ the second item gives the old rows, so the old table is an initial part. (The description of $\bar0$ gives $S_0=\varnothing$.)

*The products.* These follow from the definitions. They hold for active and for inactive rows, if one reads $d_x=x$, $c_x=x$ in the inactive case. In the second line $v\ge1$, and in the last two lines $u\ge1$.

1. $\bar x\,\bar v=\overline{xv}$.
2. $\bar x(\zeta,v)=(x\zeta,v)$ if $\zeta<d_x$, and $\bar x(\zeta,v)=\overline{c_x}$ if $\zeta\ge d_x$.
3. $(\zeta,u)\,q=q$ for every point $q<\bar\zeta$.
4. $(\zeta,u)(\zeta,v)=(\zeta,uv)$ for $v\ge0$, and $(\zeta,u)\,q=(\zeta,c_u)$ for $q$ above all $(\zeta,v)$.

*The law for an active row $g=\bar x$.* On points below $\overline{d_x}$, row $g$ acts by $\bar v\mapsto\overline{xv}$ and $(\zeta,v)\mapsto(x\zeta,v)$. This preserves the order, and it sends the points that follow $\bar\zeta$ to points that follow $\overline{x\zeta}$, with the same second part. Take two arguments.

- $\bar u,\bar v$: by line 1 and the law of row $x$.
- $\bar u,(\zeta,v)$: put $h=xu$. By Lemma 1, $d_h=x(d_u)$ and $c_h=x(c_u)$. So $\zeta<d_u$ exactly when $x\zeta<d_h$. In that case both sides are $(x(u\zeta),v)=(h(x\zeta),v)$. Otherwise both sides are $\overline{x(c_u)}=\overline{c_h}$.
- $(\zeta,u)$ with any second argument: lines 3 and 4 have the same form at $\zeta$ and at $x\zeta$.

*The law for an active row $g=(\zeta,u)$.* Row $g$ fixes the points below $\bar\zeta$. Let $q,r$ be two arguments below $(\zeta,d_u)$.

- $q,r<\bar\zeta$: their product is at most the larger of them, so everything is fixed.
- $q<\bar\zeta\le r$: if $q$ is active, the end of its domain is below $\bar\zeta$. So $qr$ is the first moved point of $q$, for $r$ and for $gr$ alike. If $q$ is inactive, $qr=q=q(gr)$.
- $q=(\zeta,v)$ with $v\ge1$, and $r<\bar\zeta$: then $qr=r$. Since $uv\ge v\ge1$, also $(gq)r=r$.
- $q=\bar\zeta$ and $r<\bar\zeta$: here $\zeta$ is inactive, so $qr=r$. Row 0 is inactive, so row $u0$ is inactive by Lemma 1. Thus $gq=(\zeta,u0)$ is inactive and larger than $r$, and $(gq)r=r$.
- $q=(\zeta,v)$, $r=(\zeta,w)$: for $v\ge1$ use line 4 and the law of row $u$. For $v=0$ use $0w=0$ and the same law. Here $\bar\zeta$ is inactive, so $\bar\zeta(\zeta,w)=\bar\zeta$, as it should be.

Finally $p(x)=\bar x$ respects products by line 1. It fixes 0 and sends 1 to $M>b$. So the last row answers $(1,b)$.

The number of new rows is at most $b+1$ in the first two cases and at most $bM+1$ in the third. Hence all sizes are primitive recursive, and every step is a finite check. $\square$

**Example.** Take $N=4$ with all rows inactive except $S_3=\{2\}$, and $b=4$. Then $Z=\{0,2\}$, because $3\cdot0=2$. The points in order are $0,1,2,3,4$, then $\bar1=5$, $\bar2=6$, then $(2,1),\ldots,(2,4)=7,\ldots,10$, then $\bar3=11$. The two new active rows before the last are $S_9=\{0,1,2,3,4,5,8\}$, which is row 3 copied to the place 2, and $S_{11}=\{6,7,8,9,10\}$. The last row has $S_{12}=\{0,5,6,11\}$ and answers $(1,4)$.

**What it means for Deletion.** In the family of Theorem 1 every positive index $k$ survives every round of a weaker deletion rule, which asks only for the traces $\varnothing$, $\{0\}$ and $\{0,\ldots,k-1\}$. A given number of rounds uses only finitely many witnesses, so it can be carried out in a finite table. So RCA₀ proves this weakening of Deletion, by a primitive recursive construction.

## 6. The requests that carry everything

For $m\ge0$ let **ID$_{\ge m}$** be ID with the supply asked only for $m\le a\le b$, $b>m$.

**Theorem 2 (checked by a second reader).** For every $m$, RCA₀ proves that ID and ID$_{\ge m}$ are equivalent.

*Proof.* ID implies ID$_{\ge m}$ trivially. Conversely apply Lemma 3 to a family for ID$_{\ge m}$. The requests $(a+m,b+m)$ with $0\le a\le b$, $b\ge1$ become all requests of ID. $\square$

With $m=2$ this complements Theorem 1. The requests with $a\in\{0,1\}$ are free. The others suffice, and they give back those with $a\in\{0,1\}$, in another family.

**Corollary (checked by a second reader).** For each fixed $m$ there is a primitive recursive family with the row law that answers all requests with $a\in\{m,m+1\}$ and all those with $a=b$. RCA₀ proves this.

*Proof.* Put $m$ inactive rows before the family of Theorem 1: $S^*_y=[0,y)$ for $y<m$ and $S^*_{m+y}=[0,m)\cup(m+S_y)$. This is the same kind of copy as in the request $(0,b)$ above, and the law is checked in the same way. Requests with $b\le m$ and $a\in\{m,m+1\}$ occur only for $a=b=m$. $\square$

### Any two first moved numbers

The first version of this note treated only neighbors $m,m+1$. Both readers asked about the other pairs. The next theorem settles them. For $k=1$ it is Theorem 1 again, with a second proof.

**Theorem 3 (checked by a second reader; added after the first two readings).** For every $k\ge1$ there is a primitive recursive family with the row law that answers all requests $(0,b)$, $(k,b)$ and $(b,b)$ with $b\ge1$ (for the second kind, $b\ge k$). RCA₀ proves this.

**Corollary (checked by a second reader; added after the first two readings).** Let $m<n$. Then there is a primitive recursive family with the row law that answers all requests with $a\in\{m,n\}$ and all those with $a=b$. RCA₀ proves this.

*Proof of the corollary.* Take the family of Theorem 3 for $k=n-m$ and put $m$ inactive rows before it, as in the last proof. $\square$

*Idea of the proof of Theorem 3.* The numbers $0,\ldots,k-1$ are kept together as one block. Every row that moves the whole block moves it rigidly. So the old numbers $k,\ldots,N$ can be inserted after the block and after each place to which the block is moved.

*Marked tables.* A **marked table** is a table through some $N$ together with a set $E$ of numbers, called **places**, such that

1. $0\in E$; if $e\in E$ then $e+k-1\le N$ and the rows $e,\ldots,e+k-1$ are inactive; any two places differ by at least $k$;
2. if row $z$ is active, $e\in E$ and $e+k\le d_z$, then $ze\in E$ and $z(e+i)=ze+i$ for all $i<k$.

The **block** of $e$ is $[e,e+k)$. By 1 different blocks are disjoint. We start with $S_y=[0,y)$ for $y\le k$ and $E=\{0\}$. Then we treat $b=1,2,\ldots$ in turn, as in Theorem 1. Let a marked table through $N$ be given, $1\le b\le N$ and $M=N+1$. The requests $(b,b)$ and $(0,b)$ get the same new rows as in Theorem 1, so only the places have to be looked at.

**Request $(b,b)$.** The new row fixes $[0,b)$. Keep $E$.

**Request $(0,b)$.** The new places are $E$ and all $M+e$ with $e\in E$, $e+k\le b$. Condition 1 is clear: row $\hat x$ is inactive if row $x$ is, and old blocks end below $M$. For condition 2, an old row $z$ has $d_z\le z<M$, so it concerns only old places. An active row $\hat x$ has $d_{\hat x}=M+d_x$. It fixes the old blocks. If $e+k\le d_x$, it sends $M+e+i$ to $M+xe+i$, and $xe+k-1=x(e+k-1)<x<b$. The last row sends $e+i$ to $M+e+i$ if $e+k\le b$. It has $d=b<M$, so it concerns no new place.

**Request $(k,b)$ with $b>k$.** Put $Z=\{e\in E:e+k\le b\}$. Then $0\in Z$. Also:

> (∗) If $x<b$ is active, $e\in Z$ and $e+k\le d_x$, then $xe\in Z$.

For $xe\in E$, and $xe+k-1=x(e+k-1)<x<b$.

*The points.* Take a point $\bar x$ for every $x<b$, and a point $(e,u)$ for every $e\in Z$ and $k\le u<M$. For $e\in Z$ and $i<k$ write $(e,i)$ for $\overline{e+i}$. So $(e,u)$ is defined for all $u<M$. Order the points so that $\bar0<\bar1<\cdots$, and so that $(e,k),(e,k+1),\ldots,(e,N)$ come directly after $\overline{e+k-1}=(e,k-1)$. Then for fixed $e$ the points $(e,0),(e,1),\ldots,(e,N)$ are consecutive. Call them the **segment** of $e$. Different segments are disjoint. Number the points in this order. Then $(0,u)$ gets the number $u$, and $\bar k$ gets the number $M$.

*The rows.*

- If $x$ is inactive, $\bar x$ is inactive. If $x$ is active, row $\bar x$ has $\overline{d_x}$ as the end of its domain. It sends $\bar v\mapsto\overline{xv}$ for $v<d_x$, and $(e,v)\mapsto(xe,v)$ for $v\ge k$, $e\in Z$, $e+k\le d_x$.
- Let $u\ge k$. If $u$ is inactive, $(e,u)$ is inactive. If $u$ is active, row $(e,u)$ fixes all points below $\bar e$, has $(e,d_u)$ as the end of its domain, and sends $(e,v)\mapsto(e,uv)$ for $v<d_u$.

In the first item, $(e,v)$ with $v\ge k$ lies below $\overline{d_x}$ exactly when $e+k\le d_x$, so row $\bar x$ is defined on all points below $\overline{d_x}$. By (∗) the values exist. By condition 2 the rule $(e,v)\mapsto(xe,v)$ holds for $v<k$ too. So row $\bar x$ moves the whole segment of $e$ onto the segment of $xe$, and it is strictly increasing. Row $(e,u)$ is strictly increasing too. All values lie below the row itself. For $e=0$ the second item gives the old rows $u\ge k$, and the rows $\bar0,\ldots,\overline{k-1}$ are inactive like the old ones. So the old table is an initial part.

*The products.* As before read $d_x=c_x=x$ for an inactive row $x$. In lines 3 and 4, $u$ and $v$ range over all numbers below $M$.

1. $\bar x\,\bar v=\overline{xv}$.
2. For $v\ge k$: $\bar x(e,v)=(xe,v)$ if $e+k\le d_x$, and $\bar x(e,v)=\overline{c_x}$ otherwise.
3. $(e,u)\,q=q$ for every point $q<\bar e$.
4. $(e,u)(e,v)=(e,uv)$, and $(e,u)\,q=(e,c_u)$ for every $q$ above the segment of $e$.

For lines 1 and 2 let $x$ be active. The first point that row $\bar x$ does not fix is $\overline{c_x}$: if $(e,v)$ with $v\ge k$ lies below $\overline{c_x}$, then $e+k\le c_x$, so $xe=e$. In the second case of line 2 the point $(e,v)$ lies above $\overline{d_x}$. For inactive $x$ both lines say that $\bar x$ is multiplication by minimum. Lines 3 and 4 are clear for $u\ge k$. For $u<k$ row $(e,u)=\overline{e+u}$ is inactive by condition 1, and so is row $u$. So the two lines again say that the row is multiplication by minimum.

*The law for an active row $g=\bar x$.* All arguments are points below $\overline{d_x}$.

- $\bar u,\bar v$: by line 1 and the law of row $x$.
- $\bar u,(e,v)$ with $v\ge k$. Put $h=xu$. By Lemma 1, $d_h=x(d_u)$ and $c_h=x(c_u)$. Since $xe+k-1=x(e+k-1)$, we have $e+k\le d_u$ exactly when $xe+k\le d_h$. In that case $ue\in Z$ and $ue+k\le u<d_x$, or $u$ is inactive and $ue=e$. So both sides are $(x(ue),v)=(h(xe),v)$. Otherwise both sides are $\overline{x(c_u)}=\overline{c_h}$.
- $(e,u)$ with $u\ge k$, and any second argument $q$. Row $g$ sends the segment of $e$ to the segment of $xe$ and keeps the second part. It sends points below the segment to points below, and points above to points above. So lines 3 and 4, at $e$ and at $xe$, give the law.

*The law for an active row $g=(e,u)$, $u\ge k$.* It fixes the points below $\bar e$. Let $q,r$ be two arguments, so both lie below $(e,d_u)$.

- $q,r<\bar e$: then $qr\le q$, and everything is fixed.
- $q<\bar e\le r$: then $gr\ge\bar e$. If $q$ is active, the end of its domain is below $q$, so $qr$ and $q(gr)$ are both the first moved point of $q$. This is fixed by $g$. If $q$ is inactive, $qr=q=q(gr)$.
- $q=(e,v)$, $r<\bar e$: by line 3, $qr=r$ and $(gq)(gr)=(e,uv)r=r$.
- $q=(e,v)$, $r=(e,w)$: by line 4 and the law of row $u$.

*The last row.* The map $p(x)=\bar x$ on $[0,b)$ respects products by line 1. It fixes $0,\ldots,k-1$ and sends $k$ to $M>b$. So the last row, with $S_y=\{\bar x:x<b\}$, satisfies the law and answers $(k,b)$.

*The new places.* Let $E'$ be the set of all points $(e,f)$ with $e\in Z$ and $f\in E$. By condition 1, $f=0$ or $f\ge k$. So the block of $(e,f)$ consists of the points $(e,f+i)$, $i<k$, and lies in the segment of $e$. Condition 1 for $E'$ follows from condition 1 for $E$. For condition 2 let a row have the whole block of $(e,f)$ below the end of its domain.

- An active row $\bar x$: then $e+k\le d_x$, so the block goes to the block of $(xe,f)$, and $xe\in Z$.
- An active row $(e',u)$ with $u\ge k$: if $e<e'$, the block is fixed. If $e=e'$, then $f+k\le d_u$, and the block goes to that of $(e,uf)$, where $uf\in E$. The case $e>e'$ does not occur.
- The last row: its domain ends at $b\le N$, so $e=0$ and $f+k\le b$. Hence $f\in Z$. The block goes to $\overline f,\ldots,\overline{f+k-1}$, the block of $(f,0)\in E'$.

So the new table is marked. The number of new rows is at most $b(M-k+1)+1$, so all sizes are primitive recursive. That every stage gives a marked table which answers its requests is a finite check at each stage, and $\Sigma^0_1$ induction suffices. $\square$

**Where the construction stops.** Consider three first moved numbers, 0, 1 and 2. A map that fixes 0 and 1 and sends 2 far away needs the old numbers $2,\ldots,N$ between the images of 1 and 2. This material must be inserted at every place to which the *pair* $0,1$ can be moved. Let $s$ move the pair to $s(0)<s(1)$. An answer to a request $(1,b)$ fixes 0 and moves 1, so here $s(1)$ need not be $s(0)+1$. In Theorem 3 with $k=2$ this does not happen, because no request moves 1 alone. An inserted row $u$ with $c_u=0$ and $d_u\ge2$ has to act also on the points between $s(0)$ and $s(1)$. No old row says how. Filling the gap asks for a new copy of the points in it, and so on. I do not know whether this process can be made to stop.

## 7. Small cases by hand, and checks

- **Size 1.** $S_1=\{0\}$ answers $(1,1)$. An answer to $(0,1)$ is $S_y=\{s\}$ with $s\ge2$. The law for $x=z=0$ reads $y(0\cdot0)=(y0)(y0)$. Since $0\cdot0=0$, this is $s=ss$, so $s$ must be inactive. The least choice is $S_2=\{0,1\}$, $S_3=\{2\}$. So a history $T_0,T_1$ needs at least the numbers through 3.
- **Size 2.** The answers are $\{0,1\}$, $\{0,s\}$ and $\{s,t\}$ with $3\le s<t$. If row 1 is inactive, the law holds exactly when $s$ and $t$ are inactive.
- **Sizes 1 and 2 together.** The least table goes through 7. An example is $S_y=[0,y)$ except $S_3=\{2\}$, $S_5=\{0,4\}$, $S_7=\{4,6\}$. That no table through 6 works was found by a complete search by computer.

[check_small_traces.py](check_small_traces.py) runs in about twenty seconds. It carries out the construction of Theorem 1 up to a table through 1223 and checks rows 0 to 259 completely. Of the later rows it checks a sample, and only rows with at most 400 members. It checks every row in about 2,000 further random steps. For Theorem 3 it makes about 2,000 random steps for each of $k=1,2,3,4$ and checks every row and both conditions on the places. It tests Lemma 3 on 3,000 random tables, and it makes the search for sizes 1 and 2. These are checks of examples and not proofs.

## 8. Judgement by the criteria

| question | answer |
|---|---|
| Is it simpler than its neighbors, apart from the quantifiers? | Yes. [Deletion](../../../principles/deletion.md) has the same law and adds rounds and a shrinking set of survivors. [JI](../../../principles/ji.md) has labels, a separate product with four laws, and a condition on components. ID has one law and one supply condition |
| Does it reach a strength that nothing else here reaches? | Not shown. Its known bounds are those of Deletion. Its upper bound is the same as for JI, UNF and Deletion |
| Is the strength visible in the object? | In part. By Theorem 2 the requests with $a\ge m$ give back all of ID, for each fixed $m$. So any strength is already there without the first moved numbers 0 and 1. By Theorem 3 two first moved numbers, with the requests $(b,b)$, have no strength on their own. It is open whether the requests $(b,b)$ can be dropped, and whether an unbounded range of first moved numbers is needed |
| Is it a model in disguise? | I see no sign of it. It has one algebraic law and no rule about truth or witnesses |
| Price | One infinite object and the class $\Sigma^1_1$. The finite form Chain of section 2 avoids this and is still shorter than Deletion, but it needs a growing sequence of tables |

My recommendation is to include ID, on a page of its own or as a named form on the page for Deletion. Under the wider scope the reason is the second one in the criteria: it is simpler apart from its quantifiers. It should not be presented as stronger than Deletion, because no such separation is known.

## 9. What is not shown

- Whether Deletion or UNF implies ID, and whether Chain implies ID.
- Whether ID has any lower bound beyond the one for Deletion. In particular nothing is shown at an extendible cardinal.
- Whether some computable family satisfies ID. The family of Theorem 1 is computable, so the partial supply gives no information here.
- Whether the requests with $a\in\{0,1,2\}$ can be met by a construction that RCA₀ verifies, or already have strength. The same question is open for every fixed finite set of three or more first moved numbers. Sets of one or two are settled by the corollary of Theorem 3. This is the most useful next step, because an answer would show whether an unbounded range of first moved numbers is needed for the strength.
- Whether the requests $(b,b)$ can be dropped from ID. The [reduction to UNF](../increasing-lists/README.md#how-deletion-produces-unique-normal-forms) does not use them.
- The upper bound was not proved again here.

## 10. Changes after review

Two readers read the first version on 2027-01-01: [report a](../../../reviews/wider-one-infinite-family/review-a.md) and [report b](../../../reviews/wider-one-infinite-family/review-b.md). Both are the same model as the writer. Both say "holds with repairs named". Neither found an error in a theorem, a lemma or a corollary. The changes below were made by Claude (claude-opus-5-6) on the same day, and nobody has read them yet. In brackets is the number in the report.

1. **The tree had no root** (a3, b1). There are two tables through 1, so "the root of $\mathcal T$" in Proposition 1 was not defined. Now the empty history is the root. The rank is defined, and "$\max T_i$" is replaced by the last index of $T_i$.
2. **The rank of a computable tree** (a7). The note called this a standard fact without a source. Now section 2 proves it.
3. **"No large cardinal follows from ID itself"** (a1, b4). The argument given excluded only what fails in $L$. An inaccessible cardinal can exist in $L$. So the heading was not justified for it. An argument with the least inaccessible cardinal is added. The sentence "Its lower bounds are about consistency and reflection only" did not follow and is withdrawn. Nothing depended on it.
4. **Pairs that are not neighbors** (a2, b5). The first version did not mention them. Theorem 3 and its corollary now settle all pairs. Both reports had suggested to move the numbers $0,\ldots,k-1$ as one rigid block, and report b had tested this. The proof here is new.
5. **Two sentences in section 8** (b2, b3). The note said that the maps that answer $(b,b)$ "contribute nothing", and that the strength lies in first moved numbers that range "over all numbers". Neither was proved. Both are withdrawn, and the row now says what Theorems 2 and 3 give. Nothing depended on them.
6. **Base theory** (a4). Section 2 now says that RCA₀ proves ID ⇒ Chain ⇒ Deletion, and why.
7. **The word "elementary"** (a5). It could be read as "provable in elementary arithmetic", which is not shown. It is replaced by "primitive recursive construction, verified in RCA₀".
8. **The script** (a6, b6). It called Lemma 3 "Lemma 2". Corrected. Section 7 now says that the sample skips rows with more than 400 members. The test of Theorem 3 is new.

The statements and proofs of Lemmas 1 to 3 and of Theorems 1 and 2 are unchanged. The first corollary only has the new wording of item 7.

## 11. Changes after a further reading

Written by Claude (claude-opus-5-6) on 2027-01-01, in the job that wrote [report c](../../../reviews/wider-one-infinite-family/review-c.md). That job wrote no earlier part of this note. It read the whole note in its repaired form and found that it holds as written. It is the same model as the writer and the first two readers.

1. **Status.** The status line and the labels of the numbered results now say "checked by a second reader". In section 3 the first arrow of the second row says the same. Section 9 no longer calls the corollary of Theorem 3 unread. The sentence in section 10 that nobody has read the changes describes the time before this reading.
2. **One sentence for all $m$ and $k$.** The theorems fix $m$ or $k$ before they speak of RCA₀. The proofs give a little more. RCA₀ proves the single sentence "for every $m$, ID and ID$_{\ge m}$ are equivalent", because Lemma 3 computes the new family from the old one and $m$ together. It also proves the single sentence "for every $k\ge1$ there is a family as in Theorem 3", because the construction is primitive recursive in $k$ as well. The same holds for the corollaries.

No statement and no proof was changed.
