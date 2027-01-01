> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-partial-functions, commit f073087088bd, path jobs/2026-12-27-f-partial-functions/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader, reported by the source (the reader was an AI agent). Confirmed here for the Theorem in "The equivalence" (formula (5), over PA): checked by a second reader (two reports, both by Claude, claude-opus-5-6). Changes at import: 6 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-pf-equivalence-alone-summary.md](../../../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md), for that theorem.

# F via partial functions on a finite ordinal

27 December 2026 · [Original F][orig] · [Equivalence](#the-equivalence) · [Review and checks](REVIEW.md) · [Project guide](../../../method/criteria.md)

## The question

Identify a natural number $m$ with $\{0,\ldots,m-1\}$. Consider a finite list of partial functions $f_i:N\rightharpoonup N$ indexed by $i\lt N$, each having an initial segment as domain (possibly empty or all of $N$). Require

$$
\boxed{f_i\circ f_j=f_{f_i(j)}\circ f_i}
\qquad (i,j\lt N),
\tag{1}
$$

where an undefined subscript denotes the identity on $N$.

**Can we mark arbitrarily many indices $a$ with $f_a:a\to a$ so that whenever $a\lt b\lt c\lt d$ are marked, there exists $a\lt i\lt b$ satisfying**

$$
\boxed{f_i:c\to d,\qquad f_i(a)=b,\qquad f_i(b)=c}\,?
\tag{2}
$$

Here $f_i:c\to d$ means that its domain is **exactly** $c$ and every value is below $d$. Equality in (1) includes equality of domains. In particular, when $f_i(j)$ is undefined, (1) says $f_i\circ f_j=f_i$. The maps may repeat values and need not preserve order.

Write $\mathsf{PF}(n)$ for the existence of some $N$, such a list and a set of $n$ marked indices satisfying these rules. The witness $i$ may depend on the quadruple. This is the strengthened deterministic formulation.

### An eight-row example

Take $N=8$. Each row lists its successive values starting at input $0$ and stops at the end of its domain.

| $i$ | Values of $f_i$ | Role |
|---:|---|---|
| 0 | empty | marked |
| 1 | $4,4,4,4$ | |
| 2 | $6,6,6,6$ | |
| 3 | $4,5,4,5,6,6$ | witness |
| 4 | $0,0,0,0$ | marked |
| 5 | $0,2,0,2,6,6$ | |
| 6 | $0,1,0,1,4,4$ | marked |
| 7 | $0,1,2,3,4,5,6$ | marked |

The marks are $0,4,6,7$. The witness $i=3$ lies strictly between $0$ and $4$. Its row defines a function $6\to7$ taking $0$ to $4$ and $4$ to $6$. The [checker](check.mjs) verifies (1) at every input for every ordered pair of rows.

## The equivalence

An **F-table** is a finite set $P$ with a binary operation, written by juxtaposition, and an element $e$ such that

$$
ey=y,\qquad ye=e,\qquad x(yz)=(xy)(xz).
\tag{3}
$$

Write $L_x(y)=xy$ and $U_x=L_x^3$. Require the relation

$$
x\preceq y\quad\Longleftrightarrow\quad U_x(y)=e
\tag{4}
$$

to be a total preorder. Two elements **tie** when each precedes the other. The equivalence classes are the **levels**, with $\delta(y)$ denoting the level of $y$ and $\infty=\delta(e)$ the top level.

The [original assertion][orig] $F(k)$ asks for an F-table with $k$ distinct marked levels below $\infty$ satisfying both rules.

1. For every marked $A\lt B\lt C$ some $x$ has $(\delta(x),\delta(xx),\delta(x(xx)))=(A,B,C)$.
2. For every marked $A\lt B\lt C\lt D$ some $x$ realizing that triple also satisfies $\delta(xy)\lt D$ for **every** $y$ with $\delta(y)\lt C$.

**Theorem.** Uniformly in $k$, PA proves

$$
F(k)\ \Longrightarrow\ \mathsf{PF}(k),
\qquad
\mathsf{PF}(k+1)\ \Longrightarrow\ F(k).
\tag{5}
$$

Consequently the two universally quantified principles are equivalent over PA. The extra mark supplies the fourth point for triples ending at the last retained mark.

**Proof idea.** Put the labels of an F-table in order by level. Place a canonical representative first at each level, so its index counts exactly the labels at earlier levels. Erase the entries equal to $e$. The full-domain clause makes the remaining witness a function on *all* of $c$ with values below $d$. Going back, an arbitrary list may contain labels that violate reflexivity in (4). We show how to discard those labels without losing any marks or witnesses.

### Passing between partial and total maps

Given a list as in (1), adjoin $e=N$. On $N+1$ set $ey=y$, $ye=e$ and, for $i,j\lt N$, put $ij=f_i(j)$ when defined and $ij=e$ otherwise. We call this filling the blanks. For $i\lt N$, $L_i$ is $f_i$ with undefined values sent to $e$ and with $e$ fixed.

Filling the blanks in a composite of partial maps gives the composite of their filled maps. Thus (1) is exactly $L_iL_j=L_{ij}L_i$ on $N+1$, where products of maps act from right to left. When $ij=e$, the factor $L_e$ is the identity as required. The cases with $i=e$ or $j=e$ are automatic. This proves (3). Conversely, a table satisfying (3) gives (1) when we delete $e$ and erase outputs equal to $e$. We must separately ensure that each remaining domain is an initial segment.

## 1. From F to the list

We include the arguments behind the [canonical representatives][roots] for completeness.

### 1.1 The action on levels

Every endomorphism $H$ of the table fixing $e$ satisfies $HL_y=L_{H(y)}H$ and $HU_y=U_{H(y)}H$. Thus it preserves the preorder and ties (equality of levels). Each $L_x$ is such an endomorphism by (3). Write $g_x$ for its induced map on levels, so $g_x(\delta y)=\delta(xy)$.

We call a level below the top **ordinary**. The top level is the singleton $\{e\}$ since $U_e$ is the identity. Reflexivity gives $U_x(x)=e$ and therefore

$$
 U_xL_x=U_x,\qquad U_x^2=U_x,\qquad
 x\preceq y\ \Longrightarrow\ U_xU_y=U_x.
\tag{6}
$$

The first equality follows from $U_x L_x=L_{U_x(x)}U_x$. Iterating it gives the second, and the last uses $U_xU_y=U_{U_x(y)}U_x$.

On levels $U_y$ fixes everything below $\delta y$ and sends all higher or equal levels to $\infty$. We call this the cut at $\delta y$. The second assertion follows from (4). If $\delta u\lt\delta y$, put $w=U_y(u)\ne e$. Since $U_y(w)=w$, we have $\delta w\lt\delta y$. By (6),

$$
 U_w(u)=U_wU_y(u)=U_w(w)=e,\qquad U_u(w)=U_uU_y(u)=e.
$$

Thus $w$ ties with $u$.

In fact $H$ is strictly increasing on levels until it reaches the top. For $\delta u\lt\delta y$ and $H(u)\ne e$, the value $U_{H(y)}H(u)=H(U_y(u))$ ties with $H(u)$, so it differs from $e$. This proves $\delta H(u)\lt\delta H(y)$. Thus $g_x(i)\ge i$ since, whenever $g_x(i)$ is ordinary, all earlier levels have distinct images below $g_x(i)$. As $g_x^3$ is the cut at $\delta x$, $g_x$ fixes all levels below $\delta x$ and strictly raises every ordinary level at or above it. Indeed an increase below $\delta x$ could never be undone, and a fixed ordinary level at or above $\delta x$ would never reach the top.

### 1.2 One root per level

Call $r$ a root if $rr=e$. Each level has a root. If $x\ne e$ then $\delta(xx)=g_x(\delta x)\gt\delta x$. Consequently $r=U_{xx}(x)$ ties with $x$ by the cut law and satisfies $rr=U_{xx}(xx)=e$. At the top use $e$. For every root, $L_r^2=L_{rr}L_r=L_r$, so $L_r=U_r$.

We need the actions on marked levels to give equalities of labels. For this we make the root of each level unique. Take the equivalence relation generated by

$$
 (r,t),\quad(ry,ty)
 \qquad(r,t\text{ tied roots},\ y\in P).
$$

All these pairs are tied, since tied roots act by the same cut on levels. Left multiplication preserves ties and sends roots to roots by $(zr)(zr)=z(rr)=ze=e$. By left distributivity it therefore sends each generating pair to a generating pair. Right multiplication of the first type gives the second type.

For the second type, it suffices to consider roots at an ordinary level $j$ with $ry\ne e$. Then $\delta y\lt j$. Let $i$ be the immediate predecessor of $j$. The row of $y$ raises $i$ to at least $j$. As $L_{ry}L_r=L_rL_y$ and $L_r$ fixes $i$ on levels, $L_{ry}$ sends level $i$ to the top and hence does the same to $j$ by monotonicity. In particular $(ry)r=e$. Using left distributivity and the left identity gives

$$
 (ry)z=((ry)r)((ry)z)=(ry)(rz)=r(yz),
$$

and likewise for $t$. Thus right multiplication preserves the relation as well. If $ry=e$, the tied value $ty$ is also $e$. If $j$ is the top then $r=t=e$.

This gives a congruence contained in the tie relation. Its quotient keeps $e$ a singleton, so all tests for equality with $e$ are unchanged, including the comparison and root tests. Thus all levels, their actions and the marked rules are preserved. Every root in the quotient comes from an old root, and each level now has exactly one. Write $r_I$ for the root at level $I$. For any $x$ in the quotient we have

$$
x r_I=r_{g_x(I)}
\tag{7}
$$

since $(x r_I)(x r_I)=x(r_I r_I)=e$.

### 1.3 Numbering the rows

Let $N$ be the number of labels other than $e$ in the quotient from §1.2. Number them from $0$ to $N-1$ in order of level, putting $r_I$ first at each ordinary level $I$. Write $p_I$ for its index. Thus the labels at indices strictly below $p_I$ are exactly those with level strictly below $I$.

Delete $e$ and erase outputs equal to $e$. Each domain is an initial segment because $g_x$ is nondecreasing and $e$ is the sole top label. We have (1) by the partial-to-total correspondence. The row of each ordinary root $r_I$ is defined exactly below $p_I$, and its values there have levels below $I$. Thus $f_{p_I}:p_I\to p_I$. Mark $p_I$ for each marked level $I$.

Take marked $A\lt B\lt C\lt D$ with indices $a,b,c,d$, and a quadruple witness $x$ in F. Its induced action satisfies

$$
g_x(A)=B,\qquad g_x(B)=C,\qquad g_x(C)=\infty.
$$

The last equality follows from $U_x(x)=e$. The index $i$ of $x$ lies strictly between $a$ and $b$, since $\delta(x)=A$ and $xx\ne e$, so $x$ is not the first label at $A$. Equation (7) gives $f_i(a)=b$ and $f_i(b)=c$.

The third equality and monotonicity make $f_i$ undefined from $c$ onwards. For every input below $c$ the full-domain requirement gives an output of level below $D$. Thus $f_i$ is defined there and takes values below $d$. This proves (2) and the first implication of (5).

## 2. From the list to F

Start with $\mathsf{PF}(k+1)$. Fill the blanks to get a table $P=N+1$ with $e=N$ satisfying (3). We use $\le$ for the numerical order on this table and reserve $\preceq$ for (4).

### 2.1 Recovering the preorder

For each label $x$ define the set of rows in which column $x$ is blank,

$$
B(x)=\{t\in P:tx=e\}.
$$

These sets are nested. Indeed $x\le y$ implies $B(x)\subseteq B(y)$ because each row is defined on an initial segment. This also holds for the added row $e$, whose only occurrence of $e$ is in the last column.

The whole filled table need not satisfy (4) as a total preorder. For example, the single row $f_0(0)=0$ satisfies (1) but has $U_0(0)=0\ne e$. To recover an F-table we restrict to the following set.

$$
S=\{x\in P:\exists r\in P\ (rx=e\ \text{and}\ U_x(r)=e)\}.
\tag{8}
$$

It contains $e$ by taking $r=e$. It is closed under every $L_z$. If $r$ works for $x$, then $zr$ works for $zx$, since
$(zr)(zx)=z(rx)=e$ and $U_{zx}(zr)=z\,U_x(r)=e$ by (3). In particular $S$ is a subalgebra.

For $x\in S$ and any $y\in P$ we claim

$$
U_x(y)=e\quad\Longleftrightarrow\quad B(x)\subseteq B(y).
\tag{9}
$$

If $tx=e$ then $L_tL_x=L_{tx}L_t=L_t$, so $L_tU_x=L_t$. Hence $U_x(y)=e$ implies $ty=e$. Conversely choose $r$ as in (8). Inclusion gives $ry=e$ because $rx=e$. Applying the endomorphism $U_x$ gives

$$
e=U_x(ry)=U_x(r)U_x(y)=e\,U_x(y)=U_x(y).
$$

Thus (4) on $S$ is the total preorder of inclusion of these nested sets. Here $r$ and the rows in $B(x)$ range over the original filled table, even when we compare two labels in $S$. All products in (4) for such labels remain in $S$. This establishes the F-table axioms without requiring (4) to be reflexive on all of $P$.

### 2.2 Marked indices give exact boundaries

For a marked $m$, the equality $\operatorname{dom}f_m=m$ gives $mm=e$. Thus $L_m^2=L_{mm}L_m=L_m$, so $U_m=L_m$ and $m\in S$ by taking $r=m$. For every $y\in S$,

$$
\delta(m)\le\delta(y)
\quad\Longleftrightarrow\quad my=e
\quad\Longleftrightarrow\quad m\le y.
\tag{10}
$$

In particular the marked levels are distinct and in numerical order. They are ordinary because $m\ne e$ and $U_e$ is the identity. Formula (10) also identifies exactly which **unmarked** labels lie below any marked level.

### 2.3 Recovering the trajectory and full domain

Take marked $a\lt b\lt c\lt d$ and choose $i$ as in (2). In the filled table,

$$
ai=e,\qquad ia=b,\qquad ib=c,\qquad ic=e.
$$

The first equality uses $a\lt i$ and $\operatorname{dom}f_a=a$. The last uses $\operatorname{dom}f_i=c$. Hence $U_i(a)=e$, so $i\in S$ by taking $r=a$. We have $U_a(i)=ai=e$ as well. Thus $i$ ties with $a$.

Left translations preserve ties by (3) and (4). Applying $L_i$ once and twice to this tie gives

$$
\big(\delta(i),\delta(ii),\delta(i(ii))\big)
=\big(\delta(a),\delta(b),\delta(c)\big).
$$

If $y\in S$ has $\delta(y)\lt\delta(c)$, equation (10) gives $y\lt c$. Then $iy=f_i(y)\lt d$ because $f_i:c\to d$. Using (10) at $d$ gives $\delta(iy)\lt\delta(d)$, as required.

Retain the first $k$ marked levels. For each triple among them use the last original mark as the fourth index. For each quadruple among them use its own witness. This gives both rules of $F(k)$. For $k\lt3$ the marked-level conclusion of §2.2 already suffices. This proves (5). $\square$

## Scope and context

Both reductions are uniform finite constructions. The equivalence closure in §1.2 is connectivity in a finite graph, so it suffices to use paths of length at most the size of the table. Choose the first representative of each class in any fixed enumeration. In §2 the only added label is $e$, and (8) is a bounded test in that enlarged table. All remaining checks, enumerations and inductions are available in PA. Both principles have $\Pi^0_2$ form. The equivalence is a paper proof.

The law (1) expresses how application of one elementary embedding to another interacts with composition. In the [categorical version][cat], coimages record how much of a domain survives. Here the same issue appears in the simple type $f_i:c\to d$. The quotient construction is confined to the proof.

If (1) is omitted there are elementary examples of every size. For $n\ge1$ take the marks $0,M,\ldots,(n-1)M$ in $N=nM$ with $M=\binom n4+2$. Give each marked index the identity on its own initial segment. Assign a fresh index between $a$ and $b$ to each quadruple, using a function on $c$ with values $b,c$ at inputs $a,b$ and $0$ elsewhere. Fill unused rows with the empty map. Each gap contains $M-1$ free indices, more than the total number of quadruples.

For background see [Dougherty and Jech][dj] on finite left-distributive algebras and embedding algebras and [Van Name][vn] on generalized Laver tables. See the [project review][prior] for nearby principles. No priority claim is made.

**Continue.** Keep this as an alternative formulation of F. It inherits the [bounds and their audit status][bounds]. Whether F implies the Laver period principle over PA is a separate question.

[orig]: ../full-domain-triples/README.md#the-finite-question
[roots]: ../probabilistic-square-roots/README.md#21-make-the-roots-unique
[dj]: https://arxiv.org/abs/math/9209202
[vn]: https://arxiv.org/abs/1812.02761
[prior]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[bounds]: ../full-domain-triples/README.md
[cat]: ../symmetric-coequalizers/README.md
