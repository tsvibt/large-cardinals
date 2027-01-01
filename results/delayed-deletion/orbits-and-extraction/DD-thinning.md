> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-thinning.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Thinning DD families and locating incompatible answers

26 December 2026

**Partial result.** Every proper action projected to the first $\omega$ generated points has a minimum-rank representative. I prove that the representative has **no further visible values at all** on the generated order. Moreover, the visible outputs of every lower-rank proper label are bounded by a natural number depending only on the projection.

This eliminates the possibility that infinitely many projected answers have to be considered at a minimum-rank representative. What remains is a conflict between two lifts of the same lower action. If extraction fails, the conflict must occur across **every sufficiently late finite cutoff** in one thinned family, in the last gap before a prescribed high output. A single isolated conflict really can happen. Section 6 gives a complete example.

I have not proved $H(2)\Rightarrow\mathrm{DD}$. The finite question is unchanged. All arguments after obtaining the ranked family use ordinary combinatorics of well-orders.

## 1. The question and the input

A mask on a well-order with a final marker lists a subset of the visible points in strictly increasing order, then outputs the marker $s$ forever. It fixes $s$. Write $\delta A$ for the first moved point, default $s$, and $AB$ for $A$ after $B$. An answer $D$ to $A,B$ has to satisfy
$$
              \delta D=A(\delta B),\qquad D(A(x))=A(B(x)).
              \tag{1}
$$
DD asks whether, for each finite $k$, there is a finite family on a finite order answering all pairs at all inputs, containing $h$ with $h(0)>0$ and $h^k(0)<s$. At width two all four lists $(),(0),(1),(0,1)$ work for one pass. For example the left list $(1)$ can answer both itself and $()$ by $(0)$, and both other right lists by the identity. For a left cut fixing the first $r$ places use the right list clipped at $r$ if its first move is below $r$, and the identity otherwise.

Work in ZFC. The input from [the selection argument, §§1–6](DD-selection.md) under $H(2)$ is a countable family of labelled masks with a specified starter $h$, its $k$th iterate $d=h^k(\delta h)$ visible, and an identity. Every proper mask crosses, meaning some finite iterate takes its first move to the marker. Every pair has one answer on any prescribed finite list, with the first-move law exact. For a proper left label the answer has strictly lower ordinal rank. All labels can appear on either side. Identity on the left returns the right operand. All masks fix the points below $\delta h$.

A **subfamily** in this note contains the identity and supplies the same kind of lower-rank answers on every finite list of **its own visible first moves**. Write $C(\mathcal H)$ for these moves. The first equation in (1) gives invariance of $C(\mathcal H)$ up to saturation, so all its labels restrict to this order and still cross. We can discard the former birth parents of a label. Unlike the original construction we no longer demand tests at auxiliary ambient ordinals. This is important when replacing an action by a representative that agrees on the retained order.

If $h$ is retained and $C(\mathcal H)\cap[0,d)$ is finite, restrict to the first moves through $d$, clipping just after $d$. Ask for this finite list for each pair. There are only finitely many distinct resulting masks, so this proves $\mathrm{DD}(k)$.

The comparison is with the [generated-filter argument, Lemmas 1–2](../upper-bound-attempts/DD-generated-filters.md), where restriction preserves the entire chosen operation. The [previous projection criterion, §5](DD-two-source-obstruction.md) instead controlled all actual births on the first $\omega$ points of a run. Here we may discard labels and choose different answers to different requests. For the classical benchmark see [Laver on finiteness of critical points](https://arxiv.org/abs/math/9204204) and [Dougherty–Jech on embedding algebras](https://arxiv.org/abs/math/9209202). Those use algebraic structure beyond (1).

## 2. Reducing an arbitrary countable order to one interval

**Thinning lemma.** Suppose no subfamily retaining $h$ has finitely many first moves below $d$. Then there exist a subfamily $\mathcal H$, a finite set of required labels $E\subseteq\mathcal H$ including $h$, and a cut $t\le d$ such that

* $T=C(\mathcal H)\cap[0,t)$ has order type exactly $\omega$,
* every subfamily of $\mathcal H$ containing $E$ still has infinitely many first moves below $t$.

The second clause matters. A calculation of the whole order of one run, even one of arbitrarily high countable type, gives no such irreducibility.

**Proof.** Use the set of original visible first moves through $d$, and index its initial segments by their order types. Choose the least initial-segment length at most that of $[0,d)$ for which **some** subfamily and finite set of required labels including $h$ witness the second clause. Such a length exists by hypothesis. It is a nonzero countable limit, since adding a single point cannot turn finite into infinite. Use $t$ for its right cut in the original order and choose shorter initial segments $I_n$ increasing to it.

Start with an offending subfamily and its finite required set $E$. Make a decreasing sequence of subfamilies and increasing sequence of finite sets of retained labels. At step $n$ thin to a subfamily with only finitely many first moves in $I_n$, keeping all labels retained so far. This is possible by minimality, which was taken over **all subfamilies and all finite requirements**. Retain also finitely many witnesses for the response obligations of the labels so far. At step $n$ answer every pair in the current finite set on the visible first moves of that set. Put these answers into the next finite set. These tests are available because all the required labels were retained in the current subfamily.

Take the **union of the finite retained sets**, including the identity. Any pair and finitely many first moves in this union are witnessed by finitely many labels. They occur together by some finite stage, so the pair gets an answer on that list. All its members belong to each of the decreasing subfamilies, so it has only finitely many first moves in each $I_n$. No subfamily containing the original $E$ can have only finitely many below $t$. Therefore it has infinitely many below $t$, each with only finitely many predecessors there. This is the desired $\mathcal H$. We took no union of partial embedding records and assumed no ability to make new requests after stage $\omega$. $\square$

## 3. Minimum rank forces actual truncation

Work on $C=C(\mathcal H)$, renumbered in increasing order. In this section any ranked finite-list family on its own first moves will do. Let $T$ be an initial segment of type $\omega$ and identify it with the natural numbers. The marker for the projection to $T$ is written $\infty$. Values at or above $\omega$ in $C$ are called high. The full marker $s$ does not count as a visible high value.

Write $P_A$ for the projected mask of $A$ and $1$ for the projected identity. A proper projection $P$ has a finite list length $r$. In fact its first move lies in $T$, and a finite crossing orbit must leave $T$ from an input in $T$. Write
$$
       \rho(P)=\min\{\operatorname{rank}(A):P_A=P\},\qquad
       b(P)=\max(\{r\}\cup\operatorname{ran}_{\rm vis}P).
$$
For a non-cut $P$ its last visible entry is at least $r$, and $b(P)$ is that entry. For a cut $b(P)=r$. All assertions about visible outputs in this section refer to inputs in $C$.

**Rank lemma.** Fix $A$ of rank $\rho(P)$ with $P_A=P\ne1$. Then

1. $A$ has exactly the finite list $P$ on $C$, with saturation at $r$ even in the full order.
2. No proper label of rank below $\rho(P)$ has any visible output greater than $b(P)$.
3. Consequently, for every right operand, all lower-rank answers to this $A$ with proper projection are among finitely many actual lists. The bound is at most $2^{b(P)+1}$ lists, over all right operands and tests together.

**Proof.** Suppose $F$ is proper of rank at most $\rho(P)$ and $F(x)=z>b(P)$ is visible. Take a label $B_x$ of first move $x$, and take an answer $E=F\triangleright B_x$. Then
$$
              \delta E=z,\qquad \operatorname{rank}(E)<\rho(P).
$$
In particular $E$ is proper and fixes all inputs through $r$ and all entries of $P$. Ask $G=E\triangleright A$ on $0,\ldots,r$. At every $i<r$,
$$
                   G(i)=G(E(i))=E(A(i))=P(i).
$$
At $r$ the value $G(r)=E(A(r))$ is high or saturated since $A(r)$ is, by extensivity. So $P_G=P$ at a smaller rank, a contradiction.

This proves the bound even for $F=A$. Any extra visible value of $A$ at $r$ would be high, so there is none. The count follows by enumerating subsets of $[0,b(P)]$. The identity is excluded from the bound on proper labels. $\square$

Two consequences are useful.

* For any lift $A'$ of $P$ with a visible output above $b(P)$, the same calculation gives a strictly lower-rank lift with projection $P$. The rank argument does not identify the two labels.
* The family already contains every cut at a position of $C$. Indeed choose a minimum-rank label of first move $x$. If its value at $x$ is visible, repeat the two-answer argument with $B_x$ and this label. The first new label starts strictly above $x$, so the second has first move $x$ at smaller rank. Hence the original label saturates at $x$. This works for arbitrary $x\in C$, even beyond $T$.

The first consequence preserves an entire projected list. For the second it suffices to preserve one first move.

### The order of the minimum ranks

There is an exact further description on finite lists. Write $c_i$ for the minimum rank of first move $i$, attained by the cut there. These ranks strictly increase. For $i<j$, the cut at $j$ answering the cut at $i$ gives first move $i$ at a lower rank.

If $P$ is a proper non-cut projected list with last entry $m$, then
$$
                         c_m<\rho(P)<c_{m+1}.
$$
For the lower inequality, ask a minimum-rank representative of $P$ to transport the first move at the input of its last entry. For the upper inequality ask the minimum-rank cut at $m+1$ to transport that representative, testing through the first saturated input $r\le m$. It exactly reproduces $P$ below the rank of that cut.

Also, every proper list obtained by clipping a label to **any finite width** $j$ is already available as an actual list padded by saturation on $C$. Apply the rank lemma's proof to that projection instead. Its length and its entries are all less than $j$, so an additional visible value at least $j$ gives the same contradiction. This is stronger than having a finite board separately at each smaller width. It does not make the untruncated labels with high values interchangeable with the truncated ones.

## 4. Where two lifts must disagree

Return to the irreducible family $\mathcal H$ from §2. For $n<\omega$, keep all labels whose projection is identity or has every visible entry at most $n$. Call this collection $H_n$. Since the required set $E$ is finite, $H_n$ contains it for every sufficiently large $n$. If $H_n$ were a subfamily, it would have only finitely many first moves in $T$. Indeed a proper projected list drawn from $[0,n]$ has first move at most $n+1$.

Thus for **every sufficiently large $n$** there are labels $A,B\in H_n$ and a finite test set $X\subset C$ such that every lower-rank answer to $A,B$ on $X$ lies outside $H_n$. Initially $X$ can be chosen from the first moves of $H_n$ itself, by the definition of subfamily. We may enlarge $X$ by finitely many positions of $C$.

The left projection $P=P_A$ cannot be identity. If it were and $P_B$ had finite length $l$, add $0,\ldots,l$ to the tests. Since $A$ fixes the low inputs and sends high values to high values or the marker, the answer would project exactly to $P_B$, including saturation at $l$. If both project to identity, the first-move law suffices. A genuine identity on the left always returns the right label.

Let $r$ be the list length of $P$ and let $R$ be the restriction of $B$ to width $r$, obtained by clipping its outputs at $r$. Add all inputs below $r$ to $X$. Every answer $D$ now satisfies the **entire** projected square, since both sides saturate from $r$ onward. If $R$ is identity, $P_D$ is identity. If $R$ is a proper cut at $b<r$, then $P_D$ is the cut at $P(b)$ by the prescribed value at that input. If $P$ is a cut and $R$ is proper, $P_D$ equals $R$ read as an unchanged list. In this case $R(r-1)$ is already saturated at width $r$, and the square determines all preceding entries. Each case puts $D$ in $H_n$ and so is excluded.

We have proved that $P$ and $R$ are both non-cuts. Write $l$ for the length of $R$. Then
$$
              \delta R<l<r,\qquad r\le b(P)=P(r-1)\le n .
$$
Choose $A_0$ realizing $P$ at minimum rank. On the **same right label** $B$, all answers to $A_0,B$ with lower rank satisfy the bound of §3, while all lower-rank answers to $A,B$ on $X$ must exceed $n$ somewhere in $T$. Their projections are disjoint. In particular $A$ and $A_0$ cannot have the same full action on $C$, since any lower-rank answer for $A_0$ would then serve for $A$. By §3, $A$ has a visible high output at $r$.

### The precise position of the disagreement

The projected prescriptions are
$$
       P_D(P(i))=P(R(i))\quad(i<l),\qquad P_D(P(l))=\infty .
$$
Everything through input $P(l-1)$ is bounded by $P(R(l-1))\le n$. Everything at or after $P(l)$ is saturated in the projection. Consequently **every** lower-rank answer for the long lift on $X$ has
$$
          P(l-1)<y<P(l),\qquad n<D(y)<\omega
          \tag{2}
$$
for some integer $y$. The input can depend on the answer. Only this final open gap can supply the required large value.

In addition
$$
                       \omega\le A(B(l))<s.                      \tag{3}
$$
For suppose $A(B(l))=s$. From $l$ onward the product $AB$ saturates. Below $l$ it is just $A_0 B$, since $B(i)<r$. Take an answer $D_0$ for $A_0,B$ with all inputs below $r$ tested. It satisfies the square at every point of $C$ since $A_0$ saturates at $r$. By §3 it has no visible high outputs, so it saturates at every high input. For $i\ge r$ the input $A(i)$ is high or saturated. For $i<r$ it equals $A_0(i)$. Thus $D_0 A=AB$ everywhere and the first move also agrees because $\delta B<r$. Its rank is below that of $A$. This contradicts the obstruction. The lower bound in (3) follows from $B(l)\ge r$.

So the first prescribed high output has to be **visible**. Simply cutting the answer off at the previous low anchor loses that equation.

### A sharper finite extraction test

It suffices to rule out (2)–(3) at **one** sufficiently late boundary in each such thinned family with its required labels. More precisely, at one $n$ containing the required projections, for each $A,B\in H_n$ as above and every finite list containing the low inputs, it suffices to find one lower-rank answer with no value in $(n,\omega)$ at the skipped inputs in (2). The remaining cases were automatic. Then $H_n$ is a subfamily, contradicting §2. There is no need for a single choice of projected answer to work for all lifts, for all requests, or at all boundaries.

## 5. Two ways to change a single square

The important issue is reuse of the answer as a left operand. Here are two separate calculations illustrating it.

**Agreement if membership and rank are dropped.** For a long lift in §4 take a response meeting the requested tests and also all low anchor tests. It is easy to replace its low entries by a list depending only on $P,R$. Keep the fixed prefix below $P(\delta R)$. Starting there, keep the prescribed visible low values and fill each skipped input with the successor of the last value, up to but excluding input $P(l)$. Keep the original answer from $P(l)$ onward.

The filling reaches each low prescription in time because the original answer was increasing. The last gap has finite length and its next prescription is high or saturated. Thus its new entries are all finite. No tested input of the form $A(x)$ lies in a skipped gap, since every $x$ at or beyond $r$ has high or saturated $A$-value. The first move is unchanged. The new action crosses since it moves strictly on the finite part following its first move up to $P(l)$ and thereafter uses the old action. The resulting projection depends only on $P,R$. This does not give membership in a family with further responses.

For example take $A=(0,1,3)$ and $B=(0,2)$ padded by saturation on the order in §6. The filling gives $(0,3,4)$, where $4$ is the finite integer. As a left operand against $(1,2)$ this would require an increasing answer sending $0$ to $3$ and $3$ to $4$, impossible. Both parents and the challenging mask actually belong to the family below. The shorter reply $(0,3)$ works there.

**Descent by moving the upper prescription.** Suppose (2) is forced for $A,B$ at some $n$. Let $z=D(y)$ be one such value and take $F=D\triangleright B_y$ with $\delta B_y=y$. Then $\delta F=z>n$ and the rank of $F$ is smaller than that of $A$. By transporting $A,B$ through $F$, one can replace the two labels by $A',B'$ in $H_n$ of strictly lower rank than $A$ with the same projections and
$$
                   A'(B'(l))=F(A(B(l)))>A(B(l)).
$$
The last value is allowed to be the marker. To verify this, test each projected list through its first saturated input and test $A$ also at $B(l)$. The first saturated input of $A$ is $r\le n$. The input for $B$ is also at most $n$ if its projection is a non-cut. If $P_B$ were a cut, $R$ would be a cut or identity, already excluded. The equations therefore give the same low lists, $B'(l)=F(B(l))$, and the displayed formula. Strict motion follows from crossing and (3).

If the new pair still gives a conflict for some finite tests at that boundary, repeat. The left rank decreases, so this procedure ends with a pair of lifts for which a bounded reply is available on every finite request. It does **not** preserve the original high equation. Applying the same transport to a whole finite diagram might send the desired orbit endpoint to the marker. The local descent is useful precisely because it identifies what is lost.

## 6. A conflict on a complete ranked family

Use visible order $\omega+1$ with last visible point $\omega$, and marker $s=\omega+1$. The two left labels and the common right label are
$$
                   A_0=(0,2),\quad A=(0,2,\omega),\quad B=(1,2).
$$
At $n=2$ they all belong to $H_n$. Their left projections are identical. Both squares require $D(0)=2$. The long one requires $D(2)=\omega$, so $2<D(1)<\omega$. The short one can use $(2)$. In the ranked family below that is its only lower-rank answer. Thus the incompatibility is real even on one and the same right label.

Here are full specifications. Start on five points with the following lists in increasing rank order, starting at rank zero. A string denotes its successive entries, and $()$ denotes the empty list.
$$
\begin{array}{c|l}
0&01234\\
1\ \text{through}\ 7&(),\ 0,\ 1,\ 01,\ 2,\ 02,\ 12\\
8\ \text{through}\ 14&012,\ 3,\ 03,\ 13,\ 013,\ 23,\ 0123\\
15\ \text{through}\ 20&4,\ 04,\ 14,\ 014,\ 24,\ 0124\\
21\ \text{through}\ 25&34,\ 0134,\ 234,\ 024,\ 124 .
\end{array}
$$
The companion script [`check-DD-thinning.py`](check-DD-thinning.py) verifies all 676 pairs directly with lower-rank answers for each proper left operand. It does not depend on a Laver-table library.

Replace the identity by the full identity. In all other lists replace entry $4$ by $\omega$. The old equations persist. The old proper lists have length at most four, so evaluating at the old last point or the new last point always saturates them. Above input 3 the first proper factor applied saturates. Keep ranks through 13, give the cuts $P_i$ at finite $i\ge4$ rank $10+i$, the cut $P_\omega$ rank $\omega$, and the old ranks $j\ge15$ rank $\omega+(j-14)$. Include all these cuts. All proper actions cross. For a changed non-cut this follows also by following its old finite critical orbit, with $4$ replaced by $\omega$ if present.

For an added cut on the right, every old proper left of length at most four gives the identity answer when the cut is at least 4. For an added cut on the left against an old nonidentity list with first move below the cut, use the old list with its final $\omega$ removed if present. This list has rank below 14, apart from the separately handled cut at 4. Other challenges with first move at or above the cut give identity. Two cuts at $i,j$ use the cut at $j$ if $j<i$, and identity otherwise. This verifies the extension and puts every visible position among the first moves. The identity on the left returns the right operand.

In this example $A_0$ has rank 6, and the two answers to $A_0,B$ and $A,B$ are respectively $(2)$ and $(2,3,\omega)$ under the displayed rank restriction. The marker in the first case matters. Without the restriction, $(2,3)$ would also solve that short square.

There is a small obstruction to repeating the example by translation at consecutive boundaries. The next translated right operand would be $(0,2,3)$. As a left operand against $(1,2)$ it requires an answer sending $0$ to $2$ and $2$ to $3$. This is impossible. The same comparison works after a common translation and a fixed initial segment. This excludes consecutive copies of this specific example, leaving more general overlapping configurations open.

## 7. Decision

**Continue** with the problem of persistent conflicts at successive finite cutoffs. The clean obstruction is a long lift whose first prescribed high output is visible, with every legal answer forced to insert a value beyond the chosen finite bound but before the end of the first $\omega$ points. The minimum-rank lift has lost that high output altogether. Even arbitrary agreement on the projected operands cannot by itself restore it.

The 2-huge input supplies the ranked finite-list family. The rest of this note uses no additional large-cardinal principle and does not establish that this family can avoid the persistent conflicts. The calculation concerns the original two DD equations. It neither adds an algebraic law to the finite problem nor proves a separation from LT, an independence result, or a soundness assertion.
