> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/pointed-faces.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Exact and Cover on a simplicial complex

**Result.** Each question below is equivalent in PA to its counterpart in §1 of *Exact-Cover-simplified.md*, hence to the corresponding original question in *Return-maps.md*. All pointed faces get one color each. There is no choice of row length, no order on the entries of a face and no bound on its size in the statement.

## The questions

For every integer $n\ge 2$, find the following finite objects.

On a finite chain with least point 0, use nonempty strictly increasing partial maps $f\le\mathrm{id}$ as vertices, of height $h(f)=\max\operatorname{dom}f$. Identify a point $p$ with its loop $\{(p,p)\}$. Only loops may fix their height.

Take a simplicial complex $K$ on some of these vertices. One may adjoin the heights of a face to it. In any face at most one nonloop has each height. A **flag** is a vertex in a face, written $(p,F)$ with $p\in F$. Its height is the maximum vertex height in $F$.

Color every flag $u$ by a point $c(u)\le h(u)$. Stack $u$ on $n$ flags $v_1,\ldots,v_n$ of strictly smaller height, allowing repeats, and hide its color. Within each face, list vertices by height, loop first in a tie. The pattern records these list lengths and pointer positions, together with the joint order including ties of vertex heights, visible colors, and results of applying each displayed vertex once to each displayed height or visible color. Record undefined results separately. Nothing else is visible, including vertex identities across faces.

A coloring is **supported** if every $u$ with $c(u)<h(u)$ tops a stack with $h(v_1)=c(u)$ whose pattern wherever it occurs implies $c(u')\le h(v'_1)$.

Mark $a$ and $2n$ points on each side. Let $H$ be these marks and $b=\max H$. An increasing injection $x$ on points through $b$ fixes everything below $a$ and sends $a$ above $b$. It acts simplicially on the vertices through height $b$, with
$$
 h(xf)=x(h(f)),\qquad (xf)\circ x=x\circ f
$$
as partial maps on that prefix. Thus it copies flags entrywise.

Take a return vertex $R$ at $x(b)$ fixing everything below $a$, with range below $x(a)$. In **Exact** require $R=x^{-1}$. In **Cover** require $\operatorname{ran} x\subseteq\operatorname{dom}R$. Require a single face containing $H\cup x[H]$ and the cuts $R\upharpoonright[0,x(p)]$ for $a\le p\in H$.

For **every supported coloring** require

* $c(xu)=x(c(u))$ for every flag of height at most $b$.
* For each $d$, among $d$-element sets $A\subseteq H$ containing $a$, there are at most $d$ distinct values of $c(a,A)$ below $\min A$.

For example, if $A$ ranges over the marked pairs containing $a$, all their colors that fall below both entries must together use at most two points.

## Proof

### Reference version and a lemma

Use the same chain, maps, marks, return and copy laws in the reference **row** version. At parameter $r$, replace flags by ordered $r$-tuples from a family $D$. Each row permits choosing each entry of a new row independently from its entries and their heights. The height is the maximum. Every row over the required mixed face must occur, and every old row must copy. Stack $r$ lower rows under a row, recording slots in their given order, with no pointer. Use the same support and color-copy conditions. On strictly increasing $r$-tuples of marks containing $a$, the color if below the first entry, otherwise a blank, depends only on the position of $a$.

In either version, supported colorings coincide with those obtained by choosing a set $T$ of visible patterns and computing
$$
 c_T(u)=\min\bigl(\{h(u)\}\cup
 \{h(v_1): (u,v_1,\ldots)\text{ has pattern in }T\}\bigr)
$$
in increasing order of height. Indeed, an attaining stack supports every drop in this computation. Conversely, collect the patterns chosen to support the drops. Against the given coloring none bids too low and every drop is attained, so induction gives that coloring back. Nothing depends on a color at the current height.

### Rows give flags

Fix $n$. Take a row board at $N=100(n+1)$ with center $a$. Keep any $2n$ low marks and the first $2n$ high marks. Restrict $x$ through the new last mark and $R$ through its image. Restricting the inverse works by monotonicity.

Put $M=6n+2$, the number of points in $H\cup x[H]$. Let the faces be sets of cards occurring together in one source row, using at most $M$ heights, with at most one nonloop per height. This is a complex, closed under adjoining heights by reselection since a face so enlarged still has at most $2M$ vertices. The mixed face fits. A face in the old prefix can first be reselected as a row entirely in that prefix, then copied. A loop copies to a loop and a nonloop to a nonloop by the copy law at its top.

Each flag has an unambiguous code in a row of length $N$. Its height is unchanged. Use each nonloop **once** so that checking a code never compares two card identities.

* With at least two heights, list the face in canonical order, pad to $2M$ with the plain maximum, and use the next $2M$ slots to mark the face size by a single maximum among minima. Use the next $2M$ slots in the same fashion for the pointer index. All remaining slots are plain maxima. Decode by reading the two indicators first. Check the listed part is strictly ordered by height and kind and has at most $M$ distinct heights. Its co-occurrence in this very row then guarantees it is a face.
* With one height, the all-plain row codes the lone loop. Otherwise put the single nonloop at slot 1, 2 or 3 to code respectively the lone nonloop, the two-vertex face pointed at the loop, or that face pointed at the nonloop. Fill all other slots with the plain height.

Every code exists by reselection and codes commute with copying. Loop status is visible by evaluation at the top. Fix a flag pattern set $T$. On current codes use a row rule requiring the first $n$ lower rows to be codes, and test their decodings against $T$, ignoring unused rows. The bid is the same in both systems. Induction gives exactly $c_T$ on all codes, proving the copy condition.

To get the count on $d$-element sets, add a second case to this same rule, separately for each $d$ and position $j$ of $a$. On a strictly increasing plain row read its first $d$ points as $A$, with pointer the $j$th. Require the second lower row to be the code of that flag, and the first to be constant plain at its color. This case is disjoint from codes. The constant exists by reselection, since every computed color is a row height. For the marked $A$ in question, fill the remaining slots with $N-d$ spare high marks. The lower rows then fit strictly below the current height. The resulting color is $c_T(a,A)$. The minimum is $\min A$, and the position of $a$ stays $j$. Row regularity gives at most one small value per $j$, hence at most $d$ overall. In fact it gives agreement including blanks for each $j$.

### Flags give rows

Fix $r$. An ordered $r$-tuple can be recovered from its set of distinct cards in canonical order and a surjection of its $r$ slots onto that list. Let $m>r+1$ be at least the number of such surjections over all list lengths $1,\ldots,r$. Give each surjection a distinct index between 1 and $m$.

Take the flag question at a sufficiently large $n$ as specified below. Keep as rows those tuples whose distinct cards lie in one face together with $m$ plain points strictly below the height of every entry. These points can depend on the row. This family permits all reselections and height replacements, since one may adjoin the heights to a face. Copies use the images of the same auxiliary points.

Code a row by its distinct cards together with exactly $m$ such points in a face, pointed at the auxiliary point indexing its surjection in increasing order. The first $m$ vertices must be distinct plain points strictly below the rest. All remaining vertices must be used by the indicated surjection. The test can recognize these conditions from the flag alone. The separate low points ensure that every ordering and repetition has a code on the very same face.

Fix any row pattern set $T$. On codes require the first $r$ lower flags to be codes and apply $T$ to the decoded rows, ignoring unused flags. Every legal lower list can be coded independently. The height of the first lower flag is just the first lower row height. Induction shows that every code of $u$ gets $c_T(u)$, independently of the auxiliary points. Copying these flags therefore preserves every row color.

Reserve the lowest $m$ marks and the highest mark $Q$ of the flag board. To the rule for $T$ add the following case on a plain face of size $r+1$, disjoint from codes. Read the first $r$ points as the increasing row $u$. Ask for a second lower flag coding that plain row, and a first lower singleton loop at the second flag's color. On the face $u\cup\{Q\}$ pointed at $a\in u$ this gives exactly $c_T(u)$. The code exists using the reserved low marks and the mixed face. The singleton exists because each score is a face height and heights may be adjoined. Both heights are below $Q$.

For each $T$, the flag counting condition now gives at most $r+1$ possible small colors on these probes, plus blank. The number $t$ of possible row pattern sets depends only on $r$, since the stack has fixed finite shape and only order comparisons and undefinedness are recorded. Simultaneously color all choices of marked $u$ containing $a$ by this vector over all $T$. There are at most $(r+2)^t$ colors, independently of the board.

For each split of $r-1$ entries between the two sides of $a$, finite product Ramsey gives a subgrid homogeneous for that split. For a single split one can first keep a sufficiently large finite low set, homogenize the high subsets by their tables over all low subsets and then homogenize the low subsets. A zero-size factor has just one subset. Iterate over the finitely many splits with sizes chosen backwards to leave $2r$ points on each side. Choose $n\ge r$ large enough at the outset for these sizes after the reservations. Homogeneity is precisely row regularity, including blanks.

Keep these marks and $a$, restrict the copy and return at the new endpoints, and use the reserved low points for every row on the required mixed alphabet. The rows already defined need no change. All constructions and finite Ramsey inductions are formalizable in PA.

## A consequence of admitting the return

The local restriction to one nonloop per height in a face cannot be made global. Fix a moved mark $a\le p<b$. There must be at least $n$ nonloops at $p$ with **different top values**.

For each $j=1,\ldots,n$ take a pattern rule on the plain pair $\{p,b\}$ pointed at $p$, using only the order and pointer to select that shape. Require the first $j$ lower flags to be singleton nonloops at the pointed height with pairwise different top values. Suppose there are $j-1$ such vertices at $p$. At $x(p)$ their copies have top values in the range of $x$. The return cut has top value in $[a,x(a))$, since $R$ is increasing and fixes all points below $a$. This interval misses the range of $x$. Thus the rule gives the copied pair color $x(p)$, and color preservation forces color $p$ on the old pair. Since $p<b$, the rule had to succeed there. This proves the induction, including $j=1$.

In fact one can obtain $n$ separated blocks at once. Fix $p_1=a<\cdots<p_s<b$ among the marks and a low marked set $L$ with $|L|+s+1\le n$ and $s\le n$. Use the current plain face $L\cup\{p_1,\ldots,p_s,b\}$ pointed at $a$. In each of the first $j$ lower flags require maps $f_i$ at heights $p_i$, fixing $L$, whose values on $p_t$ for $t\le i$ agree across $i$ at some $y_t$. Require the blocks $(y_1,\ldots,y_s)$ of successive flags to lie strictly one after another, above $L$ and below $a$. Each of these flags can be required to have exactly those maps, pointed at the last map. In Exact include the $y_t$ as plain vertices in the same flag as well. This condition is still a pattern test. At the copy, all older blocks keep their values below $a$. The return cuts give one fresh block with values $R(x(p_t))$ in $[a,x(a))$. In Exact these are the old marked $p_t$ and belong to the same mixed face as the cuts. Copy preservation proves the same induction for these blocks. This argument uses the return directly, although it gives no new consistency lower bound.
