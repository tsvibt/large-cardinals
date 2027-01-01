> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/Rooted.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Eliminating the relation by a single family of partial maps

This is a finite reduction to and from [Two equal maxima](Maxima.md) and its lower-bound board encoding. It eliminates the external incidence relation, the chosen set of strings, its parity variable, and the existential selection of a set on each row. It keeps one family of partial functions. The input points available for selection emerge as the arguments used by that family.

## Statement

Let $Y=2^{[n]}$ and $X=\{0,1\}^{2n}$. For $T\in Y$ put $T_j=T\cap[j]$. Write $U\vee V$ for the larger set in lexicographic order on the membership strings, with $1>0$ starting at position 1.

For every $k\ge4$, is there $n\ge k$ for which the following holds? Set $B=[k+1,n]$.

Consider a family of partial maps
$$
 f:X\times Y\rightharpoonup Y
$$
with exactly $k$ entries each. In every row $x$ used by a map $f$, require that $U_x=f(x,B)$ be defined.

Suppose **every $2^n$ rows support $2^{nk}$ pairwise conflicting maps in the family**. Support means all the map's entries lie in those rows. Two maps conflict when they give different values at a common argument.

Some member $f$ and some $h\in[n]$ must satisfy, on every used row $x$ of this member,

1. $(y,U_x)$ is an argument of some member of the family for some $y$ agreeing with $x$ through bit $2h$.
2. The third position in $U_x$ has the parity of the first difference of $x$ from each other used row of $f$, numbering bits from 1.
3. With $m=|U_x\cap[h]|\ge k$,
$$
 f(x,T)=U_x\vee T_m=U_x\vee T_h
$$
at every entry in that row.

There is no external relation or prescribed homogeneous class in this statement. In graph language the hypothesis says that the hypergraph of row unions of maximum conflict cliques has independence number less than $2^n$.

## Fixed orders

For fixed $d\ge1$ let $B=[d+1,n]$ instead, and use width $w\ge4$ in place of $k$ elsewhere, with $n\ge\max(d,w)$. The resulting assertion for all widths is equivalent to $L_d$ over PA using the finite reductions in Maxima.md. The diagonal statement corresponds to $\forall d\,L_d$. The argument for the diagonal does not need monotonicity of this new finite formulation in $d$.

### Forward

Take a working dimension for Two equal maxima. Let $A$ be the union of all domains, with $(x,B)$ added at every row not used by any map. This relation satisfies the required size bound in each fiber. Choose $C$ and parity $p$ for $A$. The hypothesis of the new statement supplies $2^{nw}$ mutually conflicting maps supported by $C$. They are partial maps on $A_C$, so use Two equal maxima.

For the selection $(y,U)$ on each used row $x$ the answer at $B$ equals $U$. Indeed if $B_h>U$, then $h>d$, $U$ has no position at or below $d$, and $m=|U_h|<h$. But $B_h$ contains $h$, making $B_m=B_h$ impossible. Hence $U=U_x$. If the selected point was added at an unused row, its set is $B$ and the very same set is already an argument on row $x$ itself. The first-difference test holds because all rows of the selected map lie in $C$.

### Reverse

Use the board encoding from the reverse proof of Two equal maxima at order $d$. To solve a board game with $r$ rounds let $D=d+8$ and $v=1+r(D+r+1)$. Take a width $w\ge 2v+2$ for the new principle and the dimension $n$ it supplies. The board encoding has $(x,B)$ at all rows. We claim there is a homogeneous $2^n$-set $C$ and parity $p$ satisfying the Two equal maxima conclusion on that encoded relation $A$ at width $v$. This is everything needed in that reverse proof.

Suppose otherwise. On each homogeneous $2^n$-set $C$ take the bad family of $2^{nv}$ conflicting partial maps on $A_C$. Their completion sets partition all total maps there by counting. Refine each part by fixing the answers at $(x,B)$ on every used row and also fixing those answers on two prescribed distinct rows in $C$. This raises the width to at most $2v+2$. Pad to exactly $w$ by adding roots on fresh rows, allowing all possible answers. There is room because $|C|=2^n\ge w$. The refined maps pairwise conflict, and their number is $2^{nw}$ since they still partition the product. Each refined map has at least two rows. A solution for it using arguments of $A$ would also solve its original restriction at width $v$, since $m\ge w\ge v$ and its row parity is forced to equal $p$ by a pair of distinct rows.

For each nonhomogeneous $2^n$-set of rows take a triple exhibiting both first-difference parities. Such a triple exists because if all pairs with a given row have one parity, a pair of the other parity completes the triple. Include all maps on $w$ distinct root arguments from these rows, including the triple. This gives $2^{nw}$ mutually conflicting maps. No such map passes the parity test.

Take the union of all the families so obtained. Every $2^n$-set of rows carries a full conflict clique. All arguments used are in $A$. No member can work. This contradicts the new assertion.

For the diagonal reversal (width equals the number of omissions), keep the target order $d$ and choose $w\ge\max(d,2v+2)$. The new designated root is now $B'=[w+1,n]$, which need not be in the board encoding. Append it to each fiber. It lies lexicographically behind the old default $B=[d+1,n]$, but simply appending it could create new selections with a different parity. Prevent this by forcing $(x,B)$ as well as $(x,B')$ on each used row. A purported selection $B'$ is then impossible. Indeed $|B'_h|\ge w$ gives $h>w$, and $B_h>B'$ ends at $h>|B'_h|$, violating the equation. No original selected set has changed. The same refinement with $3v+4$ in place of $2v+2$ suffices, counting both special arguments on each used row and on two extra prescribed rows. Fill remaining slots by adding just $(x,B')$ on fresh rows. A selection $B'$ at such a fresh row is irrelevant to the restriction. The nonhomogeneous fillers use only $B'$. This gives the same contradiction for any target $d$.

## A control

One cannot discard the disjointness implicit in conflict and require merely that the maps on every block of rows cover the total maps there. At width $k$ let each row admit just $B=[k+1,n]$ and the sets $Q_t=\{1,2,t\}$ for $4\le t\le n$. A solution could use only $U_x=B$ as $m\ge k$ excludes the short sets. Through the good level the equation would force the answer to $Q_t$ to equal $Q_t$ when $t\le m$, or $\{1,2\}$ when $t>h$. No $m<t\le h$ is possible since $Q_t$ beats $B$ and $m=h-k<h$.

For any total map on these arguments in one row, if it gives some other answer then that single test already prevents success. Otherwise choose the first $t$ with answer $\{1,2\}$. This forces $h<t$. If $t=4$ that is impossible. Otherwise the preceding answer forces $h>t-1$. If there is no such $t$, the last answer forces $h>n$. Thus every total map contains a bad fragment on the root and at most two other arguments. Pad in any block of $2^n$ rows to $k$ arguments with fresh roots. The family of all these bad fragments covers every block without a solution. If total maps are defined on the whole product, just restrict each to the indicated arguments first.

These are paper arguments, without machine verification.

## Dropping the explicit neighboring string

There is a more symmetric version. Interpret an entry $f(x,T)=S$ as an arrow $(x,T)\to(x,S)$. Let $\pi_h$ keep the first $2h$ bits of the string and the first $h$ bits of the set. Replace condition 1 by the single inclusion
$$
 \pi_h(\operatorname{ran} f)\subseteq \pi_h\left(\bigcup_{g\in\mathcal H}\operatorname{dom} g\right).
$$
Thus every endpoint of $f$ is some starting point anywhere in the family after truncation. The equality of maxima still compares full output strings.

The previous version implies this on each witness. An output other than $U_x$ must equal $T_h$ and so already matches its own starting point after truncation. The converse reduction uses the board simulation itself. First replace the exact selection in Two equal maxima by a set $U$ agreed with through level $h$ by some point of $A$ on both coordinates. The elementary partition search still works because the new condition survives restricting a partial assignment at the same level. At a root query $B$ the chosen trace has a visible board header and misses one of the first two positions, since the matched candidate does. Thus $m<h$ and $B_h>U$ is impossible as before. The response still fixes the entire output $U$. To choose the fixed board path, take a point $(y,S)$ of $A$ maximizing *simultaneous* agreement on strings and sets with $(x,U)$. Truncate its path to that agreement length in board coordinates. At each subsequent good level $h$ the chosen agreement length is at least $h$. Hence its header and tail agree with the output through $h$, which suffices for the clock, live and order checks. If the matching candidate is the default choose the full board default. For quiet checks the fixed output at the attacking argument equals $T_h$ as a full set, as originally. This proves the lower reduction with the weakened selection test.

Now use the single-family reverse construction with bad families for this weakened test at width $v$. The image inclusion at the root gives exactly the required joint agreement. For the diagonal construction it may match the additional $B'$ on the initial segment only, which is just as impossible as an exact match on original rows. Indeed $|U_h|\ge w$ and $U_h=B'_h$ imply $h>w$, $m<h$, and $B_h>U$. The $B$ query excludes this. These observations also apply to the original full-support lower proof if the clocks and board response need to be checked directly.

The distinction between joint projection and projection on the row coordinate alone does not weaken the quiet condition. Truncating the output in the equality of maxima itself would lose the fixed stopping witness.
