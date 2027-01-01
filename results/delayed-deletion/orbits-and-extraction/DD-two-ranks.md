> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-two-ranks.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Two input ranks still permit exactly two orbit links

Research note · 26 December 2026 · [Original proposal, Problem A](../orbit-splitting/README.md) · [Previous investigation](DD-orbit-cuts.md)

**Result.** The strengthened test proposed in §7 of the previous investigation still permits exactly two ordered links. We can even impose the entire square when the left mask moves any of $0,1,2,3$. This includes every mask witnessing a 2-link. The restriction that remains concerns squares whose left mask fixes all four points. The proof is computer-assisted. The small finite calculation is in [check-dd-two-ranks.py](check-dd-two-ranks.py). The closure at large positions is proved below.

The result concerns a weakening of DD. **I do not resolve Problem A for complete boards or DD $\Rightarrow$ LT.** In particular, testing ranks 1 and 2 everywhere differs from letting a challenger choose any two ranks.

## 1. Statement and consequence for the proposed proof

A mask of width $s$ lists a subset of $[0,s)$ in strictly increasing order, starting at input 0. It then gives $s$ forever. A value below $s$ is visible. Write $\delta f$ for the first moved input, with default $s$. A cut $P_j$ fixes inputs below $j$ and sends the rest to $s$. An answer $h$ to the ordered pair $f,g$ must satisfy

$$
 \delta h=f(\delta g),\qquad h(f(i))=f(g(i)).
 \tag{1}
$$

Full DD requires every input $i$. In a board each required answer must itself belong to the board, available in both positions in future challenges. A 2-link $[x,y]$ is witnessed by a mask of first move 2 sending $2\mapsto x\mapsto y$, visibly. Ordered links satisfy $y_i\le x_{i+1}$.

**Theorem.** For every $n\ge4$ there is a finite board with all cuts and a starter $j$ with orbit $0,1,2,4,e$, where $e=s-1$. Every ordered pair admits an answer satisfying the first-move law and simultaneously every equation in (1) for which

$$
 \boxed{\quad \delta f<4\quad\text{or}\quad i\in\{1,2\}
 \quad\text{or}\quad g(i)\le n\quad\text{or}\quad g(i)=i
 \quad\text{or}\quad f(g(i))=s.\quad}
 \tag{2}
$$

There are full answers giving the usual two abutting 2-links $[4,w]$ and $[w,e]$ and the first ten rows with $j_8(4)=w$, $j_{10}(4)=s$. Yet there are no three ordered 2-links in $[4,e]$. This last assertion survives taking links witnessed by arbitrary products, then repeatedly applying products fixing 2 to their endpoints whenever the images stay visible.

Here $f\triangleright g$ denotes a chosen answer. Set $j_1=j$, $j_{i+1}=j_i\triangleright j$, $r=j_2$, $g=j_3$, $q=j_4$. The two links use

$$
 R=q\triangleright g=(3,4,w,e),\qquad
 K=R\triangleright j,\quad M=R\triangleright g,\qquad
 H=K\triangleright q,\quad I=M\triangleright q .
$$

The previous example failed for $I\triangleright X$ with $X=r\triangleright g$ and $4<X(1)<X(2)<w$. The new mask $I$ has $I(2)=w$, $I(w)=e$ and enough space between successive values to give a **full** answer. In particular $I(X(2))-I(X(1))\ge w-1$. The answer and its descendants are included.

Thus an argument relying only on (2) and the indicated operations cannot prove Problem A for any predetermined $n$. The restriction on the **left** operand matters. An omitted visible equation must have a left mask fixing $0,1,2,3$ and must use a moved destination above $n$ at rank 0 or at least 3. A proof can also use a genuinely stronger closure operation. The theorem gives no bound on the number of ranks that would suffice with free choice of inputs.

## 2. Why the construction works

We let an answer stop immediately after its last required visible moved value. When the left mask starts moving early, we give a full answer. A long answer of this kind has so few small entries that the next full answer, if it still moves an early point, has fewer possibilities again. After at most four steps the first move is at least 4.

A left mask fixing $0,1,2,3$ will be called **upper**. In this case the first three inputs suffice for the remaining large destinations in (2). The answer can usually be a short list. The difficulty is making that list work later on the left. For instance $(0,x,y)$ on the left against $j$ forces a mask with $0\mapsto x\mapsto y$. We must reserve room for all $x-1$ intermediate entries and for what those entries will do later. A triple starting with 1 needs more room, since its first answer can start with 0.

The essential choice is to divide the positions strictly between 4 and $w$ into three intervals. In the first interval a visible triple starting with 4 is possible, in the second a triple starting with 0 can intervene as well, and in the third one starting with 1 can also intervene. This ordering counts only triples whose **second** entry is strictly above 4 and whose third entry is visible. It prevents a circular demand for successively larger gaps at the same place.

Use one fixed finite domain. Include the cuts, all the upper masks in §5, the short rows and additional triples specified in §§5–7, and the long answers of §6. Include the descendants described in §7, using every right mask satisfying §4 in that descent. The check that all these rows themselves satisfy §4 guarantees closure. The intermediate long rows are generated by the specified fillings, so no assumption about arbitrary choices of their interior entries is needed.

## 3. Positions, gaps and interpolation

Put $N=n+1$. No moved output may lie in $[5,n]$. On integers $t\ge4$ set

$$
 G_0(t)=t+N,\qquad G_{r+1}(t)=G_r^{\,t+2}(t)
$$

where the superscript is iteration. These functions are strictly increasing, strictly increase with the level and $G_1(t)>2t$.

The checker uses rational symbols purely for their order. Its symbol named $N$ is realized by the integer $N$. Choose $A=G_{23}(N)$ and $B=G_{23}(A)$. Realize the remaining symbols in increasing order, starting with $G_{23}(B)$ and applying $G_{23}$ for each next one. Denote the positions for the symbols `MID`, `V`, `6`, `E` by $w,V,U,e$, respectively. The symbol `W` used in choosing fillers is unrelated to $w$. Set $s=e+1$. These are finite bounds. The construction never has to write their decimal expansions.

Use the following intervals $J_k$ of large values and let $L_k,T_k$ be their inclusive lower and upper ends.

| $k$ | $J_k$ | $p_k$ | Other levels used at $k$ |
|---|---|---|---|
| 0 | $[N,A)$ | 2 | none |
| 1 | $[A,B)$ | 8 | 6 |
| 2 | $[B,w)$ | 14 | 6, 12 |
| 3 | $[w,V)$ | 14 | 6, 12 |
| 4 | $[V,e]$ | 14 | 6, 12 |

For $x\in J_k$ write $x\prec_r y$ if $G_r(x)\le\min(y,T_k)$. This leaves space in $x$'s own interval even when $y$ is outside it. In particular distinct successive large symbols above $N$ satisfy this relation through level 21, including across an interval boundary.

**Interpolation rule.** Suppose consecutive prescribed moved values are $h(u)=y$, $h(v)=Y$, where $u<v\le y$ and $y\prec_r Y$ with $r\ge1$. Fill the open gap by successive applications of $G_{r-1}$, then use $Y$ at $v$. This gives $\prec_{r-1}$ throughout, since

$$
 G_{r-1}^{\,v-u}(y)\le G_r(y)\le \min(Y,T_k).
$$

All inserted values are in $y$'s interval. With a full square the moved anchors are $(f(i),f(g(i)))$ for consecutive $i$ starting at $\delta g$ until the right side saturates. Indeed $g(i)\ge i+1$ from the first move, so $f(i+1)\le f(g(i))$ whenever the latter is visible. This proves the needed $v\le y$. The first anchor determines the first move. Fill the earlier inputs identically and stop after the last anchor. Fixed and saturated equations follow by monotonicity. If there is no visible moved anchor, use $P_{f(\delta g)}$.

## 4. Conditions on a right mask

The projection below 5 is the list of all outputs at most 4. It must be in the checker's list `LOW` of 26 tuples. The empty list is allowed. For three visible initial entries $(a,x,y)$ impose the following additional requirements.

| Case | Requirement |
|---|---|
| $x\le3$, $y>4$ | $(a,x,4)\in\mathrm{LOW}$, or $(a,x)=(0,3)$ and $y\ge V$, or $(a,x)=(1,3)$ and $y\ge U$ |
| $a=0$, $x=4$ | $y\ge A$ |
| $a=1$, $x=4$ | $y\ge B$ |
| $a=0$, $x>4$ | $x\ge A$, $x\prec_6 y$ |
| $a=1$, $x>4$ | $x\ge B$, $x\prec_{12} y$ |
| $a=2$, $x\ge4$ | $x=4,\ y\ge w$ or $x=w,\ y\ge V$ |
| $a=3$, $x\ge4$ | $x=4,\ y\ge w$ |
| $a=4$ | $x\in J_k$ for $k\le2$ and $x\prec_{p_k}y$ |
| $a>4$ | No extra requirement |

Only the cases in the table require checking. These are necessary invariants for members of our construction. We do **not** put every row satisfying them on the board.

## 5. Upper masks and their answers

Besides the cuts, the following are our allowed upper masks. Write $d$ for their first move and $l$ for their last visible input, with $d\le l$. The active outputs are the entries from $d$ through $l$. A spacing requirement at level $r$ means $\prec_r$ between consecutive active outputs. It is vacuous for a single output. All moved outputs must still avoid $[5,n]$.

1. **First move above 4.** Take $d,l\in J_k$. All nonfinal active outputs are in $J_k$. Use spacing $r\ge0$. For each level $m$ in the last two columns of the table in §3, require either $r\ge m$ or $l<G_m(d)$.
2. **First move 4.** A single output at 4 may be arbitrary above $n$. Otherwise choose $k\le2$, with $l\le T_k$ and all nonfinal active outputs in $J_k$. Use either spacing $p_k+1$ or spacing $p_k-1$. In the latter case also require every nonfinal active output to be strictly below $G_{p_k}(f(4))$.
3. **Two adjacent inputs.** Allow $d\ge N$, $l=d+1$ with any increasing active outputs starting above $d$. This exception may cross an interval boundary.

An upper mask in this list satisfies §4 automatically. Here is how to answer it on the left. For a cut use the same prescription on surviving values. A right mask with no surviving required moved arrow can be answered by a cut, with the rank-zero exception described below.

If $g(0)\le4$, take the initial entries $f(g(i))$ through input 2 and include input 3 if $g(3)=4$. Stop at saturation. Use this rule when a required visible move occurs in those entries. The mask $f$ fixes all these **input ranks**. Thus these entries give the required equations and the correct first move. If none occurs, use the cut at $f(\delta g)$. No moved destination in $[5,n]$ is possible. An input at least 4 cannot move to a destination at most 4. The remaining fixed and saturated equations follow from the stopping rule. This includes right masks fixing all four small inputs.

If $g(0)>4$, the first move is 0. When $b=f(g(1))$ is visible, take $(b-1,b,c)$ with $c=f(g(2))$, dropping $c$ on saturation. We have $b-1\ge N$. If $b=s$, use $P_0$. This is the one place we use the freedom to omit rank 0 when its image is visible. When $f(g(0))=s$, the cut also satisfies rank 0.

### Why the resulting rows are available

The short table in §6 includes `LOW`, every terminal 4 replaced by any larger allowed value, and the exceptions with $x\le3$ from §4. This deals also with a surviving fourth input, since the only projections with $g(3)=4$ are $(0,1,2,4)$ and $(0,1,3,4)$. Include separately every list of length two with both entries at least 4 and both outside $[5,n]$, as well as all allowed singletons. The only possible visible moved anchor for such a pair on the left is the first entry going to the second, an upper answer with a single active output. When a list of length two begins below 4 and ends above 4 it is covered by replacing the terminal 4 in the corresponding low pair.

For $a=2,3$ and $x\ge4$, any surviving pair $x,y$ from §4 keeps $x$ unchanged. An upper mask moving 4 stops below $w$. One moving $w$ stops below $V$, including the adjacent-input exception. Thus the resulting triple is among the five extra seeds of §6, allowing an increase at the last entry.

For $a=0,1,4$ first suppose $x$ stays fixed and $a$ does too. Increasing $y$ preserves its requirement. If $d>4$ and $x$ moves while $y$ survives, the ordinary case has $x,y\in J_k$ and $f(x)\in J_k$. For the required level $m$, the inequality $l\ge y\ge G_m(x)\ge G_m(d)$ forces spacing at least $m$. This gives $f(x)\prec_m f(y)$. In the adjacent-input exception the two values cannot both survive with $x$ moved, since $y>2x$. The same argument applies to a cut by retaining only the visible entries.

Suppose $d=4$, $x\ge4$ and $a\in\{0,1\}$. With $y$ visible, $f(x)$ is a nonfinal active output in $J_k$. For $a=0$ we must have $k\ge1$ since $y\ge A$, and for $a=1$ we must have $k\ge2$ since $y\ge B$. Even $p_k-1$ suffices for the required level 6 or 12. All resulting triples beginning with 0 or 1 and with $x\ge4$ are explicitly admitted in §7. A triple beginning with 4 and preserved first entry is admitted in §5.1 below.

If $d=4$ and $a=4$, three surviving values give a new triple $(a',b,c)$ with $a'=f(4)>4$. Both $a'$ and $b$ are in $J_k$. We have either $b\prec_{p_k+1}c$, or $b\prec_{p_k-1}c$ and $b<G_{p_k}(a')$. These two cases give the spacing needed when this triple is used on the left.

### 5.1. Reusing the triples beginning at or above 4

Include the triples $(4,x,y)$ of §4, the two kinds of $(a',b,c)$ just obtained, and the triples $(b-1,b,c)$ used in the rank-zero exception. Each has a full answer against every right mask. For any three-entry left list $(u,v,z)$ the only case with two moved visible anchors is $g(0)=1,g(1)=2$. It forces $u\mapsto v\mapsto z$ in the answer. With one anchor use a single moved value, with none use a cut.

- For $(4,x,y)$ interpolate at level $p_k-1$ between $4\mapsto x$ and $x\mapsto y$. All nonfinal active outputs are in $J_k$ and below $G_{p_k}(x)$. The result is of the second upper kind.
- For $(a',b,c)$ interpolate at level $p_k$ in the first case and $p_k-2$ in the second. In the second case $l=b<G_{p_k}(a')$. Every other required level is at most $p_k-2$. Both results are of the first upper kind. In particular the level 0 case is legitimate.
- For $(b-1,b,c)$ the two inputs are adjacent, exactly the third upper kind.

These triples satisfy §4 on the right. The special treatment of $d=4$ is what makes the extra two ranks affordable. A mask moving 4 need only turn a triple beginning with 4 into one beginning strictly higher. The latter never again needs to preserve its first entry when used on the right of an upper mask.

## 6. Finite table for short left masks

Run `python check-dd-two-ranks.py` with Python 3.10 or later and assertions enabled. The calculation uses exact fractions. It excludes no choice of large right-side entries, since a left mask with at most five visible entries saturates at every destination above 4.

The seeds are the following.

- The 26 lists `LOW`, and each of them ending in 4 with that 4 replaced by $N$.
- $(0,3,V)$, $(1,3,U)$, $(2,4,w)$, $(2,w,V)$, $(3,4,w)$.
- The starter $(1,2,4,J,e)$ where $J$ is the symbol $41/8$.

For every short row $p$ and projection $b$, the required visible pairs are exactly $(p_i,p_{b_i})$ for $b_i<|p|$. When none moves, the cut rule applies. The function `recipe` proposes up to five initial entries and `audit` checks the actual pairs, independently of the proposal rule. There are three possible outputs.

1. **First move below 4, last forced input at most 4.** Add the proposed row to the short table. The program checks the first move, all prescribed values, strict increase, stopping position, §4 and the link conditions of §8.
2. **First move at least 4.** Ignore the proposed fillers. The moved inputs belong to one of $[4,w)$, $[w,V)$, $[V,e]$, as do the nonfinal moved outputs. When there are at least two moved inputs, all symbols above 4 used in the moved pairs are above the symbol $N$. Thus all such large values in the first interval are in $J_2$. If $d=4$, this is an upper mask of the second kind with $k=2$. Otherwise it is of the first kind. Fill using level 18. A single active input needs no interpolation.
3. **First move below 4, last forced input above 4.** Keep the first five proposed values and all later anchors. The outputs strictly below 4 form one of $(),(0),(1),(0,1)$. Among the outputs at least 4, all except the last belong to a single $J_k$ after ignoring the possible initial 4. There is no $N$ here. The only prefixes with 4 as first high entry are $(4,\ldots)$ and $(0,4,\ldots)$. Whenever the prefix below 4 is $(0,1)$, input 2 goes to $w$, the last visible input is exactly $w$, and its value is at least $V$. The checker verifies these facts. Fill beyond the five specified positions by level 18. Between forced anchors the next input is at most the preceding output, as in §3. At the transition from the five specified positions to the first later anchor, the latter input can exceed the preceding output. In that case **both** this input and the preceding output are symbols strictly below the new target. The test below explains the extra interval check needed in this case.

For clarity about the last interpolation, let $u\mapsto y$, $v\mapsto Y$ be successive retained anchors from input 4 onward. If $v>y$, it suffices that $v$ be in $y$'s interval. Then $G_{19}(v)\le\min(Y,T_k)$ bounds $G_{18}^{v-u}(y)$. The checker tests this alternative directly, using the order of the symbols. As before, we keep every inserted entry in the same interval as the preceding output.

Include also every short table row ending above 4 with that **final** entry raised to any larger visible value. The projection below 5 stays the same. As a left mask, its last output never occurs as the input of a moved visible anchor, since a move needs a later visible entry. If the last value occurs as a moved target, it is the last target. Raise just that value in the answer. All spacing conditions, nonfinal constraints and lower bounds persist. A raised last output can be an input in the fixed prefix only if there are no surviving moves, handled by a cut. These observations also allow the final target of the long and upper answers to be raised on demand.

The calculation gave the following counts.

| Test | Count |
|---|---:|
| Short templates before terminal increases | 226 |
| Symbols above 4 including $N$ | 87 |
| Short row and projection pairs | 5,876 |
| Pairs with a surviving move | 2,581 |
| Distinct short proposals with their forced pairs | 301 |
| Distinct upper proposals with their forced pairs | 675 |
| Distinct long proposals with their forced pairs | 82 |

The reference to distinct proposals counts the pair of a proposed prefix and its anchor list. The whole board can be much larger.

## 7. Closing the long rows under full answers

The long rows from §6 and the two classes of triples $(0,x,y),(1,x,y)$ with $x\ge4$ in §4 are the remaining sources. Give them full answers, even on the largest inputs. We describe explicitly which descendants to include. No infinite process of choosing faster growth rates is needed.

### 7.1. The descent on small entries

Call entries at least 4 high. For the long masks the list $v$ of entries strictly below 4 is one of the following four lists. If a full answer still has first move below 4, its possible new lists are

| Old $v$ | New $v$, when an active move survives |
|---|---|
| $(0,1)$ | $(1)$, $(0)$, or $()$ |
| $(1)$ | $(0)$ |
| $(0)$ | $()$ |
| $()$ | No such answer |

Here $(1)$ and $(0)$ denote one-entry lists. To check the first row, if $g(0)=1$ then the answer starts with 1, and its next visible value, if any, is at least the old third value. If $g(0)\ge2$ the first output is already high. If $\delta g=1$ the answer fixes 0 and sends 1 to a high point. All later first moves give upper answers. For the second row the new first move can only be 1, so 0 is fixed. For the third it can only be 0, and the first output is high. In the last row every possible first move is at least 4.

The arrow from $(0,1)$ to $(1)$ has consecutive prescribed inputs 0 and 1 if both are present. Thus there is no hidden gap to fill below 4. If the first high value is 4, one special gap described below can occur. In all other cases gaps between high anchors have exactly the form of §3. After leaving the initial $(0,1)$ class there is no new first move 2 on this descent.

When a row has consecutive large entries spaced at level $r$, interpolation yields level $r-1$ in the next row. All its nonfinal large outputs remain in the interval of the old nonfinal large outputs. Indeed a nonfinal target used to start an interpolation comes from a nonfinal source entry. If the new first move is above 4, all active inputs also lie in that same interval, since each requires a later visible source entry. If the new first move is 4, its later active inputs are at most the top of that interval. A single active input can always be handled separately. These facts are used in every case below.

### 7.2. Rows from the finite table

Start at level 18. At most four answers take us to an upper row, leaving level at least 14. If the upper first move is 4, the source was a row beginning with 4 or with $0,4$, since a row with prefix $(0,1)$ starts its high entries at $w$ and any $(1)$ descendant starts them at least there. Thus in the case of first move 4 at most two levels were spent. Level 16 suffices for the more demanding upper bound $p_2+1=15$.

The special gap occurs when the source begins $(0,4,z,\ldots)$ and the answer must start with 4. Its next prescribed input, if present, is 4 with target at least $z$. Here $z$ is at least $G_{23}(B)$ by the finite table. Put $B,G_{17}(B),G_{17}^2(B)$ at inputs 1, 2, 3. This gives all the spacing needed up to the prescribed value at 4 and stays below $w$. Without a later prescribed input we simply stop at 0. No other long descendant in this case needs a gap starting at 4.

These rows and descendants satisfy §4. For a first entry 0 or 1 followed by a value strictly above 4, that value is at least $B$ and the spacing is at least 12 when a third entry exists. For a first entry 4, a visible third entry puts the second in $J_2$ with spacing at least 14. A list beginning with 4 cannot arise from the initial rows with first large values at least $w$. The low projections are the listed prefixes, possibly with 4 appended, all in `LOW`.

### 7.3. The triples beginning with 0 or 1

Include all the triples of these two types in §4 with $x\ge4$. The only challenge with two moved visible anchors against $(a,x,y)$ is again $g(0)=1,g(1)=2$, now forcing $a\mapsto x\mapsto y$. One-anchor answers with low first move are a singleton or a list $(0,t)$. These are already in §6. High single anchors are upper. It remains to fill the two-anchor answer.

**Starting with 0 and $x=4$.** Use the row

$$
 (4,N,G_4(N),G_4^2(N),y).
$$

Here $y\ge A$. The nonfinal entries above 4 lie in $J_0$ and $G_4^3(N)<A$. The right condition for 4 holds at level 2. Every further active answer is upper, with spacing at least 3 in $J_0$, enough even when the first move is 4.

**Starting with 1 and $x=4$.** Put $Z=G_{12}(A)$. Use

$$
 (0,4,Z,G_{11}(Z),y).
$$

Here $y\ge B$ and $G_{11}^2(Z)<B$. The row satisfies the right condition for 0. The descent takes at most two steps and leaves level at least 9 in $J_1$, enough even for first move 4. If an answer begins with 4 and has a second anchor at input 4, fill inputs 1, 2, 3 with $A,G_{10}(A),G_{10}^2(A)$. The next target is at least $Z$. This gives the right condition for 4 at level 8. All other nonterminal outputs above 4 remain in $J_1$.

**Starting with 0 and $x>4$.** We have $x\ge A$ and $x\prec_6 y$. Fill from $0\mapsto x$ to $x\mapsto y$ using level 4. The row starts with $x$, so its own right use has no extra condition. Its nonfinal outputs are below $G_5(x)<G_6(x)$ and in the interval of $x$. Every active answer is upper of first move $d\ge x$. Its last input is a nonfinal source entry, hence $l<G_6(d)$. This meets all requirements of the first upper kind, since all applicable levels are at least 6.

**Starting with 1 and $x>4$.** Here $x\ge B$ and $x\prec_{12}y$. Fix 0, then fill from $1\mapsto x$ to $x\mapsto y$ using level 9. The row begins $(0,x,\ldots)$ and satisfies the level 6 right condition. Its nonfinal large outputs are bounded by $G_{10}(x)$. There is at most one further non-upper answer, starting at a value at least $x$ and having level 8. Its nonfinal outputs are bounded by $G_{10}^2(x)$. To see the bound, any inserted value following a nonfinal target $t$ uses at most $t$ iterations of $G_8$ by §3, hence is below $G_{10}(t)$. Thus the eventual upper answer has $d\ge x$, spacing at least 7 and

$$
 l\le G_{10}^2(x)<G_{12}(x)\le G_{12}(d).
$$

This pays for level 6 and excludes the two remaining demands, 12 and 14, by the last-input bound. No descendant here can begin with 4.

This completes closure. In particular the upper masks in §5, the allowed short rows and all the long descendants can coexist on the same finite domain. The full-answer verification used only monotonicity and the stated source conditions on long left masks. There is no restriction on how often a new answer can be challenged.

## 8. Why there is no third link

The checker replays the first ten rows and both sides of the split. All the left arguments in that replay have at most five entries. The links $[4,w]$ and $[w,e]$ are consequently witnessed by full squares.

For the upper bound, every visible 2-link in the board belongs to one of the following classes.

| Start | End at least | Last visible input of witness |
|---|---:|---|
| 3 | 4 | 3, or 4 with value $e$ there |
| 4 | $w$ | 4 |
| $w$ | $V$ | $w$ |

For short masks this is `check_links`, and an increased final entry respects the same bounds. The only additional long case with first move 2 is the initial $(0,1)$ class of §6. The descent and the triples in §§5 and 7 introduce no others.

Each board mask fixing 2 preserves this list of interval types whenever both images are visible, ignoring the last-input column. A mask moving 3 with a visible value at 4 has either $3\mapsto4,4\mapsto y\ge w$ or $3\mapsto w,4\mapsto y\ge V$, and stops at 4. A mask fixing 3 and moving 4 stops before $w$. One moving $w$ while fixing 4 stops before $V$. All other relevant left endpoints stay fixed. Cuts only discard intervals. Each factor of a product fixing 2 also fixes 2 because masks are inflationary. This proves the assertion about repeated transports.

Finally let a product with first move 2 be $F D G$, with $D$ its rightmost factor of first move 2. All factors fix 0 and 1, and $G$ fixes 2. Put $x=D(2)$, $X=F(x)$. If the product has a visible link then $G(X)\ge X\ge x$ and $D(G(X))$ is visible. So $D$ has a link and the last-input column applies. If $X=x$ the end is at least $D(x)$. Otherwise $x=3$, $X=4$, $D(4)=e$ and the product's end is $e$. This proves the stronger assertion for products. Inside $[4,e]$ there are just two possible starting points, 4 and $w$. Three ordered links are impossible. $\square$

## 9. What arbitrary two-rank tests add

Here is a separate conclusion for complete boards, and even for the rule where the challenger can ask for any two input ranks simultaneously. This gives a way to test a proposed next obstruction without enumerating answers.

**Product inequality.** Let $F$ be any product of board masks, including the empty product. Let $g$ be any board mask and $u<v$. Whenever $F(g(v))$ is visible,

$$
 \boxed{\quad F(g(v))-F(g(u))\ \ge\ F(v)-F(u).\quad}
 \tag{3}
$$

In fact $g$ may also be a product. First take $g$ in the board. Write $F=f_m\cdots f_1$. Starting with the two arrows of $g$ at $u,v$, transport both through $f_1$, then both through $f_2$, and so on. At each stage request just the two current inputs. Final visibility guarantees visibility throughout. The final mask sends $F(u),F(v)$ to $F(g(u)),F(g(v))$. Strict increase proves (3). For a product on the right apply (3) successively to the successive images of $u,v$, always with the same $F$.

**Equivalent local test.** Inequality (3) for all such products and pairs of positions is equivalent to every pair of products $F,g$ having a full answer somewhere in the set of all masks of the same width. One direction follows by strict increase. For the converse, impose every visible moved pair $(F(i),F(g(i)))$, fix inputs below $F(\delta g)$ and interpolate with unit steps between successive prescribed values, jumping to the exact target at the next anchor. Inequality (3) is precisely the space requirement. Stop at the last visible moved anchor, or use the cut when none exists. This proves the equivalence. **There is no conclusion that the new answers belong to the board** or that adjoining them preserves (3).

One useful specialization uses $j(0)=1,j(1)=2$. For every product $P$ with $P(2)$ visible,

$$
 P(2)-P(1)\ge P(1)-P(0).
 \tag{4}
$$

If the challenger can request ranks $0,1,2$ together but cannot choose high ranks, (4) still follows for products $P=F g$ with $g$ a board mask and $F$ any product of masks fixing 2. Indeed the three entries of $g$ can be transported through these factors at the unchanged inputs $0,1,2$. Apply the resulting mask on the left against $j$ at ranks 0 and 1.

### A failure visible in two different ways

Take $d=N+1$. The allowed adjacent-input upper masks include $D$ sending $d-1\mapsto d\mapsto d+1$ and $F$ sending $d\mapsto d+1\mapsto d+2$, with the earlier inputs fixed and saturation after the displayed inputs. For the pair $F,D$, demanding just ranks $d-1,d$ would require

$$
 h(d-1)=d+1,\qquad h(d+1)=d+2.
$$

That is impossible even in the set of all masks. Equivalently the source gap 2 contracts to 1 in (3). Both tested destinations exceed $n$.

The board also allows $g=(d-1,d,d+1)$ in the reset family of §5.1. Requiring ranks 0, 1, 2 for $F,g$ forces the initial list $(d-1,d+1,d+2)$, violating (4) on the next challenge against $j$. Under (2) the permitted answer starts $(d,d+1,d+2)$. The freedom at rank 0 is doing real work. These examples use the families included in the construction. I have not shown that the starter alone forces these adjacent-input masks.

### Next target

For a new negative example I would first demand (3) throughout the product monoid, or at least (4) under every sequence of masks fixing 2. It suffices to check adjacent $u,v$ and a single board mask on the right of (3), by summing and composing. A violation supplies explicit ranks for a positive proof attempt. For a positive result the substantive question is whether the assumption of no third link forces some such contraction **from the starter and its required descendants**, independently of how the intermediate entries were filled. The adjacent-input example isolates the mechanism but leaves that forcing step open.

The new construction does not claim the many distinct cuts or the linear width estimates of the earlier note. Its gain is simultaneous control of two fixed ranks, all the original bounded-destination equations and the full action of every left mask moving any of the first four inputs.
