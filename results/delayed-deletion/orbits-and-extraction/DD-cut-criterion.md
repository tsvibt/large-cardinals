> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-cut-criterion.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# When a DD calculation reaches a Laver period

Research note · 26 December 2026 · Follow-up to [DD-paths.md, §1A](DD-paths.md)

**Status.** I have not proved DD $\Rightarrow$ LT over PA. The main new result identifies the obstruction in the calculation from §1A. It works even for choices that fail.

- The entire score is read at one input of the penultimate set of masks. Even that value is fixed before the answers going into that set are chosen.
- After clipping at the score, all masks in the same valuation class have exactly the same first deletion. One level down, actual board masks reproduce every classical action on a common sequence of positions.
- On a board clipped just after the requested orbit point, the first successful level, if any, must be the first classical level surviving that many passes. This gives a bounded test on a fixed board.
- Four ordinary DD answers suffice for three surviving passes on **any** complete board after clipping. The proof retains all positions in the clipped board and makes no normalization assumption on the starter. It extends the five-mark construction in [the successor note](../laver-reversal-attempts/dd-successor.md).

The main calculation is in §§2–4. Section 5 gives the positive construction. The exact open problem is in §6.

## 1. Conventions

A mask $a$ of width $s$ enumerates a subset of $[0,s)$ in increasing order, starting at input 0. Beyond its list it takes value $s$, including at $s$. The first moved input is $\delta a$ with default $s$. The list length is $|a|$. A cut $P_t$ fixes inputs below $t$ and sends the rest to $s$. Write $e=P_s$, $O=P_0$, and compose right factor first. A DD answer $D$ to $a,b$ satisfies

$$
Da=ab,\qquad \delta D=a(\delta b). \tag{1}
$$

A board is complete if each pair has an answer in the board. DD asks, for every $k$, for such a finite board with a starter $h$ moving zero and $h^k(0)<s$. LT asserts unbounded first-row periods $p_n$ in the classical Laver tables.

Clipping outputs at $w\le s$ gives a complete board of width $w$. Clipping respects composition because masks are inflationary. It replaces each first move by its minimum with $w$.

Use $N=2^n$, $n\ge2$, with 0 denoting the last row. Write $\star$ for application, $i\cdot j=i\star(j+1)-1$ cyclically for composition, $v$ for two-adic valuation with $v(0)=n$, and $C_q=N-2^q$ for $0\le q<n$. Thus $C_0=N-1$. The standard finite identities are

$$
(i\star j)\cdot i=i\cdot j,\qquad
(i\cdot j)\star l=i\star(j\star l),\qquad
J_i(v(j))=v(i\star j),\qquad J_{i\cdot j}=J_iJ_j,
$$

where $J_i(q)=v(i\star 2^q)$ is a mask of width $n$ with $\delta J_i=v(i)$. Its length is the base-two logarithm of the row period. The unit for composition is 0. A nonzero application result exceeds its positive left index, and $i\cdot j\ge i$ for $i>0$. Row entries in one period increase up to the final zero. $J_{C_q}=P_q$ and $C_q\star j$ is $C_q+(j\bmod 2^q)$ for nonmultiples of $2^q$, and zero otherwise. Classical projection to half size is reduction modulo $N/2$. These elementary facts use no unboundedness hypothesis. See [Dougherty–Jech, §§3–4](https://arxiv.org/pdf/math/9209202) and [Hu, §3](https://hexagonmath.org/pdf/2612.03816v1).

### The calculation

Put $S_1=\{h\}$ and start the other positive sets empty. In increasing order of $i$ use the pairs $(i,j)$ with $1\le j<i$, plus $(1,1)$. Call these the scheduled pairs.

For $i\star j\ne0$, insert one answer to each $a\in S_i,b\in S_j$ into $S_{i\star j}$. Make choices independently at each index pair. Skip all zero results. Every positive set is populated by column 1. Write $S_0=\{e\}$ for convenience. The score is

$$
B=\min_{z\in S_{N-1}} z(0).
$$

In particular, $B=s$ means all masks in the last set are empty. The previous comparison showed that $h^k(0)<B$ implies $J_1^k(0)<n$, hence $p_n\ge2^k$. We give the proof again because the intermediate statements matter.

## 2. The score is determined before the final two sets

Put $\alpha=h(0)$ and assume $\alpha<s$. In **every** run, successful or otherwise,

$$
\boxed{\displaystyle
 B=\min_{d\in S_{N-2}}d(\alpha)
 =\min_{\substack{(i,j)\ \text{scheduled}\\ i\star j=N-2}}
 \ \min_{a\in S_i,\ b\in S_j} a\bigl(b(\delta b)\bigr).}
 \tag{2}
$$

Thus a full score is equivalent to $S_{N-2}=\{P_\alpha\}$. Before making any choices for this set the exact test is

$$
\boxed{\displaystyle
\max_{a\in S_i}|a|\ \le\ \min_{b\in S_j} b(\delta b)
\quad\text{for every scheduled }i\star j=N-2.}
\tag{3}
$$

The two sides have a simple meaning. The left side is the longest list at row $i$. The right side is the earliest destination of a first deletion at row $j$. When the inequality fails, no answer to that pair can correct it.

### Proof

**Four residue classes.** Reduction modulo 4 gives the following invariant for each $a\in S_i$.

| $i\bmod 4$ | Forced data |
|---|---|
| 0 | $\delta a>\alpha$ |
| 1 | $a(0)=\alpha$ |
| 2 | $\delta a=\alpha$ |
| 3 | $a(0)>\alpha$ |

To verify it induct on the construction. A left mask in class 0 fixes 0 and $\alpha$ and preserves the four tests by (1). A left mask in class 1 sends first move 0 to $\alpha$ and every positive first move above it. A left mask in class 2 fixes 0 and raises $\alpha$ strictly. On an odd right operand $b$ this gives $D(0)=a(b(0))>\alpha$, and on an even operand $\delta D>\alpha$. Class 3 sends all first moves above $\alpha$. These are the four classical rows modulo 4.

**One-sided product rule.** For every scheduled pair and every $a\in S_i,b\in S_j$ there is $c\in S_{i\cdot j}$ with $c\le ab$ pointwise. If $i\star j=0$, use $c=a$, since $ab\ge a$ and $i\cdot j=i$. Otherwise choose the inserted $D\in S_{i\star j}$. Now $ab=Da$ and the new pair $(i\star j,i)$ is scheduled with a larger first index and the same target composition index. Repeat until the zero case. This is unconditional.

For odd $l\ge1$ and $z\in S_l$, there exists $d\in S_{l-1}$ such that $z(0)\ge d(\alpha)$. For $l=1$ use $e$. Otherwise $z$ was inserted by some $i\star j=l$ with $i$ even and $j$ odd. Thus $a\in S_i$ fixes 0 and $z(0)=a(b(0))$. Inductively $b(0)\ge c(\alpha)$ for some $c\in S_{j-1}$. Bound $ac$ from below by a member of $S_{i\cdot(j-1)}=S_{l-1}$, using $a$ directly if $j=1$. Conversely for every $d\in S_{l-1}$ with $l>1$, its answer to $h$ in column 1 sends zero to $d(\alpha)$ since $d$ fixes 0. Taking minima at $l=N-1$ proves the first equality of (2).

Every $d$ inserted at $N-2$ has $\delta d=\alpha$ by the four-class invariant. Consequently (1) gives $d(\alpha)=d(a(\delta b))=a(b(\delta b))$. This proves the second equality. A mask with first move $\alpha$ that saturates at $\alpha$ must be $P_\alpha$. This also proves (3).

## 3. What a positive score forces at every earlier row

Clip at $B$. In this section use the same symbols for the clipped masks and sets, so the new marker is $B$. Then $S_{N-1}=\{O\}$.

**Exact products.** Every scheduled pair admits an answer at the indicated tag, including all skipped zeros, and

$$
S_i S_j\subseteq S_{i\cdot j}. \tag{4}
$$

Induct down the rows and up the columns. For $i\star j\ne0$, the inserted answer $D$ satisfies $ab=Da$ and (4) follows from the higher row. For $i\star j=0$ we need $a(\delta b)=B$. If $j=1$ this is the last row of positive tags, whose masks are empty. Otherwise $b$ was generated by some $x\in S_t,y\in S_u$ with $t\star u=j$, $u\le t<j$. By the earlier column $ax\in S_{i\cdot t}$. The pair $(i\cdot t,u)$ is already handled and has application zero, so $(ax)(\delta y)=B$. This is $a(\delta b)$. It implies $ab=a$ and the identity is the required answer.

In particular $h^k$ lies in the class of the classical composition power of tag 1. A classical mask is empty exactly at tag $N-1$, by its value at zero. Therefore if the actual power remains visible, its classical counterpart does too. The $k$ inputs of the latter's orbit are strictly increasing and below $|J_1|$, proving $p_n\ge2^k$.

**Predecessors.** For $1\le l<N$ one has the equality of sets

$$
\{\delta z:z\in S_l\}=\{d(0):d\in S_{l-1}\}. \tag{5}
$$

The right-to-left direction uses column 1. The other direction follows by induction on $l$, starting with $e(0)=\delta h$. If $z$ was inserted by $a,b$ at $i\star j=l$, write $\delta b=c(0)$ with $c\in S_{j-1}$. Then $\delta z=(ac)(0)$ and $ac\in S_{l-1}$ by (4), or by $c=e$ if $j=1$.

**Cut rigidity.** For $0\le q<n$ there are positions $\phi_q$ such that

$$
S_{C_q}=\{P_{\phi_q}\},\qquad
0=\phi_0\le\phi_1\le\cdots\le\phi_{n-1}\le\phi_n=B,\qquad
\delta a=\phi_{v(i)}\quad(a\in S_i).
\tag{6}
$$

The marks strictly increase until reaching $B$.

Indeed $C_q\cdot(C_q-1)=N-1$ for every $q$. Thus for any $a\in S_{C_q}$ and $d\in S_{C_q-1}$, $ad=O$, so $|a|\le d(0)$. By (5), $|a|$ is at most **every** first move in its own set. Since $\delta a\le |a|$, the entire set is one cut. For $q=0$ the cut is empty. For $q<r<n$, the skipped pair $(C_q,C_r)$ gives $P_{\phi_q}(\phi_r)=B$, yielding the order.

For $v(j)=q$ and $j\ne C_q$, we have $j<C_{q+1}$ and $C_{q+1}\star j=C_q$. Consequently $P_{\phi_{q+1}}(\delta b)=\phi_q$ for every $b\in S_j$. If $\phi_q<B$, this forces $\delta b=\phi_q<\phi_{q+1}$. If $\phi_q=B$ then $P_{\phi_{q+1}}=e$ and the same equality of first moves follows. Taking $j=2^q$ for $q<n-1$ also proves strictness before saturation.

**An alternative exact score formula.** Now use the original, unclipped sets. Then

$$
 B=\min_{1\le q\le r<n}\ \min_{a\in S_{C_q},\ b\in S_{C_r}} a(\delta b).
 \tag{7}
$$

After clipping at $B$, (6) makes every displayed value saturate. Conversely the term $q=r=1$ already gives $B$ by (2). In particular one can compute the score by finding the largest clipping width at which the $n-1$ indicated sets are singleton cuts in nondecreasing order. The pointwise formula uses the **output** at a first deletion. Merely knowing its input rank does not recover the score.

## 4. How much classical structure is forced

Write $H=N/2$ and $T=\phi_{n-1}$. Continue using the clipping of §3. There is a loss of at most one level in reading off classical actions. For **every** $a\in S_i$ and $0\le q<n$,

$$
\min(a(\phi_q),T)=\phi_{\min(J_i(q),n-1)}. \tag{8}
$$

For $i\ge H$ and $q<n-1$, apply its row to a mask tagged $2^q$ and use (6). This column is scheduled, even if the result is zero. For $i<H$ positive, $P_T a\in S_{H+i}$ by (4). Apply the high case to that mask and use classical projection. The remaining cases follow from inflationarity at $T$ and the identity at tag zero. This proves (8) without asserting any equation between two arbitrarily chosen representatives.

### No search over levels is necessary on a fixed clipped board

Fix a starter with $k\ge2$ visible passes. Work on the board clipped at **exactly** $w=h^k(0)+1$. Look for a run of score $w$ at any level $n\ge2$. If the search succeeds, take the least such level.

First $T<w$. If $T=w$ then $S_H=\{e\}$. For $n\ge3$ we can use $S_{H+i}$ as the sets of a triangular calculation at level $n-1$, retaining only $h$ for index 1. Indeed $h\in S_{H+1}$ by composition. For $i>j$ take the high pair $H+i,H+j$, and for the initial pair use $H+1,1$. For a nonzero application at the smaller level the output lies in the indicated high set. When building the new run simply keep the masks actually used. Its last set is empty in action, contradicting minimality. The case $n=2$ cannot support two passes since $J_1=(1)$ at that level.

Now (6) gives $n\le w$ and $T\le h^k(0)$. By (8) the classical orbit at level $n-1$ has already disappeared by pass $k$, while at level $n$ it survives by §3. Thus

$$
\boxed{\ n=\min\{r:(J_1^{(r)})^k(0)<r\}\le w\ },
$$

where the superscript $(r)$ denotes the level. In fact $(J_1^{(n)})^k(0)=n-1$ by projection, and $T=h^k(0)$ by (5) applied to the class of the $k$th power and its successor. In the latter argument the class of the power is different from $N-1$, so a positive successor exists.

This is a bounded decision procedure on the specified clipped board. Check levels through $w$ for the first classical survival. If there is none, no run works. If there is one, test only that level by (3). This can be computationally enormous. Projection of an existing run down to a clipped board is always possible, since one may discard extra representatives. Lifting a choice from a clipped board back to its parent need not be possible by the same argument.

### A concrete constraint at four passes

Take the tight starter $h(0)=1,h(1)=2,h(2)=4$ with $h(4)$ visible. A successful run clipped immediately after $h(4)$ would, at the least working level, force

$$
4<g(3)=\phi_5<r(3)=\phi_6<\phi_7<h(3)=\phi_8,
\qquad h(3)-4\ge4\bigl(g(3)-4\bigr), \tag{9}
$$

where $r\in S_2$ answers $h,h$ and $g\in S_3$ answers $r,h$. Indeed classical level nine has only three surviving passes, so $n-1\ge9$. Projection and (8) force the marks through 4 to be $0,1,2,3,4$, and give the displayed images using rows $1,2,3$. Rows $16,48,112$ send the pair of indices $(4,5)$ respectively to $(5,6),(6,7),(7,8)$ at level nine. The images on the actual board are visible, so each of those three successive gaps has size at least $\phi_5-4$. This is the gap argument from [the trimming note](../laver-reversal-attempts/dd-trimming.md) under the weaker triangular assumptions.

If $h(3)=8$, all the first nine marks are therefore consecutive. Clipping at 9 must exhibit every classical level-nine mask. For example row 12 must give $(0,1,4,5)$. This shows specifically why the earlier width-nine example with 116 masks, though sufficient for three passes, cannot be the entire width-nine projection of a successful four-pass calculation with this starter. This is a necessary condition on the method. It is not a claim about all four-pass DD boards.

## 5. Four local answers suffice for three passes

Here is an unconditional positive case of the selection problem. It uses the original positions, including any extra positions in between orbit points.

**A closure observation.** Every complete board is already closed under composition. Given $a,b$, choose $D$ by (1). If $D=e$, then $ab=a$. Otherwise replace $(a,b)$ by $(D,a)$ without changing the product. The ordered pair of first moves changes from $(u,v)$ to $(a(v),u)$. The sum cannot decrease. If it stays equal then $v<u$ because this step had a nonidentity answer. At the next step, either we stop or the sum strictly increases. The upper bound $2s$ forces termination, at which point the product is a board mask. This argument only follows second children of the path procedure from the earlier note.

Also the board contains $O$ if it has a starter. Otherwise choose a mask $a$ moving 0 with maximal $a(0)<s$. An answer $b$ to $a,a$ has $\delta b=a(0)>0$. An answer to $b,a$ sends 0 to $b(a(0))>a(0)$, a contradiction. Answering $a,O$ now gives exactly $P_{a(0)}$. In particular all cuts at the surviving orbit points and the identity are present.

**Construction.** Suppose $0\mapsto a\mapsto b\mapsto c$ under $h$ is visible. Clip at $s=c+1$. Choose any four answers, writing $\triangleright$ for each individual choice,

$$
r=h\triangleright h,\qquad g=r\triangleright h,\qquad
q=g\triangleright h,\qquad u=q\triangleright q.
$$

Put $v=g(a)$, so $b<v<c$. The squares give the following data. Each mask fixes below the first input displayed. The output at the last input is $c$ and every subsequent input saturates.

| Mask | Inputs | Outputs |
|---|---|---|
| $h$ | $0,a,b$ | $a,b,c$ |
| $r$ | $a,b$ | $b,c$ |
| $g$ | $0,a,b$ | $b,v,c$ |
| $q$ | $b,v$ | $v,c$ |
| $u$ | $v$ | $c$ |

For instance $g r=r h$ at $0,1,\ldots,a-1$ gives $g=r h$ on those inputs. At $b$ the value $g(b)=c$ follows by using input $a$ in this same square. The next square gives $q(b)=v$ and $q(v)=c$. In particular the unknown values in the gaps are retained.

Assign primitive tags $1,2,3,4,8,16$ the masks $h,r,g,q,u,P_c$ respectively. For $0\le i<32$, take the word of those among $16,8,4$ occurring in the binary expansion of $i$, in descending order, and append the remainder modulo 4 as a single primitive if nonzero. Let $L_i$ be the composed mask of this word. The empty word gives the identity. For example $L_{11}=ug$ and $L_{15}=uqg$. All these masks belong to the clipped board.

**Verification.** The following entries denote the word for the product of the row mask and column mask.

| | $h$ | $r$ | $g$ | $q$ | $u$ | $P_c$ |
|---|---:|---:|---:|---:|---:|---:|
| $h$ | 11 | 13 | 15 | 17 | 1 | 1 |
| $r$ | 11 | 14 | 15 | 18 | 2 | 2 |
| $g$ | 7 | 11 | 15 | 19 | 3 | 3 |
| $q$ | 5 | 6 | 7 | 12 | 20 | 4 |
| $u$ | 9 | 10 | 11 | 12 | 24 | 8 |
| $P_c$ | 17 | 18 | 19 | 20 | 24 | 16 |

Here are the details controlling the possible gaps.

- $hh=rh=gr$ by the first two squares. For $t<a$, $gr(t)=g(t)<v$, so this agrees with $ug(t)$. At $a$ the common value is $c$, and beyond $a$ both saturate. Also $gh=qg$ by the third square.
- $hr=uqh$ and $rr=uqr$. Below $a$, $r$ fixes inputs and $q,u$ fix the relevant images below $b$. At $a$ both equalities give $c$ on each side. Beyond $a$ they saturate.
- $hg=rg=gg=uqg$ sends 0 to $c$ and saturates thereafter.
- For $x=h,r,g$ we have $xq=P_c x$, since $q$ fixes below $b$ and moves $b$ past the last input of $x$. Also $xu=xP_c=x$.
- $qq=uq$ is the fourth square. Similarly $qu=P_cq$ and $uu=P_cu$ by the last-input argument. The other entries are immediate from the words and the cuts.

The companion checker reduces each of the $32^2$ concatenations of two words by this six-by-six table, always taking the first reducible adjacent pair. In every case it terminates at the word for $i\cdot j$ computed independently from the classical application recursion. This is a finite verification for the abstract words, independent of the width or the gap sizes.

It follows that $L_iL_j=L_{i\cdot j}$. On the marks $0,a,b,v,c$ the six primitive masks have the six classical actions, so their products have the classical actions there too. Their first moves are the corresponding marks by $\delta(xy)=\min(\delta x,\delta y)$. Therefore $L_{i\star j}L_i=L_i L_j$ with the required first move. This establishes all the DD squares, and in particular the triangular calculation succeeds at level five. The construction works for arbitrary choices of those four answers, once they are reused in the indicated words.

## 6. The remaining obstruction

For the width-five example $h=(1,2,4)$, fill the gaps between forced outputs as early as possible and stop after the last requirement. At level five, $24\star6=30$. That rule has already placed the identity into $S_{24}$ and $(0,3)$ into $S_6$. Their answer is necessarily $(0,3)$. The length test (3) fails because $5>3$, and the score is at most 3. The four-answer construction on the same board attains 5. This failure is decided before choosing any answer in $S_{30}$.

For the general reversal it suffices to show that for unbounded $k$, on some DD board clipped after pass $k$, one can arrange (3) through row $N-3$ at some level. This condition involves only earlier masks. The proof also shows the cost of that method. It would recover all the classical actions one level lower on the same underlying set of marks. In particular a proof that stays on an arbitrary given board would have to explain where the marks in (9) come from. The arithmetic implication allows changing the starter and board.

The four-answer proof closes because the last required output of each of $h,r,g,q,u$ is the marker's immediate predecessor. With another orbit point visible, the products justified by saturation need no longer have those values. For example $hh(b)=h(c)$ becomes visible while the three-pass identification with a mask saturating after $a$ cannot persist. Extending the proof requires new identities or a way to satisfy the length tests without an entire composition representation. I have not proved either for unbounded survival.

### Reproducibility

Run `python3 check-dd-cuts.py` with assertions enabled, Python 3.10 or later. The abstract product calculation is the finite part of §5. The other tests check the score and the induced actions on 200 seeded random runs and classical examples through level eight, and check the three-pass construction on 95 generated complete boards through width twelve. They do not assume or test unboundedness.
