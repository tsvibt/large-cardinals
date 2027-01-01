> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-paths.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped; one link label reworded. Not peer reviewed.

# From a single DD calculation to a classical Laver period

Research note · 26 December 2026 · [Research overview](../laver-reversal-attempts/DD-research-handoff.md) · [Original orbit question](../orbit-splitting/README.md)

**Status.** The implication DD $\Rightarrow$ LT over PA remains open in this investigation. I prove a conditional comparison with the actual classical period and isolate a weaker sufficient condition. The comparison uses a single finite calculation of $h^2$. Each individual choice in the calculation is an ordinary DD answer. Even different occurrences of the same ordered pair may receive different answers.

**Two routes.** Section 1A gives a construction that always finishes on every DD board. A single inequality on the last set of masks would suffice. Sections 2–6 give a table-free sufficient condition with the following consequence.

**Theorem.** Suppose $h^k(0)$ is visible, $k\ge2$. If the calculation of $h^2$ in §2 finishes and all its resets have the same count $m$, then $m=2^n$ and the first-row period at level $n$ is at least $2^k$. In fact the classical starter at that level survives exactly as many passes as $h$.

The calculation contains all the later powers, including the first one to disappear. This makes it possible to recover their survival times without labeling an entire board. In §7 a width-nine example admits the calculation despite admitting no full Laver labeling at any level on that board.

## 1. The two finite statements

A mask $a$ of width $s$ enumerates an increasing subset of $[0,s)$ starting at input zero. Missing values and the value at $s$ are $s$. Write $e$ for the identity, $O$ for the empty list (the constant map to $s$), $|a|$ for length, and $\delta a$ for the first moved input with default $s$. Products are function composition, right factor first. A DD answer to $a,b$ is a mask $D$ on the board with

$$
Da=ab,\qquad \delta D=a(\delta b). \tag{1}
$$

A complete board admits an answer for every pair. We can include the identity since $e,b$ has answer $b$ and $a,e$ has answer $e$. DD asks for such a finite board for each $k$ with a starter $h$ satisfying $\delta h=0$ and $h^k(0)<s$.

LT asserts that the periods $p_n$ of row 1 of the classical Laver tables are unbounded. Use cyclic indices $0,\ldots,N-1$ at level $n$, with $N=2^n$ and $0$ representing the last row. Write $\star$ for application and

$$
i\cdot j=i\star(j+1)-1\pmod N
$$

for composition, with unit $0$. The standard finite identities give

$$
i\cdot j=(i\star j)\cdot i=(i\cdot(j-1)+1)\cdot i. \tag{2}
$$

For $i>0$, a nonzero $i\star j$ exceeds $i$. The row periods divide $N$ and a nonunit row has period dividing $N/2$. Put $v(0)=n$ and use ordinary two-adic valuation for nonzero tags. The classical masks at width $n$ are

$$
J_i(t)=v(i\star 2^t),\qquad J_0=e,\qquad
J_{i\cdot j}=J_iJ_j,\qquad
\delta J_i=v(i),\qquad v(i\star j)=J_i(v(j)).
$$

Thus $J_{i\star j}$ is a DD answer to $J_i,J_j$. The row period of $i$ equals $2^{|J_i|}$. Also $J_i=O$ exactly when $i=N-1$, by evaluating at 0. These are finite facts, independent of unboundedness. See [Dougherty and Jech, §§3–4](https://arxiv.org/pdf/math/9209202) and [Hu, §3](https://hexagonmath.org/pdf/2612.03816v1). The use of a coherent successor in the project is described in [the earlier note](../laver-reversal-attempts/dd-successor.md).

## 1A. A shorter proof target using just the last set of masks

This is the route I would pursue first. It removes the termination question completely. It uses the classical indices as a schedule. The separate argument in §§2–6 explains how such indices can arise from DD histories alone.

Fix **any** $n\ge2$ and **any** complete DD board with starter $h$. Make $N-1$ sets $S_1,\ldots,S_{N-1}$, initially empty except $S_1=\{h\}$. Process the rows $i=1,\ldots,N-1$ in order.

- Use the columns $1\le j<i$, together with the single initial pair $(1,1)$.
- If $i\star j=0$, skip the pair entirely.
- Otherwise, for each $a\in S_i$ and $b\in S_j$, place one DD answer to $a,b$ in $S_{i\star j}$. Different index pairs may use different answers even when the two masks agree.

No other entries are added. This always finishes. Every insertion goes to a strictly later row, and column 1 populates every set. No simultaneous choice constraint has been imposed. Define the one number

$$
B=\min\{a(0): a\in S_{N-1}\}.
$$

**Last-set theorem.** For every choice made above, if $h^k(0)<B$ then the classical starter at level $n$ survives $k$ passes. In particular $p_n\ge 2^k$.

Here is the key point. Emptiness of the last set's masks forces *all* the skipped zero equations, even though the construction never tested them.

**Proof.** Clip outputs at $B$, now the end marker. We may assume $B>0$. Clipping respects composition because all masks are inflationary. It replaces the first move by its minimum with $B$, so (1) survives. Keep the same sets of clipped masks and write $h$ also for its clipping. Every member of $S_{N-1}$ is now $O$. Put $S_0=\{e\}$.

For each scheduled pair $i,j$, including the skipped pairs, we prove both that the required answer exists in $S_{i\star j}$ and that

$$
a\in S_i,\quad b\in S_j\quad\Longrightarrow\quad ab\in S_{i\cdot j}.
$$

Induct on rows in **decreasing** order, and within a row on columns in **increasing** order. Composition $i\cdot t$ is at least $i$ for positive $i$. We use the classical left action law $(i\cdot t)\star u=i\star(t\star u)$. It follows by induction on $u$ starting at 1 from the definition of composition, the successor rule and left distributivity.

If $w=i\star j\ne0$, use the answer $D$ already placed in $S_w$. Since $w>i$, the inductive product statement for $(w,i)$ gives $ab=Da\in S_{w\cdot i}=S_{i\cdot j}$.

Suppose $i\star j=0$. For $j=1$ we have $i=N-1$, so $a=O$ and $a(\delta b)=B$. For $j>1$, the construction of $b$ gives $x\in S_t,y\in S_u$ with $t\star u=j$, $u\le t<j$, and $\delta b=x(\delta y)$. The earlier column $t$ gives $ax\in S_{i\cdot t}$. The pair $(i\cdot t,u)$ is already handled because its left index is at least $i$ and $u<j$. Its application is zero by the left action law. Thus its answer is $e$, so

$$
a(\delta b)=(ax)(\delta y)=B.
$$

This proves the first-move test for $e$. It also gives $ab=a$, since $b$ fixes every input below $\delta b$ and both sides saturate thereafter. This gives the product statement by $i\cdot j=0\cdot i=i$.

In particular, column 1 puts $h^t$ into the set indexed by the $t$-fold classical composition power of 1. If the classical starter has disappeared by pass $k$, that index is $N-1$ and $h^k$ has disappeared after clipping. This contradicts $h^k(0)<B$ in the original board. The period estimate follows as in §4. $\square$

**The exact remaining problem for this route.** Can DD make $B$ exceed $h^k(0)$ for unbounded $k$, allowing the board, level and all local choices to vary? The argument gives the upper bound $B\le h^{K_n+1}(0)$ for every run, where $K_n$ is the classical starter's survival time. A lower bound with unbounded survival would give the reversal. Conversely, classical choices give $B=n$ at width $n$. This shows why the lower bound carries the whole difficulty. It also gives a finite optimization problem on each fixed board, with no recursion that might diverge.

There is an important restriction on a possible proof. On the width-five and width-nine boards of §7 the least-entry rule gives $B=2,3,4,3,3,3,3$ at levels 2 through 8 respectively. Thus raising the level can move the minimum **down**, and arbitrary choices fail even for three passes. Yet at level five the alternative choices of §7 satisfy every scheduled pair and give $B=s$ on both boards. The width-nine board shows why restricting to earlier columns matters.

## 2. How to calculate with histories of masks

A path $A=(a_0,\ldots,a_i)$ starts with $a_0=e$. Each $a_{j+1}$ answers $a_j,h$. Its degree is $i$, its endpoint is $a_i$, and it has $i+1$ entries. Write $E=(e)$ and $U=(e,h)$. Every positive path starts with $U$. We use paths to remember how a composite arose.

Define a calculation $M(A,B)$ by the following rules. A successful calculation means a finite tree of these calls. No termination assumption is implicit.

1. If either path has degree zero return the other.
2. Otherwise write $a,b$ for the endpoints. Remove the last entry of $B$ to get $B^-$, ending in $b_0$. First calculate $X=M(A,B^-)$, with endpoint $x$.
3. If $x=O$, **reset**. Record the number $R=\deg X+1$ and return $A$.
4. If $x\ne O$, choose any answer $D$ to $a,b$. Append it to $X$ and return the result of the second call $M(X^\frown D,A)$.

The root is $M(U,U)$. The only numerical record made by these rules is the size of a path at a reset.

**Path lemma.** Every finite calculation returns a path extending $A$ and ending in $ab$. The appended entry is always legal.

Indeed, by induction the first child ends in $x=ab_0$. For any answer $D$ to $a,b$,

$$
\delta D=a(b_0(0))=x(0),\qquad
Dx=Da b_0=ab b_0=ab_0 h=xh.
$$

This gives exactly the next step after $X$. At a reset $\delta D=s$, so $D=e$ and $ab=a$. Otherwise the second child's endpoint is $Da=ab$. The prefix statement follows from the two child calls. This proof does not require that the board be closed under composition. The returned path itself witnesses the composite.

All paths created in the root calculation have no identity after their first entry and no empty mask except possibly their last. A nonreset appends a nonidentity to a path with nonempty endpoint. At a reset the omitted successor would be the identity.

## 3. Every surviving power occurs inside the one tree

**Nested powers lemma.** In any finite calculation of $M(U,U)$ there are nested paths $Q_1=U,Q_2,\ldots,Q_{K+1}$, where $K$ is the largest $t$ with $h^t(0)<s$. Each $Q_t$ ends in $h^t$. For $1\le t\le K$, the tree already contains a call $M(Q_t,U)$ returning $Q_{t+1}$.

Start with the root. From a call with positive arguments, follow second children until a reset. Both arguments stay positive. Because the tree is finite, this reaches a reset, say at $M(P,B)$. Its return value is literally $P$, so that is also the result of the original call. For an original call $M(Q_t,U)$ this means $P$ ends in $h^{t+1}$. If that endpoint is nonempty, $B$ cannot be $U$, since the first child of $M(P,U)$ would return $P$ and no reset would occur there. Thus $\deg B\ge2$. Follow the first children of $M(P,B)$ down to $M(P,U)$, the required next call. Each time, $P$ strictly extends $Q_t$ since $Q_t$ was nonempty at its endpoint. This argument works with arbitrary local choices.

There is also a separate unconditional observation about the two kinds of descent. Consecutive second children always stop quickly, even with arbitrary choices. For the two current endpoints $a,b$, a second child changes $(a,b)$ to $(D,a)$, so the pair of first moves changes from $(u,v)$ to $(a(v),u)$. Their sum cannot decrease. If it stays equal then $v<u$ and the next second child, if any, strictly increases it. Each pair of consecutive such steps increases the sum at least once. The sum is bounded by $2s$. The termination problem concerns branches that **mix** first and second children.

## 4. What can be read even from unequal reset counts

**Congruence lemma.** If $N=2^n$ divides every reset count of a finite calculation, the degree of its result modulo $N$ is $i\cdot j$ at classical level $n$, where $i,j$ are the input degrees reduced modulo $N$.

Induct up the tree. At a nonreset the first result has degree $i\cdot(j-1)$ modulo $N$, so the second call gives (2). At a reset the same first degree plus one vanishes modulo $N$, and (2) gives $0\cdot i=i$, just what returning $A$ does. The base cases use the unit. No restriction on the sizes of the unreduced degrees is involved.

Let $z_t=\deg Q_t$ in §3. Consequently

$$
J_{z_t\bmod N}=J_1^t.
$$

This identity concerns a classical mask of width $n$, which may differ from the actual endpoint of width $s$. It follows by induction along the nested calls. The only classical tag acting as $O$ is $N-1$. Therefore

$$
\boxed{\quad J_1^t(0)<n \quad\Longleftrightarrow\quad N\nmid z_t+1.\quad} \tag{3}
$$

In particular, a strictly weaker numerical test than equal reset counts suffices for the period bound. For a requested $k\le K$, test just

$$
v_2(z_k+1)<\min_{\text{resets}} v_2(R). \tag{4}
$$

Take $n$ to be the minimum on the right. Equation (3) gives $J_1^k(0)<n$. Since $J_1$ increases each visible argument it moves and $\delta J_1=0$, the $k$ distinct inputs $0,J_1(0),\ldots,J_1^{k-1}(0)$ are all below $|J_1|$. Hence $p_n\ge2^k$. We will see in §7 why visibility of the actual power alone does not give (4).

## 5. Why a common count has to be a power of two

Assume $K\ge2$ and all resets record the same $m$. We need two facts about the tree before using any classical period.

**Size and emptiness.** Every positive-argument call returns a path of degree at most $m-1$, with equality exactly when the result ends in $O$. In fact, follow second children to a reset $M(P,B)$ as in §3. The result is $P$. The first child's result extends $P$, has degree $m-1$, and ends in $O$. An empty endpoint forbids further extension in this tree. This proves both directions. It also bounds the left degree of every positive-argument call by $m-1$, since it is a prefix of the result. Right arguments are $U$, previous left arguments, or their prefixes, hence also have degree below $m$.

**A distinguished path.** The tree contains successive prefixes $P_i=(e,a_1,\ldots,a_i)$, beginning with $P_1=U$. For every $2\le i\le m-1$ it contains the calls

$$
M(P_i,P_j)\qquad(1\le j<i). \tag{5}
$$

Indeed start with $M(P_1,U)$. Whenever $M(P_i,U)$ has $a_i\ne O$, the first child returns $P_i$, and the second child has the form $M(P_{i+1},P_i)$. Its chain of first children supplies (5) and reaches $M(P_{i+1},U)$. This stops when $a_i=O$, at which point the count is $i+1=m$. Finiteness guarantees this happens.

### 5.1 Every first return is a multiple of eight

This part works on any path to its first empty mask, before using (5). Let $d_i=\delta a_i$ with $a_0=e$, and append the formal value $d_m=s$ from the successor to $O$. Thus $d_{i+1}=a_i(0)$. Put $a=h(0)$ and $b=h^2(0)$, so $0<a<b<s$.

The $d_i$ alternate between positive at even indices and zero at odd indices up to the first return. If $d_i>a$ then, as far as the indices exist,

$$
d_{i+2}=a,\qquad d_{i+4}=a_i(b).
$$

Indeed $a_i$ fixes $0,a$, so $a_{i+1}(0)=a$ and $a_{i+1}(a)=a_i(b)$. Now $a_{i+2}(a)=a_{i+1}(a)$ by the square at 0, and $a_{i+3}(0)=a_{i+2}(a)$ by the next square. It follows successively that $d_{4t+2}=a$, and the $d_{4t}$ alternate between values greater than $b$ and the value $b$, starting with $d_0=s>b$. Thus $8\mid m$.

In particular **any** finite root calculation with $K\ge2$, regardless of uniformity, has all reset counts divisible by eight. Each reset path is itself a path to a first empty mask.

### 5.2 The arithmetic forced by uniformity

For an arbitrary integer $m\ge2$ define a numerical operation $C_m$ on $0,\ldots,m-1$. Set $C_m(0,j)=j$ and $C_m(i,0)=i$. For positive arguments use

$$
z=C_m(i,j-1)+1,\qquad
C_m(i,j)=
\begin{cases}
 i & z=m,\\
 C_m(z,i)&z<m.
\end{cases} \tag{6}
$$

Rows can be computed in decreasing order of $i$ and columns in increasing order of $j$, because every row entry is at least its row index. In a uniform tree the result degree of every call is exactly $C_m(i,j)$ on the input degrees. Induct up the tree, using the size and emptiness fact for the first result. When the first child has right argument of degree zero, its result is the left input, and the same test follows directly from the reset rule and the bound on left degrees. In particular if that input had degree $m-1$ and were nonempty, the next left degree would exceed the bound.

For $m$ a power of two, (6) is exactly classical composition, by (2). We prove that no other multiple of eight works.

Write $R=2^{v_2(m)}$. If $m$ is not a power of two, put $b_0=m-2R$, an odd multiple of $R$ with $b_0\ge R\ge8$. The last $2R$ rows of (6) are translated classical composition rows at size $2R$. More precisely, with $\cdot$ now denoting composition at that size,

$$
C_m(b_0+u,j)=b_0+\bigl(u\cdot(j\bmod 2R)\bigr)
\qquad(0\le u<2R).
$$

Induct down the rows and up the columns. Column zero agrees. A reset coincides with the translated reset. Otherwise the recursive left index is $b_0+w$ with $w>u$. The higher row has already been identified and its column is $b_0+u$. Since the period of any nonzero classical row divides $R$, this column gives the same value as column $u$. This proves the formula, including the translated unit row. The identical argument applies to the last $R$ rows, since $m-R$ is divisible by $R/2$.

Take $i=b_0-1$. The two translated unit rows give

$$
C_m(i,1)=C_m(m-2R,i)=m-R-1,\qquad
C_m(i,2)=C_m(m-R,i)=m-1.
$$

But $i\ge7$, so (5) contains $M(P_i,P_2)$. Its endpoint $a_i a_2$ is nonempty because $a_2$ fixes 0 and $a_i$ is nonempty. Degree $m-1$ forces the opposite. This contradiction proves $m=2^n$.

## 6. Consequences and exact logical scope

Combining §§3–5, $z_t+1<m$ for every surviving $t$ and $z_{K+1}+1=m$. Equation (3) gives precisely $K$ surviving classical passes. In particular $p_n\ge2^K$. This finishes the theorem.

Conversely LT supplies examples for every $k$. First the classical starter survives arbitrarily many passes. To see this, suppose it survives $r$ passes at one level, landing at $u$. Projection between classical levels preserves the visible orbit to that point. By LT choose a higher level with first-row length greater than $u$. There the next pass is visible. Start with zero passes.

At a classical level with the desired survival take all $J_i$ as the board. In the calculation use the paths $(J_0,\ldots,J_i)$ and at each call of degrees $i,j$ choose $D=J_{i\star j}$. The first child's degree is $i\cdot(j-1)$. Its endpoint is empty precisely when that degree is $N-1$. Otherwise appending $D$ gives the canonical path through $i\star j>i$, and the second child returns the canonical path through $i\cdot j$ by (2). This is a terminating induction in the row and column order of (6). All resets have count $N$.

Consequently, over PA the following three assertions are equivalent.

- LT.
- For every $k\ge2$ there is a complete board with $k$ surviving passes and a finite calculation of $M(U,U)$ with equal reset counts.
- For every $k\ge2$ there is such a board and finite calculation satisfying (4).

The inductions use finite paths, trees and tables. In the classical construction a table of calls indexed by pairs of degrees suffices, and the finite tree can also be unfolded. In the other direction the finite tree is part of the witness. No general termination principle has been invoked.

**What DD still has to do.** Obtain finite trees satisfying (4) for unboundedly many surviving powers. It suffices to use some of the boards furnished by DD or to change boards, and it is permissible to spend more survival than the target. Even a bound on the number of successful powers that tends to infinity extremely slowly would suffice. The theorem gives no proof of this existence statement.

## 7. Tests and a separation on one fixed board

The companion program [`check-dd-paths.py`](check-dd-paths.py) uses only Python's standard library. It constructs classical tables independently by the application recursion. It verifies every call's squares and the power extractions by looking up calls already inside the root tree. It also checks the translated-row calculation in §5 for multiples of eight through 512. These are checks on the proof and examples. The general argument is mathematical.

For two further boards, start from $h$ and repeatedly close under the following rule. Put $u=a(\delta b)$. Start the answer with the identity below $u$. Enforce the visible anchors $D(a(j))=a(b(j))$ in increasing order, filling gaps with the least possible increasing entries. Stop immediately after the required part. This rule need not work in general. For these two examples every answer has been checked, including all saturated inputs via equality of the composed lists.

| Width | Starter | Masks | Degrees for $h,h^2,h^3,h^4$ | Reset counts under this rule | Alternative on same board |
|---|---|---|---|---|---|
| 5 | $(1,2,4)$ | 26 | $1,11,15,31$ | $16,24,32$ | $32$ throughout |
| 9 | $(1,2,4,8)$ | 116 | $1,11,15,31$ | $16,24,32$ | $32$ throughout |

For each example the chosen rule even has an acyclic graph $a\to D$ on nonidentity masks for all pairs with nonidentity answer. This alone guarantees termination, by induction on the remaining graph height and then the right degree. Yet (4) works only through $k=2$ for this run. For $k=3$, the power is visible but $v_2(15+1)=4$ while the minimum valuation among the reset counts is 3. A return count of 24 in an internal calculation loses information about the third pass.

For the alternative calculation take the level-five masks, replacing $J_0,J_1$ by the actual identity and starter. All these masks lie on each respective board. Use the level-five application on degrees to choose the answers in the root tree. The checker verifies all the required equations, and the common count is 32. This illustrates the advantage of choosing by occurrence. It uses a known small table and gives no general recipe from DD.

### Why the width-nine board cannot be fully labeled

A full labeling here means a relation between board masks and the tags at some level $n$, with $h$ labeled 1, only the identity allowed tag 0, and an answer labeled by the classical application available to every labeled pair. It may leave some masks unlabeled. Use the valuation argument of [the trimming note](../laver-reversal-attempts/dd-trimming.md).

Every tag occurs by repeatedly applying to tag 1 on the right. If labeled masks $a,b$ have tags $i,j$ with $v(i)\le v(j)$, then $\delta a\le\delta b$. Otherwise repeated left application by $a$ would keep the visible first move $\delta b$ unchanged while the classical valuation strictly increased up to $n$, which forces identity. Thus first moves define a nondecreasing function $\phi$ of valuation, with $\phi(0)=0$, $\phi(n)=9$, and

$$
a(\phi(q))=\phi(J_i(q)).
$$

The function is strictly increasing while visible. If two distinct valuations shared a visible value, a mask of the larger valuation would have to both fix and move that value, by the displayed equation at the smaller valuation.

The first four outputs of $J_1$ at level nine are $1,2,4,8$. By projection and the displayed equation, $h(0),h(1),h(2)$ force $\phi(1)=1,\phi(2)=2,\phi(4)=4$ and visibility through index 4. Thus $\phi(3)=3$ and $h(3)=8$ forces $\phi(8)=8$, so $n\ge9$ and $\phi$ is the identity through 8. Applying the equation to tag 12 now forces the exact width-nine mask $J_{12}=(0,1,4,5)$, which is absent. The checker verifies this absence. This claim is about the specified board. It makes no assertion about enlargements.

## 8. What would close the gap

For the construction in §1A the target is to keep every last-set image of zero above the chosen surviving orbit point. For the separate path approach a precise target is to choose answers so that, for one large $t$ and its nested path $Q_t$, every reset count is divisible by $2^{v_2(\deg Q_t+1)+1}$. This need only hold for that one power. There is no need for the other visible powers to have distinct degrees modulo a guessed number, to label every mask, or to enforce a common answer to repeated challenges. The challenge is to control the first-child calculations whose results supply paths later used on the left. Local termination and literal survival do not by themselves guarantee this divisibility, as §7 shows.
