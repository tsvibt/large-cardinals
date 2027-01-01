> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-least-landing.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# DD at the first limit of first moves

26 December 2026

**Result.** The backwards agreement from [the prefix argument](DD-prefixes.md) can be pushed to a contradiction when a sufficiently long starter attains the least value at the first limit.

Write $w$ for the first retained point with infinitely many retained predecessors, $d$ for the requested endpoint, and $v$ for the least visible $A(w)$ among masks starting below $w$. A failure of the extraction developed here must have such a $v$. If $A(w)=v$, $a=\delta A<w$ and $A(a)<w$, then
$$
          A(t)=w\quad\text{for some ambient }t,
          \qquad a<t\le A(a),\qquad A^2(a)\ge w.                 \tag{1}
$$
The input $t$ can have been discarded when thinning. No such $A$ can have four visible passes from its own first move when $v=d$. For a requested $k\ge4$, in the case $v=d$ the starter must therefore **saturate at $w$**. Any mask reaching $d$ from $w$ must come from elsewhere.

The proof uses inverse comparisons available from the earlier 2-huge selection. They are retained only at positions with infinitely many predecessors. The rank argument in §6 extends (1) to every such position. In §5, even for $v<d$, every $B$ reaching $w$ at the same $t$ as in (1), with $b=\delta B<t$, satisfies $B^2(b)\ge t$. I have not proved $H(2)\Rightarrow\mathrm{DD}$.

## 1. What is being extracted

On an ordinal order with marker $s$, a mask is a strictly increasing visible list followed by the constant $s$, with $s$ fixed. Write $\delta A$ for the first move, default $s$, and $AB=A\circ B$. An answer $D$ to $A,B$ satisfies
$$
                  \delta D=A(\delta B),\qquad DA=AB .            \tag{2}
$$
DD asks for every $k$ for a finite family on a finite order answering every pair on the whole order, with a starter $h$ moving $0$ and $h^k(0)$ visible. At width two all four lists $(),(0),(1),(0,1)$ work for $k=1$. The left list $(1)$ uses $(0)$ against $()$ and itself and identity otherwise. A cut $P_u$ fixes everything below $u$ and saturates thereafter. A left cut uses the right list clipped at $u$ if the right first move is below $u$, and identity otherwise.

I use ZFC for the following argument after the input from [DD-selection, §§1–5](DD-selection.md). Under $H(2)$ we have countably many labelled masks on one ambient ordinal order, with identity and a starter whose $k$th iterate from its first move is the last visible point $d$. Every label fixes everything below the starter's first move. Every proper label crosses, meaning a finite iterate sends its first move to the marker. Thus it moves strictly at every input from its first move up to the marker. On any specified finite list of first moves each pair has an answer, with ordinal rank strictly smaller than that of the proper left operand. Identity has least rank. The inverse observations used below can be requested on the same replay.

The closest classical comparisons are [Dougherty–Jech on embedding algebras](https://arxiv.org/abs/math/9209202) and [Jech on inverse cuts](https://arxiv.org/abs/math/9411207). Here there is no left distributivity. The finite problem has exactly (2). All new tests concern which infinite families suffice in a proof of its upper bound.

### Recalling the prefix argument

Here are the conventions from the prefix argument needed in this note.

* $C$ is the set of visible first moves of the retained generators. It is invariant up to $s$ by the first-move equation. An ambient witness to a preimage need not belong to $C$.
* We keep all prefixes $P_u A$ with $u\ge\delta A$ of proper labels, with the same first move and rank. A finite requirement, or pin, keeps a label through a visible output at a specified $x\in C$, retaining $x$ too, or keeps just its cut at its first move.
* When $\delta B<\delta A$ and $AB(\delta A)=s$, the product $AB$ itself answers. In this case no new label is required. Otherwise a proper left label supplies a lower-rank answer on every finite $X\subset C$, with exact first move. At the last tested $y$ with visible $AB(y)$ we may take $D(A(y))\le AB(y)$. Every other tested value, including saturation, must be exact. We retain the previous diagonal tests. At tested $x$ with $A(A(x))$ visible, if $D(u)=A(u)<s$ at $u=x$ or along its chain of strict ambient preimages under $A$, require a common preimage of $u$ under $A,B$. This chain is finite by strict descent. The proof of (1) below uses just the new inverse tests in §2 along with the square and first move.
* If only finitely many first moves through $d$ remain, we obtain a finite board. On that order the last discrepancy $p<z$ is corrected by postcomposition with $J_{p,z}$, fixing below $p$, sending $p$ to $z$ and saturating thereafter. Adjoin all such masks and products. Against $B$ a left $J_{p,z}$ uses the product, $P_z$ or identity according as $\delta B$ is before, at or after $p$. Against a left $F$ a right $J_{p,z}$ gives $J_{F(p),F(z)}$ if $F(p)$ is visible and identity otherwise. Transport through left words successively and multiply answers for right words. These rules only serve to construct an ordinary DD witness.

Supposing extraction fails, minimize the initial segment of the original first moves where some family and finite pins including the starter orbit force infinitude. Thin successively to families finite on shorter prefixes increasing to it, keeping the pins, and pin answers for all current pairs on all current pinned first moves. For each proper answer keep its first move and its values through the largest needed visible input among the tested $x$ and $A(x)$. The downward closure of the union of pins is a family, now with an initial segment of type exactly $\omega$ in which infinitude is still forced. Write $w$ for the next first move, which exists since $d$ is retained. Points below $w$ are called low, points from $w$ to $d$ high. For indices of low points use $0,1,\ldots$ in the retained order. Whenever a possibly missing point is compared with a retained point the comparison is in the ambient order.

If every low-starting mask saturated at $w$, the low-starting pins would be finite lists on $C$. Each such left list sees only finitely many right restrictions through its length. Pick one answer per type, shortening the low-starting answers through their required visible values. They are finite lists again. Keep high-starting labels wholesale, using the product exception against earlier low-starting right labels. Finite branching and rank descent give a family with finitely many low first moves, impossible. This is the argument of §§3–4 of the prefix note. The extra tests of §2 below impose nothing at finite-length left operands. Thus
$$
              v=\min\{A(w):\delta A<w,\ A(w)<s\}
$$
exists. In the retained order $v\ge\omega\cdot2$, by strict increase on the infinitely many low inputs after the first high output of such an $A$.

## 2. Inverse observations that survive shortening

We give details because equality of inverse cuts on the thinned order would be too strong. All inverses here are ambient, with $F^-(x)$ denoting the least input whose value is at least $x$.

At a tested $x\in C$ with infinitely many predecessors in $C$ and $A(x)<s$, retain the following rules.

1. If $A(\delta A)\le x$ and $B$ has any visible output at least $x$, then
$$
                      A(B^-(x))>x\quad\Longrightarrow\quad D(x)<A(x).        \tag{3}
$$
2. There is exact agreement
$$
            D(x)=A(x)\quad\Longleftrightarrow\quad
                      (\exists t)\ A(t)=B(t)=x.                              \tag{4}
$$
3. In the case of agreement in (4), if $D(y)=x$ at any ambient $y$, then
$$
                      (\exists z)\ A(z)=y,\quad B(z)=t.                      \tag{5}
$$

For the original answer the selection gives $D^-(A(x))=A(B^-(x))$ and the forward test at $B^-(x)$. This proves (3) and (4). For (5), ask also for the same two observations with $t$ in place of $x$. The point $t$ can be found by inspecting $A^-(x)$ and its value before the answer is selected. Since $A(t)=x$, the inverse cut at $x$ in $D$ is $A(B^-(t))$. If $D$ hits $x$, strict increase and the forward test at $B^-(t)$ give (5). This is a finite batch of the original requests. It requires no search after the limit of the run.

### Verification under a change of prefixes

Put $A'=P_u A$ and $B'=P_z B$, preserving their first moves. In the nontrivial case the prefix construction first takes $P_eD$ with $e=\min(u,A(z))$. If the final tested discrepancy $p=D(A(y))<AB(y)=q$ has $p<e\le q$, lower $e$ further to $p$. This is the sole repair required by the earlier prefix lemma.

For (3), if the new hypotheses apply then $u>A(x)$ and $z>x$, the inverse cut $i=B^-(x)$ is unchanged and $A(i)\le A(x)$ is unchanged. The guard $A(\delta A)\le x$ for the shortened label already held before shortening. Before the repair $e>A(x)$, so $D(x)<A(x)$ persists. A repair losing that value would have $D(A(y))\le D(x)$ and hence $A(y)\le x<A(i)$. It follows that $y<i$, giving $AB(y)<A(x)<e$, contrary to the repair condition.

For (4), a common preimage survives if and only if it was present and both cutoffs exceed $x$. If it survives, $e>A(x)$ and a repair losing $D(x)$ would require $A(y)\le x=A(t)$, giving $AB(y)\le A(x)<e$. Conversely if a visible equality remains, it was present before cutting. Its survival requires $A(z)>A(x)$ and hence $z>x$. The common preimage is therefore still present. Under these same hypotheses (5) is preserved since $B(z')=t\le x$ and $A(z')=y\le x$ for its witness $z'$. Cutting the answer cannot create a new hit.

If $A'(\delta B)=s$, identity answers and all relevant inputs are fixed by $B'$. For the product exception, if $A(x)$ is visible and $A(\delta A)\le x$ then $B(\delta A)>x$, so $A(B^-(x))\le A(\delta A)\le x$. An agreement $AB(x)=A(x)$ requires $B(x)=x$, and then both operands fix $x$. A common preimage of $x$ under the exception must likewise be $x$ itself, since no input at or above $\delta A$ can be a witness. These facts verify the rules in the automatic cases.

The guard on (3) matters for this assertion about products. At width five take $A=(0,3,4)$, $B=(1,3)$, and $x=2$. The product exception applies, $A(B^-(2))=3>2$, yet the product $(3)$ has saturated at input $2$. This is a counterexample to the unguarded local rule for products, with the trigger at $x$ turned on for testing.

Finally, the test trigger passes down to smaller orders. If $x$ has infinitely many predecessors after thinning, it had infinitely many at every earlier stage containing the final family. At each pinning step we test according to the current family, keeping the answer's value at each tested $x$ as well as the forward squares. Further shortening of the answer alone preserves (5) and cannot spoil (3) or (4) when those values are kept. Thus the diagonal thinning argument in §1 applies with the new rules.

## 3. Why the first jump must reach the preimage

For a label starting low and sending $w$ to $v$ write $t_A=A^-(w)$. The cut $t_A$ is ambient. We shall use three consequences of (3)–(5).

**A bound on every earlier challenger.** If $A(\delta A)\le w$, $A(\delta B)<w$ and $B$ has a visible output at least $w$, then
$$
                          A(B^-(w))\le w.                         \tag{6}
$$
An answer label tested at $w$ starts low, so its value there is at least $v$ or is the marker. In the product exception $AB(w)=s$ by monotonicity. Now use (3). In particular $B^-(w)\le t_A$.

**The cut is attained.** If $A(a)<w$ with $a=\delta A$, use $B=A$ in (6). Since $A(t_A)\ge w$ it follows that $A(t_A)=w$. Thus $a<t_A$. Moreover any two such labels with first moves below both cuts have the same cut, by applying (6) in both directions.

**A common hit is reproduced.** When $A(t)=B(t)=w$ and $A(\delta B)<w$, an answer tested at $w$ must satisfy $D(w)=v$ by (4). If $D(t)=w$ as well, (5) gives a common preimage of $t$ under $A,B$. This does not presume $t\in C$.

### Proof of (1)

Suppose towards contradiction that $A(a)=p<t=t_A$. We have $A(t)=w$ and $p$ is a retained low position. Consider labels $F$ satisfying
$$
           F(t)=w,\qquad F(w)=v,\qquad a<\delta F\le t .          \tag{7}
$$
There is at least one. Answer $A,A$ at $a,w$. The answer $F$ starts at $p$, sends $w$ to $v$, and $F(p)\le A(p)<w$. Its cut at $w$ is strictly above $p$. Consequently its cut and $t$ coincide by the two-way comparison, and it hits $w$ there.

Choose $F$ in (7) of least ordinal rank and put $e=\delta F$. Take $G$ answering $F,A$ at $a,w$. Then
$$
             \delta G=a,\qquad G(a)\le F(p)<w,\qquad G(w)=v .
$$
The first-move and value statements use $a<e$ and $p<t$. Comparing $G$ with $A$ gives $G(t)=w$. By (5) the mask $F$ must hit $t$. Since it fixes the inputs below $e$ and moves $e$, this implies
$$
                              e<F(e)\le t .
$$

Answer $F,F$ at $e,w$, also testing $t$ if it is a retained position. The answer $H$ starts at $e'=F(e)>e$ and has $H(w)=v$. If $e'<t$, then $H(e')\le F(e')<w$. Compare with $A$ as before to obtain $H(t)=w$. If $e'=t$, then $t$ is retained because it is $F(e)$. The square at $e$ is exact, since the later tested product at $t$ is $v$. Therefore $H(t)=F(t)=w$ in this case as well. The self-pair has no product exception. Thus $H$ is a member of (7) of strictly lower ordinal rank than $F$. This contradiction proves (1). $\square$

In these applications, the answer at a pair with the common hit really is a label. For example, at $F,A$ the product at $e\le t$ is visible since $A(e)\le w$ and $F(w)=v$. Thus the product exception does not intervene. At the two-way comparisons only the first move and (3) matter, and they hold even in an automatic case.

**Consequences.** Every moved low output of $A$ in (1) is at least its first high input $r$ in the retained numbering. Indeed $r$ is the first retained point at or above $t$, and $A(a)$ is retained. This bounds the number of consecutive low passes by one. If $A(a)\ge w$ there were none to begin with. Thus in the case $v=d$, an $A$ attaining $v$ can have at most three visible passes, counting the final pass to $d$.

For $k\ge4$ and $v=d$, the starter has $h(w)=s$. Write $u_i=h^i(\delta h)$. Necessarily $u_{k-1}<w$. In particular every first move before $u_{k-1}$ is among a finite set. All of the forced infinitude below $w$ in §1 must lie in the very last orbit gap. This is stronger than a conditional agreement statement about a starter with $u_{k-1}=w$.

## 4. Which right operands can still cause trouble at the endpoint?

For this section suppose $v=d$. Every low-starting label saturates strictly above $w$. Fix any low-starting label $A$ with $A(w)=d$. Put $a=\delta A$, $t=A^-(w)$ and let $r$ be the first retained point with $A(r)\ge w$. If $A(a)<w$, we have $a<t\le A(a)$ and $a<r$. Otherwise $r=a$.

For every $B$ starting below $r$,
$$
         B(r)\ge w,\qquad B(r)=w\ \Longrightarrow\ A(r)=w.       \tag{8}
$$
If $B(r)\le w$, then $AB(r)$ is visible. Request the square there. The answer starts low and $d\le D(w)\le D(A(r))\le A(B(r))\le d$. Strict increase proves (8).

We record the rank argument explicitly to justify using the inverse rules in a finite-types argument. For a natural cutoff $n$ let $H_n$ consist of the labels fixing every low point together with the other labels whose low outputs are all at most $n$. Each fixed label eventually belongs by crossing. Define $S_n$ in increasing rank order. Include identity. Include a proper $L\in H_n$ if against every $B\in H_n$ outside the product exception, on every finite set of retained first moves, there is a permitted lower-rank answer in $S_n$. Use §2 as well as the earlier prefix rules.

The prefix lemma makes $S_n$ downward closed by induction on rank. It is a family since it answers even on finite tests from the larger order. Its low first moves are at most $n+1$. Therefore not all the pins in §1 belong. Choose a pin of least rank among all pins failing infinitely often. For increasing cutoffs $n$ where it fails but belongs to $H_n$ there are failing requests $B_n,X_n$. No preassigned finite collection of lower-rank pins can answer them infinitely often. We may enlarge $X_n$.

Every high-starting label belongs to every $S_n$. Against low-starting right operands use the product exception, since their outputs at and above $w$ are $d$ or the marker. Against the others use rank induction. A low-starting pin that saturates at $w$ has finite visible length, so sees just finitely many right restrictions and finitely many diagonal permissions. The new inverse rules are vacuous there. Choose one answer per type and shorten through its necessary values. This gives finitely many lower-rank pins. Hence the chosen failing left pin must start low and send $w$ to $d$.

### An automatic class at all large cutoffs

If $L$ starts at $c<w$ and $L(c)\ge w$, then $L\in S_n$ whenever $n\ge c$. Its entire low list is the fixed prefix. Against right operands starting at or after $c$, all answers start high or are identity.

For an earlier right operand $R$ starting at $b<c$, only the case $LR(c)<s$ needs a label. Include $b,c$ and the low inputs through $c$ in the tests. An answer $E$ starts at $b$ and is visible at $L(c)\ge w$. Thus
$$
                   L(c)=w,\qquad E(w)=LR(c)=d,\qquad R(c)\le w .
$$
If $R(b)<c$, then $E(b)=R(b)<c$. But $c\le R(c-1)<w$, so $E(c-1)=L(R(c-1))\ge w$. Both equalities are exact since the product at $c$ is visible. Let $q$ be the first high input of $E$ in the retained numbering. Then $b<q<c$ and $R(q)<w$, contradicting (8) applied to $E,R$. Thus $R(b)\ge c$, forcing $E(b)=L(R(b))\ge w$. Induction on the first move $c$ proves the claim, with no earlier case at $c=0$.

### Fixed first jump on the right

Use $A$ for the chosen failing left pin. The automatic class gives $A(a)<w$, so (1) applies. A failing right operand must start at $b<r$. By (8) the product saturates by $r+1$.

Pass to a subsequence with fixed $b$, and test through $r+1$ as well as at $w$, in addition to the given tests. Write $c=A(b)<w$. Every permitted lower-rank answer $D$ to these requests has
$$
                         \delta D=c,\qquad D(c)<w                    \tag{9}
$$
for $n\ge c$. Otherwise the automatic class provides an answer in $S_n$.

The earlier diagonal tests require bits recording agreement of preimages along the chains from $x$ with $A(A(x))$ visible. These $x$ are at most $r$, so there are finitely many such bits. For (3)–(5) the only possible test position is $w$. Record the trigger for (3) and whether $A,B_n$ share a preimage of $w$. If they do, this preimage is the fixed ambient $t$. Every answer considered in (9) then sends $w$ to $d$. By (1) and the two-way comparison all these answers hit $w$ at one and the same ambient $y$, since all start at $c$ and their cuts are strictly above $c$. By (5) every one of these right operands sends the unique $z$ with $A(z)=y$ to $t$. Thus (5) works across this entire type of requests, even if $t,y$ or $z$ was removed in the thinning. There is no need for an infinite list of extra bits.

Hold all the bits and the visible product length $l\le r+1$ fixed. We claim $l\ge2$ and
$$
                  B_n(j)\longrightarrow w\text{ through low values},
                  \qquad j=l-2.                                   \tag{10}
$$
Here the convergence means escaping each fixed finite initial segment of the retained low points. If $l\ge2$, the penultimate right value is low because the final one is at most $w$. If it were bounded infinitely often then the product prefixes before the last entry would have just finitely many possibilities along that subsequence. This finiteness also holds for $l=0,1$. Pass to one such prefix and choose a request with the least final product value if there is one. Take its lower-rank answer on the enlarged tests and shorten to a pin through the necessary visible values, including those at $c,w$ if visible. It works for all the requests on this subsequence. Indeed the final product can only increase, and saturation from $r+1$ onward is already tested. If a smaller test set omits the last product, all its earlier visible squares were exact. The bits and the observation after (9) take care of the remaining tests. This contradicts eventual membership of this pin in $S_n$ and proves (10).

Thus $b\le j$ eventually. The square at $b$ is exact since a later product is visible. By (9), $A(B_n(b))<w$, giving $B_n(b)<r$. Passing to another subsequence yields a single $i$ with
$$
                   b<j,\qquad b<i=B_n(b)<r.                       \tag{11}
$$
The strict upper inequality strengthens the previous bound $i\le r$. The possibilities are as follows.

| Final two right values used by the product | Position |
|---|---|
| $B_n(j)<B_n(j+1)<w$ | $j+1<r$ |
| $B_n(j)<B_n(j+1)=w$ | $j+1<r$ |
| $B_n(r-1)<B_n(r)=w=A(r)$ | $j=r-1$ |

## 5. A bound for every mask with the same preimage

We drop the assumption $v=d$. Suppose $A$ is as in (1), so
$$
          a=\delta A<t\le p=A(a)<w,\qquad A(t)=w,\qquad A(w)=v.
$$
Then for **every** $B$ with $B(t)=w$ and $b=\delta B<t$,
$$
                       B^2(b)\ge t,\qquad B^3(b)\ge w.           \tag{12}
$$
If $i=B(b)<t$, there is more information. We must have $a\le b$ and $p>t$. There is a label $D$ attaining $v$ with a later preimage $y$ of $w$, and an ambient $z$ satisfying
$$
  t<p\le c=A(b)<y\le D(c)\le A(i)<w,\quad
  \delta D=c,\quad A(z)=y,\quad B(z)=t,\quad b<z\le i.             \tag{13}
$$
No condition on $B(w)$ is needed. In particular, $B$ may have been shortened before $w$.

**Proof.** If $B(b)\ge t$ the bound is immediate. Otherwise take an answer $D$ to $A,B$ at $b,w$. Since $B(t)=w$ and $a<t$, the product exception is unavailable. By (4) and the forward test,
$$
                 D(w)=v,\qquad \delta D=c=A(b),\qquad D(c)\le A(i)<w.
$$
By (1), $D(y)=w$ at some $c<y\le D(c)$. By (5), $A(z)=y$ and $B(z)=t$ for a $z$ with $b<z\le i$. It follows that $B(i)\ge t$, proving (12).

To prove $p>t$, suppose $p=t$. Then $t$ is retained. Answer $A,A$ at $a,t,w$. The answer $F$ starts at $t$, has $F(t)=w$ by exactness at $a$, and $F(w)=v$ by (4). Answer $F,B$ at $b,w$. The product at $t$ is $v$, so we obtain a label $G$ with
$$
               \delta G=b,\qquad G(b)\le F(i)=i<w,\qquad G(w)=v.
$$
By (1), $G$ hits $w$. By (6) applied first to $A,G$ then to $G,B$, its cut is at most $t$ and at least $t$. Thus $G(t)=w$. Now (5) applied to the answer $G$ forces $F$ to hit $t$, impossible since its first move is $t$.

Finally if $b<a$, then $c=b$. Applying (6) to $A,D$ and $D,B$ gives $y=t$. But $A(z)=t$ is impossible since $a<t<p$. Hence $a\le b$, proving (13). $\square$

### Consequences for simultaneous answers

The half-open ambient intervals $[a,t)$ of all masks in (1) with different preimages $t$ are disjoint. If two overlap, their first moves are below both cuts, so (6) applied in both directions equates the cuts. For $i<t$, the new interval $[c,y)$ produced in (13) is wholly to the right of $[a,t)$. For all the qualifying $B$ with the same $b$ and fixed $A$, the new preimage $y$ is identical, since the new first move $c$ is identical. Thus $z$ too is fixed. More generally with $A,t$ fixed the intervals $[b,z)$ for these $B$ either are disjoint or have the same right endpoint, since $A$ carries the endpoints to $c,y$.

If $w=h^m(\delta h)$ with $m\ge4$, no mask as in (1) can have preimage $t=h^{m-1}(\delta h)$, since $h^2(\delta h)<t$. In fact all such masks must have their cuts **strictly above** $h^{m-1}(\delta h)$ by (6) with right operand $h$. This holds even when $h(w)>v$. In the subcase $k\ge5$, $w=h^{k-1}(\delta h)$, this forces the cuts of every mask in (1) into the final gap before $w$.

In the last row of the table in §4 we have $t=r$, $i<r$ and $B_n(r)=w$. Equations (12)–(13) yield
$$
     a\le b<j=r-1,\qquad B_n(i)\ge r,\qquad
     r<A(a)\le c<y\le A(i),\qquad y<A(j).
$$
Indeed $B_n(j)>r$ eventually so $z<j$. The answers on the enlarged tests reach $w$ at the fixed later $y$, hence their first retained high input is strictly beyond $r$ and at most $A(j)$. Each $B_n$ itself saturates at $w$, since otherwise (1) would give $r\le B_n(b)$, contradicting (11). Here the variable values come from labels with a second jump reaching $r$ and a first jump strictly short of it.

## 6. The same bound at every later position

For any $x\in C$ with infinitely many predecessors define, when the set is nonempty,
$$
                v_x=\min\{A(x):\delta A<x,\ A(x)<s\}.
$$

**Theorem.** Every label achieving this minimum satisfies $A^2(\delta A)\ge x$. If $A(\delta A)<x$, there is an ambient preimage $t$ of $x$ with $\delta A<t\le A(\delta A)$. Every $B$ with $B(t)=x$ and $b=\delta B<t$ satisfies $B^2(b)\ge t$. If $B(b)<t$, the new minimizer of (13) has strictly lower rank than $A$.

Indeed §§3 and 5 use only (3)–(5) at the position under consideration, the first move and forward tests at finitely many retained positions, strict increase, and rank descent. Replace $w,v$ by $x,v_x$ and read “low” as “strictly below $x$.” In particular the choice in (7) is by least rank. Maximizing the first move there would have used finiteness below $t$ and would not extend. In (13) the product is visible at $a$ so the lower-rank condition really applies.

Two consequences are worth recording.

* If there is a minimizer with first jump strictly below $x$, take one of least rank among those. Its preimage $t$ has the stronger property that **every** $B$ hitting $x$ at $t$ with $b<t$ satisfies $B(b)\ge t$. Otherwise (13) gives a lower-rank minimizer with first jump still below $x$.
* If $u_m=h^m(\delta h)$ is such a position and $3\le m<k$, then $v_{u_m}<u_{m+1}$. Indeed $h$ is eligible but $h^2(\delta h)<u_m$. If $m\ge4$, the comparison with $h$ in §5 puts every preimage supplied by the theorem strictly inside $(u_{m-1},u_m)$. In particular **every** minimizer at $u_m$ has first jump strictly above $u_{m-1}$, including those that jump straight to $u_m$ or higher.

There is a related restriction on the first move itself. Take $m\ge4$ as above and put $x=u_m$. Among all minimizers at $x$, one of least rank must have $A(a)\ge x$. Otherwise answering $A,A$ at $x$ supplies a lower-rank minimizer, by (4) and $\delta D=A(a)<x$. For any such immediate jump to $x$ or higher, either $a=\delta h$ or $a>u_{m-1}$. To see this, suppose $\delta h<a\le u_{m-1}$. Answer $A,h$ at $\delta h,a,x$. The answer $G$ starts at $\delta h$ and
$$
               v_x\le G(x)\le G(A(a))\le A(h(a))\le v_x .
$$
The product at $a$ is visible. Thus $A(a)=x$ and $a=u_{m-1}$. The exact square at $\delta h$ gives $G(\delta h)=u_1<x$. The preimage of $x$ in $G$ must be strictly above $u_{m-1}$ by the previous paragraph and at most $u_1$ by (1) at $x$, a contradiction.

**Remaining gap.** The bound does not supply a finite invariant family. At $v=d$ it removes the long starter from the possible left operands visible at $w$. It still allows a different mask to see $w$ and have the varying right operands of §4. In the shared-preimage case (13) moves the problem into a later interval and lowers rank. A new variation need not share that next preimage, and the other rows do not require a common hit at all. Also $v<d$ is still possible. Neither the 2-huge upper bound nor a separation from LT is established.

**Finite checks.** Run `python3 check-DD-least-landing.py` without optimization. It enumerates all masks, finite test subsets and first-move-preserving shortenings through width five, with the extra inverse rules active on tested inputs. At width five it checked 1,299,672 shortened requests including 24,316 repairs, and separately tested the product exception. At width seven it checked 803,232 local instances of the inverse observations, including 301,108 instances with a common hit and a second hit for (5). The tests caught the missing guard on the product calculation in §2. They check the local implications and shortening formulas. The ordinal and rank arguments are mathematical proofs.
