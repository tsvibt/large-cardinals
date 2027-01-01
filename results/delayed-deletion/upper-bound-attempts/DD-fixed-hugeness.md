> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/DD-fixed-hugeness.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Delayed deletion from a fixed order of hugeness

Research note · 25 December 2026

**Status.** I do not have a proof of DD from a weaker theory. I get a stronger obstruction to using one ultrapower, an alternative construction that passes two rounds of tests on a common well-order, and a separate finite extraction theorem. The hypotheses of the extraction theorem have not been obtained for the alternative construction.

The most useful distinction for further work is between closing a set of positions under images and closing it under searches for preimages. For a single two-huge ultrapower, one very specific preimage search already rules out five passes. A different construction assembles the starter from a chain of ordinary huge embeddings. The chain can have arbitrary finite length under the same two-huge assumption.

## 1. Problem and strength budget

On an ordinal interval with a greatest marker, an action fixes the marker, is strictly increasing before reaching it, and is constant thereafter. A value is visible if strictly below the marker. Write $ab=a\circ b$ and let $d(a)$ be the least position moved, defaulting to the marker. An answer $c$ to $(a,b)$ must satisfy

$$
ca=ab,\qquad d(c)=a(d(b)). \tag{1}
$$

A complete family contains some answer for each of its ordered pairs. DD asks, for every $k$, for such a family at a finite width $s>0$ with a starter $h$ satisfying $d(h)=0$ and $h^k(0)<s$. The visible values of each action are the retained positions of its mask. On an interval starting elsewhere replace 0 with its minimum. Clipping to an earlier marker preserves (1) by extensivity. All compositions in this note are ordinary function compositions. Chosen answers need satisfy no identities with each other.

Let $H(r)$ be the finite-order hugeness assertion in [Hu, Definition 14.1](https://hexagonmath.org/pdf/2612.03816v1#page=39). The target here is

$$
S=\mathrm{ZFC}+H(2),\qquad T_H=\mathrm{ZFC}+\{H(n):n\ge1\}.
$$

Hu's [Theorem 18.1](https://hexagonmath.org/pdf/2612.03816v1#page=50) gives $\mathrm{PA}\vdash\mathrm{LT}\to\mathrm{Con}(T_H)$. If $S$ proved DD and PA proved $\mathrm{DD}\to\mathrm{LT}$, then $T_H$ would prove its own consistency. Thus under consistency of $T_H$, a proof in $S$ would give the desired separation. This comparison is conditional on the cited preprint. The arguments below about actions do not depend on the equivalence in that theorem.

## 2. A gap only two steps ahead

**Lemma 1.** Let $\alpha_j=h^j(\alpha_0)$, where $\alpha_0=d(h)$. In a complete ordinal family, for every $m\ge1$ with $\alpha_{m+2}$ visible, there is a position $z$ such that

$$
h^2(x)<z<\alpha_{m+2}\qquad(x<\alpha_m). \tag{2}
$$

This means that $h^2$ cannot be cofinal from below at any such orbit point. The earlier test with $h^m$ needed $\alpha_{2m+1}$ visible. Here the cost beyond $m$ stays at two.

**Proof.** Fix $m$. Start with $R_0=h$. For $1\le i\le m$ take $R_i$ answering $(h,R_{i-1})$ and $C_i$ answering $(R_i,h)$. Then

$$
d(R_i)=\alpha_i,\qquad C_i R_i=R_i h=hR_{i-1}. \tag{3}
$$

By induction $R_i(\alpha_j)=\alpha_{j+1}$ for $j\ge i$ wherever the next value is visible. In particular $R_i(\alpha_m)=\alpha_{m+1}$.

Suppose (2) fails. For each $y<\alpha_{m+2}$ some $x<\alpha_m$ has $h^2(x)\ge y$. Then $h$ sends the positions below $\alpha_m$ cofinally below $\alpha_{m+1}$, since we can test against $h(t)$ for each $t<\alpha_{m+1}$. Also $h$ sends positions below $\alpha_{m+1}$ cofinally below $\alpha_{m+2}$, using the inputs $h(x)$.

Induct on $i$ that $R_i$ takes positions below $\alpha_m$ cofinally below $\alpha_{m+1}$. We have the base. In the step, $hR_{i-1}$ is cofinal below $\alpha_{m+2}$ on these inputs. By (3) so is $C_iR_i$. For $t<\alpha_{m+1}$ test that cofinality against $C_i(t)<C_i(\alpha_{m+1})=\alpha_{m+2}$. Strict increase gives some $x<\alpha_m$ with $R_i(x)\ge t$. At $i=m$ this is impossible for $t=\alpha_m$, because $R_m$ fixes every $x<\alpha_m$. $\square$

The argument uses just the displayed pairs. In particular, no freedom in the choice of those answers can avoid the gap.

### Consequence for one fixed ultrapower

Take $j:V\to M$ from the normal fine measure for $H(r)$, $r\ge1$, and $\kappa_i=j^i(\kappa_0)$ for its critical point $\kappa_0$. Put $\tau=\kappa_r$. Here and below the ultrapower is of the universe. Its standard set-sized versions suffice on bounded intervals.

The target is closed under $\tau$-sequences, and $\tau$ is strongly inaccessible. These facts follow by the seed and closure argument in [Hu, Proposition 14.2](https://hexagonmath.org/pdf/2612.03816v1#page=40). The measure can be restricted to its concentration set, whose members have size $\kappa_{r-1}$ in $\tau$. Hence the index set has size at most $\tau$. In $V$,

$$
\operatorname{cf}(j(\tau))>\tau.
$$

Otherwise closure puts a small cofinal sequence in $M$, contradicting the regularity of $j(\tau)$ there. At any $\lambda$ of cofinality greater than $\tau$, $j$ is continuous. Each representative into $\lambda$ has bounded range, so $j\,''\lambda$ is cofinal in $j(\lambda)$. In this case the cofinalities agree, by strict increase and cofinality. Thus $j$ is continuous at both $\kappa_{r+1}$ and $\kappa_{r+2}$.

**Corollary 2.** The full ordinal action of this $j$ starting at $\kappa_0$ cannot be a starter in a complete family with $\kappa_{r+3}$ visible. For the proposed $H(2)$ experiment this excludes five passes. It makes no assumption that the other actions are elementary.

### Why ordinary elementary submodels do not repair it

Even an extremely sparse set $X$ of positions fails if it contains the orbit in question, is closed under the required visible forward images, and is closed below $\kappa_{r+3}$ under the single function

$$
p(y)=\min\{x\in[\kappa_0,\kappa_{r+1}):j^2(x)\ge y\}.
$$

The function is total for $\kappa_0\le y<\kappa_{r+3}$ by the preceding cofinality. The $z$ furnished by (2) in the order on $X$ would have $p(z)\in X$, a contradiction. This includes elementary submodels of a sufficiently large structure containing the relevant restriction of $j$ and the orbit parameters, intersected with the interval. Mere external boundedness of $X\cap\kappa_{r+1}$ does not help. The proof applies to this choice of starter and these closure assumptions only.

## 3. Getting a long orbit from one fixed hypothesis

There is a way around Corollary 2. It makes a different starter even on the full interval.

**Lemma 3.** Under $H(2)$, for every $N$ there are strongly inaccessible cardinals

$$
\lambda_0<\lambda_1<\cdots<\lambda_N
$$

with $\lambda_i$ huge with target $\lambda_{i+1}$ for each $i<N$. The different measures need not come from one embedding.

**Proof.** Start with the two-huge embedding of §2. Both inclusion and the restriction of $j$ give elementary maps $V_{\kappa_1}\to V_{\kappa_2}$. For the restriction this follows from closure and the correctness of the target rank. For inclusion first use that $j$ pointwise fixes $V_{\kappa_0}$, so $V_{\kappa_0}\prec V_{\kappa_1}$. Apply $j$ to this and use correctness again. There is an ordinary huge measure with critical point $\kappa_0$ and target $\kappa_1$ in $V_{\kappa_2}$, obtained by projecting the original measure to the first target.

Induct on $n$ that $V_{\kappa_1}$ sees an $n$-edge chain starting at $\kappa_0$. The zero case is immediate. Applying the restriction of $j$ gives an $n$-edge chain starting at $\kappa_1$ in $V_{\kappa_2}$. Prepend the projected measure. Reflect the resulting existence statement with parameter $\kappa_0$ back by elementary inclusion. All required measures in $V_{\kappa_1}$ are genuine, since all subsets and families testing the measure axioms occur there. This is induction on a single formula coding a finite chain. $\square$

Choose ordinary huge ultrapowers $j_i$ for these edges using measures on $[\lambda_{i+1}]^{\lambda_i}$. Each $j_i$ fixes every strongly inaccessible $\rho>\lambda_{i+1}$. Indeed the index set has size at most $\lambda_{i+1}$, so there are fewer than $\rho$ representatives into each $\beta<\rho$, and $j_i$ is continuous at $\rho$. As **external functions on ordinals** form

$$
h=j_0\circ j_1\circ\cdots\circ j_{N-1}.
$$

Factors to the right of $j_i$ fix $\lambda_i$ and those to its left fix $\lambda_{i+1}$. Thus $h(\lambda_i)=\lambda_{i+1}$. The map preserves ordinal addition and successors and fixes ordinals below $\lambda_0$. We use no assertion that the composite is an elementary map to a rank containing all these measures. The orbit points are regular in the ambient universe, so $h\,''\lambda_i$ is bounded in $\lambda_{i+1}$.


## 4. Answering all pairs of the delayed shifts

Fix $k\ge1$ and take $N\ge k+4$ so there is ample room for the calculations. Work on the ordinals from $\lambda_0$ through $\lambda_k$ with marker $\lambda_k+1$. Write $I_r=[\lambda_r,\lambda_{r+1})$. Calculate with the displayed uncut functions, then clip them. A point of $I_r$ is uniquely $\lambda_r+t$ with $t<\lambda_{r+1}$.

Let $R_i$ be the identity below $\lambda_i$ and equal $h$ thereafter. Here $0\le i\le k$ and $R_{k+1}$ clips to the identity. These are particular choices of the maps in (3). The identity on either side is easy. For $(R_i,R_j)$ with $i\le j$ use $R_{j+1}$. If $i>j$ use

$$
W_{ij}(x)=
\begin{cases}
R_iR_j(x)&x<\lambda_i,\\
F_i(t)&x=\lambda_i+t\in I_i,\\
h(x)&x\ge\lambda_{i+1}.
\end{cases} \tag{4}
$$

The middle interval is missed by $R_i$. The last clause gives $W_{ij}(h(x))=h^2(x)$ for $x\ge\lambda_i$, and the first clause treats every earlier input. The first move is $\lambda_j$. The middle clause must increase strictly from at least $\sup h^2\,''\lambda_i$ to values strictly below $\lambda_{i+2}$. The supremum is bounded there by regularity.

### A failed choice

Writing $\beta_i=\sup h^2\,''\lambda_i$, the choice $F_i(t)=\beta_i+t$ solves all the stated equations. But for $k\ge4$ it makes the pair $(a,b)=(W_{20},W_{10})$ impossible, even allowing arbitrary new answers.

Take $x=\lambda_1+\lambda_0$. At $x$ the function $a$ uses $h^2$ and jumps, since $a(x)=\lambda_3+\lambda_2$ while the supremum from below is $\lambda_3+\lambda_0$. The function $b$ is continuous at $x$, with $b(x)=\beta_1+\lambda_0$ strictly inside $I_2$. The function $a$ is continuous at that point by its translation clause. Thus $ab$ is continuous at $x$ and $ab(x)<\lambda_4$. No increasing $c$ with $ca=ab$ can exist. A gap in $a$ just below $a(x)$ has to map into a gap just below $ab(x)$.

### A repair that works for every pair in the enlarged family

Put

$$
\delta_i=\bigl(\sup h\,''\lambda_i\bigr)+\lambda_i,\qquad
D_i=h(\delta_i),\qquad F_i(t)=D_i+h(t). \tag{5}
$$

Here $\delta_i<\lambda_{i+1}$ and $D_i<\lambda_{i+2}$. Also
$D_i\ge\beta_i+\lambda_{i+1}$ by additivity and monotonicity. The new filler stays below $\lambda_{i+2}$ since both summands do. This answers the original pairs and adds a substantial jump at the beginning of the free interval.

**Proposition 4.** With (5), let $\mathcal A$ consist of the identity, all $R_i$ and all $W_{ij}$ just constructed. Every pair $a,b\in\mathcal A$ has a simultaneous solution of (1) on the entire interval. The solutions may be outside $\mathcal A$.

**Proof.** For a strictly increasing function $f$ define the gap at $x$ to be

$$
G_f(x)=\left[\sup_{u<x}(f(u)+1), f(x)\right),
$$

using the bottom of the order for an empty supremum. We use the order type of this interval. To solve $ca=ab$, fix everything below $a(d(b))$ and prescribe $c(a(x))=ab(x)$ for every visible forced value. At the first moved point the prescription strictly raises it or saturates. For each later $x$ with $ab(x)$ visible, it suffices to have

$$
\operatorname{otp}G_a(x)\le\operatorname{otp}G_{ab}(x). \tag{6}
$$

Indeed, insert an increasing copy of each intervening gap into its target gap. After the prescribed visible part, send the remaining unconstrained tail to the marker. More precisely, take the downward closure of the prescribed visible inputs and the fixed prefix, and saturate off it. If $a(d(b))$ is already the marker use the identity.

There are three properties of the unclipped maps in $\mathcal A$ on the blocks under consideration.

1. A whole block is fixed, or it is sent into one strictly higher block. In the latter case the rule on it is $f(\lambda_r+t)=f(\lambda_r)+h^p(t)$ for $p=1$ or $2$, and the target block is $I_{r+p}$.
2. At a moved block start $x=\lambda_r$, $f(x)\le\lambda_{r+2}$. The gap immediately below $f(x)$ has order type at least $\lambda_{r+1}$.
3. The only moved block start whose image lies strictly inside a block is the middle clause in (4). In that case the immediately preceding block maps by $h^2$ and its images have supremum $\beta_r$ in the same block as $D_r$.

For the first property, away from the middle clause the maps on moved blocks are $h$ or $h^2$. For the second, an image equal to a block start is regular and has fewer predecessors in the source than its own cardinality. Thus the earlier images are bounded and the remaining interval has its full order type. For the middle clause the estimate follows from $D_r\ge\beta_r+\lambda_{r+1}$. This verifies all three.

Consider $x>d(b)$ with $ab(x)$ visible. If $a$ fixes $x$ there is no source gap. Otherwise both maps move the block of $x$.

*Interior of a block.* Write $x=\lambda_r+t$ with $t>0$. On the block of $x$, $a$ has the form in property 1 with exponent $p\le2$. The composition $ab$ on that same block has exponent $q\ge2$, by adding the exponents of $b$ there and $a$ on the image block. To see this, write $b(\lambda_r)=\lambda_s+v$ and apply additivity to $v+h^l(t)$, where $l$ is the exponent of $b$. Additive translation on the left preserves interval order types, so the two gaps in (6) have the types of the gaps at $t$ in $h^p$ and $h^q$. Applying $h^{q-p}$ embeds the former into the latter. Every point in the former lies strictly above all preceding values and below the endpoint, and those inequalities persist.

*Start of a block.* Write $x=\lambda_r$. We have $\operatorname{otp}G_a(x)\le\lambda_{r+2}$. If $b(x)$ is a block start $\lambda_s$, then $s\ge r+1$ and $G_{ab}(x)$ contains $G_a(\lambda_s)$, of type at least $\lambda_{s+1}$. Otherwise $b(x)=D_r$. The interval $[\beta_r,\beta_r+\lambda_{r+1})$ fits below $D_r$ above all earlier values of $b$, inside $I_{r+1}$. On that block $a$ has exponent $p'\ge1$. Therefore

$$
a(\beta_r+\lambda_{r+1})
=a(\beta_r)+h^{p'}(\lambda_{r+1})
\ge a(\beta_r)+\lambda_{r+2}.
$$

The entire interval from $a(\beta_r)$ up to this endpoint, exclusive, is in $G_{ab}(x)$. This proves (6) in the last case. $\square$

### The precise failure of the induction

Take $k\ge3$ and let $c$ be **any** answer to $(W_{10},h)$. Evaluating at $\lambda_0$ and $\lambda_1$ forces

$$
c(\lambda_2)=D_1,\qquad c(D_1)=\lambda_3,\qquad
\lambda_2<D_1<\lambda_3.
$$

So one input block is split, and part moves strictly within itself. Neither feature was allowed in property 1. In fact the first portion has infinitely many constraints. For $0\le t<\lambda_1$ we get
$c(\lambda_2+h^2(t))=D_1+h^2(t)$.
Thus even a refinement into subintervals has to handle portions where the same increment occurs on both sides. In the proof of (6) the estimate $q\ge2$ used one positive exponent from each factor. Permitting exponent zero breaks that estimate.

The next problem is to coordinate splits so that (6) remains true for new pairs. There is also a separate finite extraction requirement. Arbitrarily many rounds with varying systems would not establish DD.

### How much strength did the repair actually use?

The construction of §4 works in ZFC by itself. For example, choose consecutive uncountable regular cardinals $\lambda_0,\ldots,\lambda_N$. On Cantor normal form exponents use a strictly increasing map fixing everything below $\lambda_0$, sending $\lambda_r+t$ to $\lambda_{r+1}+t$ for $r<N$, $t<\lambda_{r+1}$, and continuing increasingly above the specified range. Replace every exponent in the Cantor normal form of an ordinal by its image, retaining coefficients. This gives a strictly increasing, successor-preserving map respecting addition, since comparison and absorption of Cantor normal form terms are unchanged. Each uncountable initial ordinal $\lambda$ satisfies $\omega^\lambda=\lambda$, so the map has the required orbit. The chain of §3 matters as a possible source of more structure for later rounds. Two rounds alone give no strength comparison.


## 5. A finite extraction theorem without a rank on projected actions

The main point here is that a left operand can pose only finitely many different demands when its moved, visible inputs form a finite set. Its fixed initial segment may be infinite. This last detail requires a separate argument for pairs from different parts of the order.

**Theorem 5.** Work on an ordinal width $\Gamma$ with marker $\Gamma$. Suppose we have labels for actions, including a starter as in DD with $k$ surviving passes. Give the nonidentity labels ordinal ranks. Assume the following two conditions.

* Each nonidentity action $a$ has only finitely many inputs $x\ge d(a)$ with $a(x)<\Gamma$.
* Whenever $a,b$ are nonidentity and $d(a),d(b)$ belong to the same interval $[\omega\xi,\omega(\xi+1))$, for every finite list of inputs there is an answer label $c$ satisfying the first-move equation exactly and $ca(x)=ab(x)$ on that list. If $c$ is nonidentity its rank is strictly below the rank of the label for $a$.

Then there is a complete **finite** board surviving $k$ passes. The rank is required only on the original labels and only for the indicated pairs.

**Proof.** Partition the width into the indicated intervals, clipping the last one if needed. If $d(a)$ lies in the interval starting at $\nu$, then $a$ fixes everything below $\nu$ and has only finitely many visible inputs from $\nu$ onward. In particular it saturates by the end of the interval.

Fix a nonidentity label $a$. For a challenger $b$ from the same interval, test just those finitely many $x\ge\nu$ with $a(x)$ visible. Below $\nu$ both operands are fixed, and the required first move of the answer is at least $\nu$. At a saturated input of $a$ both sides automatically saturate. Thus these finite tests give a full answer. The demands
$$
\left(a(d(b)),\ (a(b(x)))_{x\ge\nu,\ a(x)<\Gamma}\right)
$$
have only finitely many possibilities, since each component is a visible output of $a$ from the interval onward or the marker. Choose one lower-rank answer per realized demand, with the identity also allowed. Each choice works for every challenger giving that demand.

Start a tree with the starter. Give each nonidentity node these finitely many children, using demands from the entire original family. Identity nodes are terminal. No infinite branch is possible by rank descent. The tree is finite by König's lemma. Let $D$ consist of its actions with the identity adjoined.

For two generators in distinct intervals, there is no further label search. If $a$ starts earlier, $ab=a$, and the identity is an answer. If $b$ starts earlier, $ba=b$, and $c=ab$ works since $(ab)a=a(ba)=ab$ and $d(ab)=d(b)=a(d(b))$.

Pass to the monoid generated by $D$. For a generator on the left, a product on the right is answered by multiplying the answers in order, using $d(fg)=\min(d(f),d(g))$. For a word on the left, transport first by its rightmost generator and work leftwards. This proves completeness using the generator pairs alone.

Finally retain the first moves of the nonidentity generators, all their moved visible outputs, and the marker. This finite set is invariant under each generator. Every nonidentity product has first move the minimum of its factors' first moves, so restriction preserves first moves and (1). The starter orbit is retained. Renumber the visible positions in order, then forget duplicate actions. $\square$

**Corollary 6.** Suppose there are full answers with descending rank from every nonidentity left label, and $\Gamma\le\omega\cdot2$. Then the finite extraction conclusion holds without assuming the first bullet.

Indeed, each nonidentity action must cross the marker in finitely many iterations of its first move. Otherwise successive self-answers drop the first point of the infinite visible orbit and inherit the rest, giving an infinite descent. For a first move in the second block, crossing leaves only finitely many moved visible inputs. For a first move in the first block, some finite input must reach at least $\omega$ or saturate. In the former case infinitely many strictly increasing outputs starting there would force the value at $\omega$ to be at least $\omega\cdot2$. Hence all visible inputs are finite and there are finitely many of them. Apply Theorem 5.

For larger orders the finite-input assumption is substantive. A single action on $\omega\cdot3$ can send $x$ to $\omega+x$ up to saturation, cross in three passes, and have infinitely many moved visible inputs. Also, on the full interval of §4 a starter surviving multiple steps already has infinitely many moved visible inputs. A simultaneous restriction, or a different extraction argument, is needed.

## 6. Why even ranked solutions of all finite tests can fail

There is a separate reason to be careful with finite tests on *unrestricted* well-orders. The following construction uses the usual Silver indiscernibles under $0^\#$. It illustrates a genuine quantifier obstruction to a virtual-embedding proof of DD.

**Proposition 7.** For arbitrarily long finite orbits there are ordinal systems with these properties.

* For each nonidentity left label $F$, every right label $G$, and every finite input list, some answer passes that list, has the exact first move and has strictly smaller ordinal rank than $F$. For fixed $F$ even a common rank bound strictly below its rank works.
* Every nonidentity label crosses the marker on its critical orbit in finitely many steps.
* No complete family on the same positions can contain the starter, even if new arbitrary ordinal actions are allowed.

Here one can work in a set forcing extension making the relevant structures countable. That suffices for the example. Alternatively the initial countable-index Silver indiscernibles used below are already countable in the ambient universe.

### The source of the starter

Let $I_\xi$ enumerate the closed class of Silver indiscernibles for $L$. Use the order embedding of indices $\xi\mapsto\omega+\xi$. By indiscernibility and Skolem generation this induces an elementary self-map of $L$ with critical point $I_0$. Put $u_i=I_{\omega\cdot i}$, $\gamma=u_{k+1}$, $\eta=u_{k+2}$, where $k\ge3$. Write $D=V_\gamma^L$ and $E=V_\eta^L$. We have $D\prec E$, and both are models of ZFC. The restriction of the shift gives $h:D\to E$ with $h(u_i)=u_{i+1}$ through $i=k+1$.

Use the ordinal action on $[0,\gamma)$, including the harmless fixed prefix below $I_0$. On $I_n$ for finite $n$, $h^2(I_n)=I_{\omega\cdot2+n}$. Hence $h^2\,''u_1$ is cofinal in $u_3$. Lemma 1 already forbids a complete family containing this starter. Restricting the positions to $[I_0,\gamma)$ works as well if one restricts the labels to those fixing everything below $I_0$.

### The available labels

Make $E$ countable externally if needed. Take all elementary maps
$F:D\to V_\theta^L$ with $\theta\le\eta$ a limit and whose critical orbit reaches or passes $\gamma$ in finitely many steps, together with the identity. Rank a nonidentity label by $\theta$. Its action clips all outputs at least $\gamma$ to the marker. The following is a finite-data variant of the target-lowering argument of [Hu, Proposition 4.2](https://hexagonmath.org/pdf/2612.03816v1#page=9).

For transitive rank structures consider the assertion that there is a virtual elementary embedding respecting finitely many given ordinal equations and inequalities, with a specified critical point and a finite crossing. It can be formulated by the ordinary game of finite partial elementary maps. One player requests another source element and the other must extend the partial map. Require the specified values and a finite witnessing critical orbit at the outset, and require each requested ordinal below the critical point to be fixed. An external embedding guarantees an internal winning strategy for the responding player. Otherwise open-game determinacy gives the requesting player a strategy whose tree of legal responses is well founded internally. Its ordinal ranking still forbids an infinite play externally, whereas answering by the external embedding would give one. Conversely an internal responding strategy produces an external embedding once the source is countable, by enumerating it. This uses only finite plays inside the transitive model.

### Lowering the target on a finite list

Fix a nonidentity $F$. Choose a limit $\delta<\gamma$ with $F(\delta)>\gamma$, by going above an input that crosses the marker. If $F(d(G))$ clips to the marker, use the identity. Otherwise $d(G)<\delta$. For each test input $x<\delta$, prescribe $g(x)=G(x)$ if $G(x)<\delta$ and $g(x)\ge\delta$ otherwise. Require the same critical point as $G$ and a finite crossing of $\delta$. Inputs at or above $\delta$ are immaterial.

All these parameters are in $D$. In $E$ the assertion that some target $V_\epsilon^L$ supports this virtual map from $V_\delta^L$ holds, since the actual restriction of $G$ to that rank, with target height $G(\delta)<\eta$, gives the external witness. By $D\prec E$ one can take $\epsilon<\gamma$. Moreover the set of all finite data of this form over $\delta$ belongs to $D$. In $D$ take least target heights for the realizable data and use Replacement to bound them strictly by one $\epsilon_*<\gamma$, depending just on $\delta$.

Apply $F$ to this virtual existence assertion inside $D$. The responding strategy in $V_\theta^L$ supplies an actual external map
$$
K:V_{F(\delta)}^L\longrightarrow V_{F(\epsilon)}^L.
$$
Restrict it to $D$. Its target height is $K(\gamma)<F(\epsilon)<F(\epsilon_*)<\theta$. Its critical point is $F(d(G))$ and its finite crossing persists under restriction. Its ordinal action answers the prescribed list, because the exact values transfer to the corresponding $F(x)$ and the lower bounds transfer to $F(\delta)>\gamma$. The identity case can be assigned rank $\gamma$. This proves the uniform bound and Proposition 7.

Thus rank descent and the ability to meet every finite list, even in a single family with all the new labels available again, do not in general give one answer satisfying every equation on a well-order. Theorem 5 isolates one setting where the quantifiers *can* be exchanged.

### Sources for §6

* [Martin, *Determinacy of Infinitely Long Games*, §3.4](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=169) on indiscernibles and Skolem generation. The standard Silver-indiscernible facts used here include $L_{I_\xi}\prec L$, inaccessibility in $L$, and the critical point of the shift.
* [Bagaria, Gitman and Schindler, Lemma 2.6, Proposition 2.7 and the game argument](https://ivv5hpp.uni-muenster.de/u/rds/Remarkable6.pdf#page=6) on virtual embeddings, countable structures and prescribed finite values.

## 7. Where to resume

The two-huge hypothesis supplies the chain in §3. The construction in §4 answers two rounds on one full well-order. It does not produce a complete ordinal family, and its current actions do not meet the finiteness assumptions in §5. A natural next test is to take the forced split at $D_1$ and specify which gaps later maps must preserve on the two pieces. In particular, any new $b$ continuous at $x$ forces every available $a$ discontinuous at $x$ to remain discontinuous at $b(x)$ whenever $ab(x)$ is visible. The quantitative form is (6).

A second route is to seek a common restriction on which each map has only finitely many moved visible inputs and the relevant finite tests still have lower-rank answers. On that route Theorem 5 supplies the entire last step. Carrying out the restriction separately for each tested pair would leave precisely the difficulty exposed by Proposition 7.

Neither route currently gives $S\vdash\mathrm{DD}$ or a separation from LT.

