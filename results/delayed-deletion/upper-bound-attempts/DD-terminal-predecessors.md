> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-terminal-predecessors.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Delayed deletion from paths to a fixed endpoint

Research note · 25 December 2026

**Status.** I have two conditional finiteness results. The most direct is Theorem 10 in §8.1. If a starter is a finite word of ordinary huge ultrapowers and the first moves stay strongly inaccessible, all the first moves needed for extraction occur explicitly among the critical points of that word. A second approach uses a least terminal for chains of huge steps and an additional comparison condition. I have not constructed a family satisfying the test law for unboundedly many passes under either criterion. The most direct choice of actions fails at four passes. Propositions 11–13 rule out restricting the new virtual construction by critical orbits, even with the target height and exact crossing value specified. The construction from one measurable fails the new finiteness test in a particularly strong way, even if we put a uniform bound on how many steps any one map can take before saturation.

The path argument retains only points that can occur **on a path from the origin to the last required orbit point**. A point outside this set may lie numerically below the last point. We can discard it when the test in (3) holds, for example if any two retained points are connected in increasing order.

* Sections 1–2 give the reduction and a way to distinguish bounds on individual maps from bounds on paths made with different maps.
* Sections 3–4 use one fixed order of hugeness to get a finite bound on paths, and identify what additional compatibility gives a bound on the number of points.
* Sections 5–6 check the two proposed sources against the reduction.
* Sections 7–8 give a quantitative test, the exact cost of representing a mask on a finite huge chain, and the direct finiteness result. Sections 8.2–8.4 test the proposed restriction on a new virtual family with the desired finite-word starter.

## 1. The order supplied by the equation

Take a well-order with least point $o$ and last point $s$, the marker. A mask fixes $s$, is strictly increasing until it reaches $s$, and is constant thereafter. It is extensive. Write $d(a)$ for the first moved point, defaulting to $s$. Write $ab=a\circ b$.

A family passes finite tests if for every pair $a,b$ and every finite set $T$ of inputs there is a family member $c$ with
$$
                   d(c)=a(d(b)),\qquad c(a(x))=a(b(x))\quad(x\in T). \tag{1}
$$
DD asks for a finite order and a family satisfying this on the whole order, with a starter $h$ having $d(h)=o$ and $h^k(o)<s$, for each requested $k$. The identity may be adjoined. The extraction below needs neither ranks nor an assumption on the critical orbits of arbitrary labels.

On visible points define
$$
       x\longrightarrow y
       \quad\Longleftrightarrow\quad
       x<y<s\ \text{ and some }b\text{ has }d(b)=x,\ b(x)=y.
$$
Use $\preceq$ for the reflexive closure. It is important here that the witnessing map **starts** at $x$.

**Lemma 1.** The relation is transitive. Every map preserves arrows whenever the upper image is visible.

For transitivity take $a$ starting at $x$ and sending it to $y$, and $b$ starting at $y$ and sending it to $z$. Answer $(b,a)$ at $x$. Since $b$ fixes $x$, the answer starts at $x$ and sends it to $z$.

For preservation take a witness $b$ to $x\to y$ and answer $(a,b)$ at $x$. If $a(y)<s$, this gives a witness to $a(x)\to a(y)$. Both arguments only use one input. In particular consecutive points on a critical orbit are connected by arrows, by starting with its first step and applying preservation.

## 2. Restriction to paths ending at one point

Use a second relation $x\le_R y$. It means that a finite sequence of maps takes $x$ to $y$, allowing the empty sequence. This time a map can start below the point it moves. Thus $\preceq$ implies $\le_R$. Both relations imply the ordinary ordinal inequality. Relation $\le_R$ is also preserved by any map $a$ if the final image is visible. Indeed, for a single step by $b$ from $x$ to $y$, an answer at $x$ takes $a(x)$ to $a(y)$. Apply this to the successive steps of a path.

Fix $t=h^k(o)<s$, $k\ge1$. Define
$$
                    X=\{x:o\le_R x\le_R t\}. \tag{2}
$$
For the proposed restriction it matters whether, for each map $a$ starting in $X$, we have
$$
    x<y,\quad x,y\in X,\quad a(y)\in X\quad\Longrightarrow\quad a(x)\in X. \tag{3}
$$
One sufficient condition is that $X$ is a chain for $\le_R$. Indeed $x\le_R y$ then implies $a(x)\le_R a(y)\le_R t$, and $a(x)$ is reachable from $o$.

**Theorem 2.** If $|X|=m<\infty$ and (3) holds, there is a witness to $\mathrm{DD}(k)$ of width at most $m$. It suffices that (1) hold on lists of at most $m$ inputs. In particular this works when $X$ is a finite chain for $\le_R$.

**Proof.** Keep the labels starting in $X$ and the identity. On $X$ send all outputs outside $X$ to a new marker $*$. This includes visible outputs below $t$ that cannot reach $t$. By (3) discarded outputs form a final segment, so $\bar a$ is a mask. Each retained label has its correct first move, including when the first output goes to $*$.

There is no return to $X$ after leaving it along a path starting in $X$. If $z=b(x)$ and $a(z)\in X$, then $o\le_R x\le_R z\le_R a(z)\le_R t$. Thus the projection respects composition, even for a composite which is not itself a label.

Take an answer $c$ to $(a,b)$ on $X$. If $a(d(b))\in X$ then $c$ is retained, and the projected equation and first move follow. Otherwise $\bar a$ saturates at $d(b)$ or earlier, so the identity answers the projected pair. Identity cases are automatic. The starter orbit lies in $X$. Renumber and forget duplicates. $\square$

**The two conditions have different jobs.** Using arbitrary moves in (2) prevents return along a path. This alone does not prevent an increasing map from sending an earlier input outside $X$ and a later input back inside, which would violate (3).

For example, in the complete width-10 family from the appendix of [DD-left-promotion.md](DD-left-promotion.md), take origin 0 and endpoint 9. Equation (2) gives $X=\{0,1,2,3,4,5,6,7,9\}$. The mask $(0,1,7,8,9)$ starts at 2 and takes 3 to 8 outside $X$ and 4 to 9 inside. Projecting directly would fail. This is an example about the projection, on an already finite complete board. For endpoint 4 the same family gives the chain $\{0,1,2,4\}$, and the projection works. In the width-14 family of that appendix the endpoint 13 gives the chain $\{0,3,6,9,13\}$. The checks are in the appendix below.

### 2.1. No bound on an individual orbit can supply the missing path bound

Suppose every nonidentity in the family crosses, meaning some finite iterate takes its first move to $s$. For an integer $b\ge2$ keep just those masks which cross within $b$ moves, together with the identity. The restricted family still passes finite tests. When answering $(a,f)$ include the critical orbit of $f$ in the list. The first move and the tests force the orbit of the answer to be the $a$-image of that list stopped at the first marker.

**Lemma 3.** This restriction does not lose a single arrow $x\to y$.

Let $f$ witness the arrow. If $f(y)=s$ we are done. Otherwise set $z=f(y)$. Lemma 1, or two successive transports of the first move, gives a label $u$ starting at $z$. More explicitly the first self-transport has first move $y$, and transporting that label by $f$ gives first move $z$. The map $u$ fixes $x,y$. Transport $f$ repeatedly by $u$, testing at $x,y$ each time. The resulting labels start at $x$, send $x$ to $y$, and send $y$ to $u(z),u^2(z),\ldots$ up to the marker. The last one witnesses the same arrow with just two steps to saturation.

This explains why limiting the lengths of individual orbits, even uniformly, is very different from bounding chains in (2). To keep the starter one can use its own crossing length as the bound.

## 3. A source of a finite path bound from a fixed hypothesis

Write $\alpha\mathrel{H}\beta$ for “$\alpha$ is huge with target $\beta$”. We use the usual normal fine measure on $[\beta]^\alpha$ or, equivalently, an ultrapower $j:V\to M$ with critical point $\alpha$, $j(\alpha)=\beta$ and $M^\beta\subseteq M$. We use the version concentrating on sets of order type $\alpha$. The relation is transitive.

For the last fact, if $\alpha H\beta H\delta$, apply the second embedding to a huge measure for $\alpha H\beta$. Its image is internally a measure for $\alpha H\delta$. One must take care here, since closure under $\delta$-sequences alone need not make that measure a full ultrafilter externally. A direct argument avoids this issue. For each $Y\in[\delta]^\beta$ of order type $\beta$, transport the first measure to $[Y]^\alpha$ by the increasing enumeration of $Y$. Take the sum of these measures along the second measure on $[\delta]^\beta$. The sum is fine by fineness twice and $\alpha$-complete by completeness twice. For normality, a regressive choice from the small set is almost everywhere constant for each relevant inner measure, with value in $Y$. The resulting choice from $Y$ is almost everywhere constant by outer normality. This gives the desired witness. Compare [Wilson, slides 12–13](https://www.logicgroup.altervista.org/torino/ESTC2022/site/program/slides_pubbliche/TrevorMWilson_slides20220902173000.pdf#page=13).

**Proposition 4.** From a single 2-huge cardinal we can fix $o$ such that for every finite $N\ge1$ there is a terminal cardinal $t_N$ with the following properties.

1. There is a chain of $N$ huge steps from $o$ to $t_N$.
2. Every chain of huge steps starting at $o$ and staying at or below $t_N$ has at most $N$ steps.

Here is the short argument. Let $j$ be the 2-huge embedding, $o=\kappa_0$, $\kappa_1=j(o)$ and $\kappa_2=j(\kappa_1)$. We have $V_{\kappa_1}\prec V_{\kappa_2}$ and an elementary map $j\upharpoonright V_{\kappa_1}$ between them. This follows from closure through $\kappa_2$ and transfer of $V_o\prec V_{\kappa_1}$. The measure derived using the seed $j\,''\kappa_1$ gives a projected huge measure for $o H\kappa_1$ belonging to $V_{\kappa_2}$.

Induct on $n$ that $V_{\kappa_1}$ sees an $n$-step chain from $o$. Transfer by the restriction of $j$, prepend $o H\kappa_1$ and reflect the resulting existence statement by the elementary inclusion. The measures are genuine by rank bounds. This is the chain argument of [DD-fixed-hugeness.md, §3](DD-fixed-hugeness.md). Now take $t_N$ to be the **least** possible terminal of an $N$-step chain from this fixed $o$. A longer chain at or below it would have an earlier $N$-th step, a contradiction.

### 3.1. A tempting stronger conclusion is false

A bound on composable steps cannot be used as a bound on the number of disjoint intervals $[\alpha,\beta]$ with $\alpha H\beta$. Already
$$
                       o H\lambda H\mu H\nu
$$
forces unboundedly many such intervals strictly below $\lambda$ and above $o$. Indeed $V_\lambda\prec V_\nu$ by the adjacent huge inclusions. For each $\xi<\lambda$, $V_\nu$ sees a huge step above $\xi$, witnessed by $\lambda H\mu$. Reflect to $V_\lambda$ and repeat above the last endpoint.

This rules out directly counting gaps in a factorization of a fixed product. If $F=ab=ca$ with $d(a)=p$, then $c(x)=F(x)$ below $p$ and $c(p)<F(p)$ if $F(p)$ is visible. Transporting $a$ by $c$ at $p$ gives the arrow $c(p)\to F(p)$. Different possible $p$ for the same $F$ give disjoint such intervals. Even if all those arrows were huge, Proposition 4 alone would not bound their number. Section 7 shows how to count actual paths instead.

## 4. When the path bound gives a finite set

Here is a precise compatibility condition on actual huge witnesses. It uses only their behavior at the **one terminal** $t=t_N$. In this section $x,y$ are actual cardinals, and the models and witnesses are those in the ground universe. The positions in (2) may also be given increasing cardinal names, in which case use those names in the conditions below.

For each $y\in X\setminus\{t\}$ suppose there is a huge embedding $j_y:V\to M_y$ witnessing $y H t$. Ask only that
$$
          x<y,\quad x,y\in X\setminus\{t\}
          \quad\Longrightarrow\quad M_y\models x H t. \tag{5}
$$
The actual measure initially chosen for $x$ need not belong to $M_y$. An internal witness of the assertion suffices.

**Theorem 5.** Under (5), $|X|\le N+1$. Consequently if (3) and the finite-test law hold, this gives $\mathrm{DD}(k)$ whenever $h^k(o)=t$. Lists of at most $N+1$ inputs suffice.

Indeed $x$ is fixed by $j_y$. Thus
$$
                        M_y\models x H t
                  \quad\Longleftrightarrow\quad x H y. \tag{6}
$$
Any increasing finite sample from $X$ with the endpoints included is therefore an actual chain of huge steps. Apply Proposition 4. Property (3) is a separate condition on the actions. It follows, for example, if every two points of $X$ in increasing order can be connected by the actions.

The compatibility condition can be weakened. For this variant retain $o H x$ for every $x\in X$ above $o$ (so keep (5) for $o$ against every higher proper predecessor). If the proper predecessors in $X$ have $w$ colors and (5) holds only within each color, each color has at most $N$ members. Indeed a chain of one color can be preceded by $o$ and followed by $t$, omitting a repeated endpoint. This gives $|X|\le wN+1$. An even weaker sufficient condition for finiteness, without a numerical bound, is the absence of an infinite sequence $x_0<x_1<\cdots$ of proper predecessors such that $M_{x_j}$ misses $x_i H t$ for every $i<j$. Apply infinite Ramsey to the two colors “sees” and “misses” on any countably infinite subset. The first homogeneous alternative is excluded by Proposition 4.

By transitivity, the cardinal part of (5) is realized on every chain attaining $t_N$, by (6). It is compatible with arbitrarily many steps. What is missing is a family of actions with the required starter and transport law whose entire set (2) has this property. Choosing a chain and putting arbitrary masks on it simply asks the original finite question again.

### 4.1. Why the diagonal must be excluded

There is a sharp limitation. Suppose $o H y H t_N$ and $j_y$ is any witnessing embedding for the second step. Then
$$
                            M_y\not\models y H t_N. \tag{7}
$$
Otherwise any chain from $o$ to $y$ is still a genuine chain in $M_y$. Its original witnesses are below $t_N$ in rank, and closure gives correctness there. Append the supposed step $y H t_N$ inside $M_y$. By elementarity, as $o$ and the finite length are fixed and $j_y(y)=t_N$, we obtain in $V$ a chain from $o$ to $y$ one step longer. Iterating contradicts Proposition 4.

In particular, using terminal maps strong enough to see their own huge step would destroy the chosen finite-height bound. Condition (5) asks only for strictly earlier origins. This distinction motivates looking at graphs or measures which can be compared below the current critical point, with no uniform transfer of the whole family.

## 5. The full family from one measurable has arbitrarily long paths

This result is stronger than cofinality of the available first moves. In a single interval we can prescribe a whole finite increasing list as successive members of one critical orbit, then continue with the original starter tail.

Use the notation and the construction of [DD-probe-threshold.md, §2](DD-probe-threshold.md). The only background needed here is as follows.

* Beginning with a normal measure on $\kappa$, take its successive internal normal ultrapowers. Write $M_1,M_2,M_3$ for the first three target models. They compute the same generalized Chang hierarchy $W$ built with $\kappa$-sequences, since all three have the original $\kappa$-sequence closure. Write $W_\alpha=V_\alpha^W$.
* The starter $h:M_1\to M_2$ has critical point $o=u_0$. Set $u_{i+1}=h(u_i)$ before clipping. The next internal embedding $J:M_2\to M_3$ has critical point $p=u_1$ and $J(u_i)=u_{i+1}$ for $i\ge1$. Both embeddings fix the parameter $\kappa$ used to define $W$. Both restrict to elementary maps of the corresponding ranks of $W$.
* The original family uses elementary maps from $W_{u_m}$ to $W_\theta$, with $u_m\le\theta\le u_{m+1}$ a limit, fixing ordinals below $o$ and having a finite critical orbit crossing $u_m$. We can take $m=k+1$ for $k$ passes, with $m\ge2$. The ranks have been made countable by a set collapse, leaving the ground structures fixed.

**Theorem 6.** There is a set $A\subseteq[o,p)$ containing $o$, of order type $p$ and cofinal in $p$, such that for every nonempty finite increasing tuple $s_0<\cdots<s_{r-1}$ from $A$, the family contains a label with critical orbit
$$
              s_0,\ldots,s_{r-1},u_1,u_2,\ldots,u_m. \tag{8}
$$
The last entry here is the original marker. The same ground set $A$ works for every finite $m\ge2$, using the corresponding collapse if needed.

**Proof.** For the argument inside the uncollapsed models use the extension systems from §2.3 of the earlier note. A virtual witness is a nonempty system of finite partial elementary maps closed under restriction and allowing extension to each requested source element. Require that ordinals below a specified critical point be fixed, and impose the finitely many orbit equations whenever their arguments are present. The assertion about this system is first order.

An actual external embedding gives an internal extension system. Starting with the legal finite maps, delete those failing extension to some source element and continue by intersections at limits until stabilization. Finite restrictions of the actual map survive every deletion. In the other direction a system gives an actual embedding after the source is made countable by following an enumeration. For the ranks in use, the structures and their finite maps are the same in $M_2$ and $M_3$. A system belonging to $M_2$ need not itself belong to $M_3$, but its existence for fixed structures transfers. The stabilized deletion calculation is absolute between the two models stage by stage, using the same individual finite maps and all the same ordinals.

In $M_2$ let $G$ consist of the nonempty finite increasing tuples from $[o,p)$ which satisfy the following for **all integers** $m\ge2$. There is a virtual witness from $W_{u_m}$ to $W_{u_{m+1}}$ with the orbit (8). This is a set in $M_2$. The sequence from $u_1$ onward is available in that model by iterating the ordinal action of its internal normal ultrapower $J$ finitely many times. The singleton $(o)$ belongs to $G$, witnessed externally at every height by $h$.

The crucial implication is
$$
                     s\in G\quad\Longrightarrow\quad
                     s^\frown(p)\in J(G). \tag{9}
$$
Here $s$ denotes a tuple. In $M_3$ the definition of $J(G)$ uses $u_2$ in place of $u_1$ and increases each later index by one. The requirement on $s^\frown(p)$ at index $m$ is therefore exactly the old one on $s$ at index $m+1$. It holds by absoluteness of the extension-system assertion. Also $(p)\in J(G)$, witnessed externally at every required height by $J$.

Now let $B$ be any bounded subset of $[o,p)$ in $M_2$ all of whose nonempty increasing finite tuples belong to $G$. Then $J(B)=B$. In $M_3$ the point $p$ is strictly above $B$, is below $J(p)$, and can be appended to every one of those tuples, with the singleton case included. For any prescribed $\xi<p$ we can also require it to be above $\xi$. By elementarity there is a point $y<p$ above $B$ and $\xi$ such that all the finite tuples of $B\cup\{y\}$ belong to $G$.

Build an increasing sequence by recursion of length $p$ in $M_2$, beginning with $o$ and taking least choices. The cardinal $p$ is measurable, in particular regular, **in $M_2$**. Every earlier stage is therefore bounded. At limit stages membership of finite tuples is preserved automatically. The resulting set has order type $p$ and is cofinal, facts which persist externally. The extension systems for the requested height give the maps after the collapse. $\square$

Every earlier point of $A$ has an arrow to every later one, by taking a tuple of length two. Every point of $A$ has an arrow to $p$ by a singleton. Consequently (2) contains $A$ for every $t=u_k$ with $k\ge1$. In fact any such finite tuple can be appended after $o$ when its first point exceeds $o$. Thus the failure persists if we count only points on single critical orbits from $o$ ending through the specified tail.

By Lemma 3 the arrows themselves survive a bound on individual crossing lengths as small as two, although the long simultaneous orbit assertion need not survive that bound. One may keep the starter by using the larger bound $k+1$. Cutting down the original family merely by limiting how many steps each label takes cannot restore finiteness of (2).

## 6. A test at four passes for the proposed huge-cardinal starter

Take a chain
$$
                     \lambda_0 H\lambda_1 H\cdots H\lambda_L
$$
with the ordinary huge ultrapower $j_i$ at step $i$, using an index set of size $\lambda_{i+1}$. The proposed starter in §3 of the fixed-hugeness note is the external ordinal composite
$$
                     h=j_0\circ j_1\circ\cdots\circ j_{L-1}.
$$
It sends $\lambda_i$ to $\lambda_{i+1}$ for $i<L$. We check whether it could have the witnesses of §4 for the positions in (2), allowing arbitrary other masks and even a restriction to a sparse invariant set.

**Proposition 7.** For $k\ge4$ this starter cannot meet the terminal witness condition that every proper member of $X$ is huge with target $t=\lambda_k$. In fact the transport law forces a proper member of $X$ which is not strongly inaccessible in the ground universe.

First, for **any** starter surviving four passes, put $u_i=h^i(o)$. Finite tests alone force the following configuration.
$$
                         u_2\to q\to u_3,\qquad
                         u_3\to h(q)\to u_4. \tag{10}
$$
Take an answer $a$ to $(h,h)$ on $u_0,u_1$. It starts at $u_1$, takes $u_1$ to $u_2$ and $u_2$ to $u_3$. An answer $c$ to $(a,h)$ on $u_0,u_1$ has
$$
             c(u_0)=u_2,\qquad c(u_2)=u_3.
$$
Thus $q=c(u_1)$ lies strictly between those values. Transport the two arrows $u_0\to u_1\to u_2$ by $c$ and then by $h$ to obtain (10). All the displayed points lie on paths from $o$ to $t$.

Now take $u_i=\lambda_i$. Since $\lambda_2<q<\lambda_3$, the factors to the right of $j_2$ fix $q$. Write $\delta=j_2(q)$. Then
$$
                   \lambda_3<\delta<(2^{\lambda_3})^+.
$$
Indeed the representing functions for elements below $j_2(q)$ have domain of size $\lambda_3$ and range contained in $q$, so there are at most $2^{\lambda_3}$ of them. The two remaining factors do not increase the cardinality beyond $2^{\lambda_3}$ either. Each uses an index set of size at most $\lambda_3$ and $(2^{\lambda_3})^{\lambda_3}=2^{\lambda_3}$. By extensivity,
$$
                    \lambda_3<h(q)<(2^{\lambda_3})^+.
$$
This interval has no strongly inaccessible cardinal. If $h(q)$ were such a cardinal, strong limit would give $2^{\lambda_3}<h(q)$, contrary to the cardinality bound. This proves the proposition.

The obstruction concerns the proposed identification of positions with actual huge cardinals and these particular ordinal actions. It does not exclude a differently defined action on the same cardinals. In particular it does not assume the other actions are obtained from elementary embeddings. If the family is constructed after a collapse, the cardinal names, inaccessibility and the displayed size computations refer to the ground model.

## 7. The finite bound has to be large even for composable steps

Counting connected steps matters. Many different points could otherwise be incomparable. Here is a self-contained version of the exponential part of [Dougherty, §2, Lemmas 2 and 3](https://arxiv.org/pdf/math/9205202#page=5), keeping arrows between successive points. The stronger growth arguments in that paper are unnecessary for this test. The use of critical sequences under transport also appears in [Dougherty and Jech, §9](https://arxiv.org/pdf/math/9209202#page=33).

Let $E_0=1$ and $E_{i+1}=2^{E_i}$. For $k\ge2$ there is a chain of **at least $E_{k-1}$ actual arrows** from $o$ to $u_k$. In particular, under the one-color hypotheses of Theorem 5 one needs $N\ge E_{k-1}$. At $k=3,4,5$ this gives $4,16,65536$ steps respectively. No left distributive law is assumed.

Write $[x,y,z]$ for a label starting at $x$ and taking $x$ to $y$ and $y$ to $z$. A transport takes a triple to its pointwise image when all three images are visible, by testing on its first two entries. The starter gives $[u_i,u_{i+1},u_{i+2}]$ for each possible $i$ by repeated transport by $h$.

Suppose we have triples $[p,b_i,b_{i+1}]$, $0\le i<n$, with $p<b_0<\cdots<b_n$, and a triple $[x,p,b_0]$ with $x<p$. We get $2^n$ triples with common first entry $x$ whose consecutive last two entries run from $p$ to $b_n$. Start with $[x,p,b_0]$. At step $i$ the label for $[p,b_i,b_{i+1}]$ fixes $x$ and sends the current endpoints $p,b_i$ to $b_i,b_{i+1}$. Transport all the triples by that label and append the resulting list. This doubles its length, with the two parts meeting exactly.

Starting with $[u_{k-2},u_{k-1},u_k]$, lower the common first entry one orbit step at a time by the preceding paragraph. The extra starter triple needed at each step is available because the old list starts one orbit point past its common first entry. At the end we have $n=E_{k-2}$ triples $[o,b_i,b_{i+1}]$ with $b_0=u_1$ and $b_n=u_k$.

Begin with the one arrow $o\to b_0$. At step $i$ transport the current path from $o$ to $b_i$ by the label of $[o,b_i,b_{i+1}]$. This gives a path from $b_i$ to $b_{i+1}$. Appending it doubles the number of arrows. The final length is $2^n=E_{k-1}$, as claimed.

## 8. Exact cost of using ordinary huge ultrapowers as the actions

There is a broader explanation of the four-pass failure. It applies even to arbitrary reorderings and repetitions of ordinary huge factors, including factors not in the initial chain.

**Lemma 8.** Let $j$ be an ordinary huge ultrapower with critical point $\alpha$, target $\beta$ and index set of cardinality $\beta$. If $x<j(x)$ and $j(x)$ is strongly inaccessible in the ground universe, then $x=\alpha$.

For $\alpha<x\le\beta$ the counting argument of §6 shows that $j(x)$ lies strictly above $\beta$ and below $(2^\beta)^+$. For $x>\beta$, every strongly inaccessible $\rho>\beta$ is fixed by $j$. Indeed there are fewer than $\rho$ functions from the index set to each given ordinal below $\rho$, so $j(\xi)<\rho$ for $\xi<\rho$. Every representative into $\rho$ has bounded range by regularity, proving $j(\rho)=\rho$. If $j(x)=\rho>x$, then $j(x)<j(\rho)=\rho$, impossible. Points below $\alpha$ are fixed. $\square$

**Theorem 9.** If an ordinal composite of $L$ such factors moves each of $b$ distinct inputs to a strongly inaccessible value, then $L\ge b$. In fact the list of critical points of the factors must contain each such input.

Follow the computation of a given input backwards from its final value, ignoring stationary factors. At the last strict step Lemma 8 shows that its input was the critical point of that factor and hence was itself strongly inaccessible. Apply the same reasoning at every earlier strict step. In particular the very first strict step has critical point equal to the original input. This argument allows arbitrary terminal clipping as long as the outputs in question are visible.

Suppose, then, that all points on paths from $o$ to $t=u_k$ have their literal values strongly inaccessible, as in the proposed use of actual huge cardinals. For $k\ge3$, §7 gives a path with at least $E_{k-2}$ arrows from $o$ to $u_{k-1}$. Each of its $E_{k-2}+1$ or more points is strictly moved by $h$. To see strictness, between successive orbit points $u_i\le x<u_{i+1}$ one has $h(x)\ge u_{i+1}>x$, and $u_{k-1}$ itself moves. The image path starts at $u_1$ and ends at $t$, so all these outputs are in $X$. Consequently
$$
                  \boxed{L\ \ge\ E_{k-2}+1}. \tag{11}
$$
At four passes this requires at least five factors, and at five passes at least seventeen. These numerical bounds use only the exponential part of the critical-sequence construction. The argument applies to any longer witnessed path in place of that estimate.

**Conversely, on a chosen finite chain this cost is exact.** Take any $\lambda_0 H\lambda_1 H\cdots H\lambda_N$ and any finite mask on those positions. Allow a cut at the first saturated input to specify which points are visible. Every remaining strict assignment $\lambda_i\mapsto\lambda_j$ has an ordinary huge ultrapower realizing it by transitivity of $H$. Apply these factors in decreasing order of **input**. Each factor fixes all lower inputs still to be processed. It fixes every higher output already assigned since these are strongly inaccessible and strictly above its target. The fixed prefix stays fixed. This realizes the mask on the prescribed positions, using exactly one factor per strict visible assignment, which is optimal by Theorem 9.

This converse only gives equality on that finite chain. It supplies neither the equations on intermediate ordinals nor a rule choosing a complete family of masks. Its significance is that factoring the actions this way requires deciding each individual moved input in advance. Using a short word of ordinary huge ultrapowers cannot generate the required extra inaccessible positions for free.

### 8.1. Direct finiteness without any comparison of terminal witnesses

The same calculation gives a separate sufficient condition. Here there is **no need for (3), (5), a least endpoint, a rank on answers, or a bound on the length of their descriptions**.

**Theorem 10.** Work on an ordinal interval $[o,s]$ with a finite-test family. Suppose the visible action of $h$ comes from a finite composite of $L$ ordinary huge ultrapowers as in Lemma 8, with final clipping allowed. Suppose every visible first move of the family is a strongly inaccessible cardinal in the ground universe. If $h^{k+1}(o)<s$ and $d(h)=o$, then $\mathrm{DD}(k)$ holds at width at most $L$. Tests of size at most $L$ suffice.

Let $C$ be the set of visible first moves and put $Y=C\cap[o,u_k]$. For $x\in Y$, choose any label $b$ starting at $x$. The first-move clause for $(h,b)$ alone implies that $h(x)$, which is visible by the spare pass, belongs to $C$. We have $h(x)>x$ by the orbit argument above. Therefore Theorem 9 gives the explicit inclusion
$$
        \boxed{\quad Y\subseteq
         \{\operatorname{crit}(j):j\text{ occurs in the given word for }h\}.\quad} \tag{12}
$$
In particular $|Y|\le L$. The same first-move clause for $(a,b)$ shows that every label preserves $C$ up to saturation. Clip all values above $u_k$ to a new marker. By extensivity no value above this cutoff can return. The first moves of the clipped labels are correctly retained since $Y$ is an initial segment of $C$. Apply (1) to the single finite list $Y$, restrict, and renumber. The starter orbit through $u_k$ belongs to $Y$. This proves the claim.

Only the first moves **in $h(Y)$** have to be strongly inaccessible in the proof. Also, the spare pass merely ensures visibility at $u_k$. If it is unavailable, use the same argument on $C\cap[o,u_{k-1}]$ to keep $k-1$ passes. A family consisting of finite words of ordinary huge ultrapowers with all critical points at least $o$, clipped only at the common marker, automatically has strongly inaccessible visible first moves. Indeed a nonidentity word starts at its least critical point. Cuts at strongly inaccessible positions are harmless for this assertion.

This shifts the burden to constructing the finite-test family, with a particularly stringent necessary condition on its starter. With the spare pass and $k\ge2$, §7 and (12) require $L\ge E_{k-1}+1$. Even without a spare pass, (11) rules out the one-factor-per-orbit-step proposal for $k\ge4$. Arbitrarily long words are available from the cardinal hypothesis. No argument here shows how to choose a word whose required off-orbit critical points continue to work under all transports.

### 8.2. The tempting restriction to inaccessible orbits fails

There is a way to obtain the finite-test law **with precisely such a starter** before imposing the inaccessibility requirement. The next proposition shows why simply selecting the labels with good critical orbits, even checking every entry of each orbit, will not combine the two ingredients.

Work in the ground universe. Let $h$ be any finite composite of the ordinary huge ultrapowers of Lemma 8, with all critical points at least $o$, starting at $o$ and sending
$$
                o=u_0\mapsto u_1\mapsto \cdots\mapsto u_{m+1},
                 \qquad m\ge4,
$$
where all these points are strictly increasing strongly inaccessible cardinals. Put $p=u_1$, $\gamma=u_m$, $\eta=u_{m+1}$. These hypotheses are realized for arbitrarily large finite $m$ by §3 and the starter of §6. The argument here also applies to words with extra factors. It only uses the designated orbit.

For simplicity use $L$ here to denote the constructible universe, and write $D=V_\gamma^L$, $E=V_\eta^L$. Each factor restricts to an elementary self-map of $L$ by definability and absoluteness of the constructible hierarchy between the universe and the ultrapower. Composing these restrictions gives an elementary self-map of $L$ with the specified ordinal action. The pointwise fixation below $o$ gives $V_o^L\prec V_p^L$. Transferring elementary inclusions between these set structures along the orbit gives $D\prec E$. The ranks used here satisfy ZFC since the heights are inaccessible in the ground universe.

After collapsing $E$ to be countable, take the family of all elementary maps $D\to V_\theta^L$ with $\gamma\le\theta\le\eta$ a limit, first move at least $o$, and finite critical orbit crossing $\gamma$. Adjoin the identity. Use the ordinal actions on $[o,\gamma]$ clipped at $\gamma$. This contains the given starter. It passes finite tests by the virtual version of [Hu, Proposition 4.2](https://hexagonmath.org/pdf/2612.03816v1#page=9) from §6 of the fixed-hugeness note.

To recall the argument, for left label $F$ and right label $G$ handle the identity cases separately. If $F(d(G))\ge\gamma$ the identity answers. Otherwise choose a limit $\delta<\gamma$ with $F(\delta)>\gamma$ and $\delta>d(G)$. Prescribe the first move of $G$, its orbit through the crossing of $\delta$, and its action on the requested inputs below $\delta$. Use exact outputs below $\delta$ and only the lower bound $\delta$ for larger outputs. Those are parameters in $D$. In $E$ the existence of a virtual witness from $V_\delta^L$ to some $V_\epsilon^L$ holds by the external restriction of $G$ with target height $G(\delta)<\eta$ and the extension-system argument of §5. Reflect to $D$, then transfer by $F$. Realize the resulting system by an actual map $K$ on $V_{F(\delta)}^L$ with target $V_{F(\epsilon)}^L$. Its restriction to $D$ has target height $K(\gamma)<F(\epsilon)$ below the target height of $F$. It has the transferred critical orbit up to clipping, and the tests give (1). Inputs at or above $\delta$ already saturate. This verifies the law and the strict decrease of the target height for nonidentity left operands.

**Proposition 11.** Restrict this family to the identity and the labels whose **entire visible critical orbits** consist of strongly inaccessible cardinals of the ground universe. This restriction fails even the first-move clause of (1). The same failure holds if only the first move is checked. The offending right label may have a prescribed tail beginning $u_3,u_4,\ldots,u_m$.

**Proof.** First obtain in the unrestricted family a map with critical orbit
$$
                          p,u_3,u_4,\ldots,u_m.
$$
Indeed an answer to the starter against itself on the orbit gives the shift beginning at $p$. Transport this shift by $h$ to get one beginning at $u_2$. Transport the shift beginning at $p$ by the shift beginning at $u_2$, testing on the orbit. This skips $u_2$, as required. Thus there is a virtual witness to that prescribed orbit already in the ground universe. The extension systems express this without the collapse.

By the proof of Theorem 9 applied backwards along the computation of $h(p)=u_2$, each strict step of this computation is a genuine huge step. Transitivity gives $p H u_2$. Take an ordinary huge ultrapower $j:V\to M$ witnessing it. This particular $j$ fixes all the $u_i$ for $i\ge3$ by Lemma 8 and its proof. In particular $\gamma$ and $\eta$ are fixed, and the constructible structures are unchanged.

In $V$ form the set
$$
 S=\{x:o\le x<p,\ x\text{ strongly inaccessible, and a virtual label has orbit }
                         x,u_3,u_4,\ldots,u_m\}.
$$
The virtual assertion includes the source $D$ and the original allowed range of target heights. Then $p\in j(S)$. The inequality $p<j(p)=u_2$ is strict, $p$ is strongly inaccessible in $M$, and the virtual system assertion transfers by absoluteness for the fixed constructible structures. Importantly, the prescribed tail omits the moved parameter $u_2$. Hence $S$ is unbounded in $p$. In fact it belongs to the normal measure derived from $j$ at $p$.

Choose $x\in S$ above $o$ and outside the finite list of critical points of factors of $h$. Realize its label $b$ in the collapse extension. Both $h$ and $b$ have the required inaccessible orbits. But $x<h(x)<h(p)=u_2$ and Theorem 9 shows that $h(x)$ is **not** strongly inaccessible. Any answer must start at exactly $h(x)$. The selected family therefore lacks an answer even for the empty test. $\square$

The two requirements now have a precise mismatch. The virtual construction from a fixed 2-huge hypothesis supplies finite tests, strict rank descent, and a finite-word starter with arbitrarily many passes. Checking strong inaccessibility of each label's own orbit separately does not even give closure of first moves. Theorem 10 needs only a restriction closed under the required tests, but that restriction must coordinate different labels.

### 8.3. No selection by critical orbits alone works here

There is an obstruction even for much more selective rules on the family of §8.2. Call a subfamily invariant under replacement with the same critical orbit if, whenever it contains one label, it contains all labels of the ambient family with exactly the same clipped critical orbit through the marker, allowing the target height to vary.

**Proposition 12.** Let such a subfamily contain $h$ and pass finite tests. Then its set of first moves contains a cofinal subset of $u_3$, and so does its set (2) with $t=u_k$, for $3\le k<m$.

Take $a$ answering $(h,h)$ on the finite starter orbit. Thus $d(a)=p=u_1$ and $a(u_i)=u_{i+1}$ for $1\le i<m$. Next take $c$ answering $(a,h)$ on the same list. Its critical orbit is exactly
$$
                        o,u_2,u_3,\ldots,u_m.
$$
The orbit skips the input $p$, leaving $c(p)$ unspecified.

For clarity, already the ordinary huge word obtained by jumping directly from $o$ to $u_2$ and then using the consecutive huge steps from $u_2$ on has this orbit. Such an initial jump is available by transitivity of $H$. The word is evaluated with higher critical points first. Its restriction to $D$ is an ambient label with target $E$. It sends $p$ strictly above $u_2$ to a point which is not strongly inaccessible, by Lemma 8. Hence even admitting **all ordinary huge words with this one prescribed orbit** is incompatible with a requirement of inaccessible first moves. An answer to that word on the left against $a$ would have to start at its value at $p$.

To get cofinally many different values, work with the ground Silver indiscernibles $I_\xi$ for the constructible universe. We use the standard facts that a measurable suffices for $0^\#$, that the indiscernibles generate the constructible universe by Skolem terms, that they include the uncountable cardinals, and that the hull on the indiscernibles below an uncountable cardinal $\lambda$ is $L_\lambda$. See [Martin, §3.4, Theorem 3.4.8 and the discussion on p. 173](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=168). At each of the strongly inaccessible $u_i$ the cardinals below it have order type $u_i$, hence $I_{u_i}=u_i$.

Choose any $u_1\le\delta<u_3$. On indices fix everything below $o$, and prescribe
$$
       o\mapsto u_2,\qquad p\mapsto u_2+\delta,\qquad
       u_i\mapsto u_{i+1}\quad(2\le i\le m).
$$
Fill each intervening interval in increasing order, and continue increasingly afterwards. This is possible since the interval from $o$ to $p$ has type $p$ and has at least that much room in its target. The later intervals have room by the larger initial ordinals at their right endpoints. By indiscernibility the induced substitution on Skolem terms gives an elementary map of $L$. It fixes ordinals below $o$ by the hull property. Its restriction to $D$ is a label $c_\delta$ with the indicated orbit and with
$$
                       c_\delta(p)=I_{u_2+\delta}=q_\delta.
$$
These values are cofinal below $u_3$ by continuity of the enumeration. The replacement hypothesis includes all those labels. Transporting $a$ by $c_\delta$ gives a first move at $q_\delta$ and the arrow $q_\delta\to u_3$. Transporting $h$ by $c_\delta$ gives $u_2\to q_\delta$. This proves both claims.

In particular even a rule that chooses a very sparse set of allowed critical sequences cannot supply the desired finiteness if it treats all realizations of each chosen sequence equally. One must distinguish maps at an input omitted by their common orbit. This failure arises already in the first two transports from the starter.

### 8.4. Keeping the target and the exact last value does not restore finiteness

Here is a shorter obstruction needing only a normal measure. It applies even if a selection rule distinguishes target heights and exact crossing values. In fact we need only invariance under iteration of one particular precomposition at a single orbit.

**Proposition 13.** Suppose a subfamily of §8.2 contains $h$ and passes finite tests. Let $a,c$ be as in Proposition 12. There is an elementary self-map $r$ of $D$ in the ground universe fixing the whole critical orbit of $c$ in its source such that if the subfamily contains all $c\circ r^n$, then $X$ is infinite for $t=u_k$, $3\le k<m$. Under this same inclusion hypothesis, some visible first move of the subfamily fails to be strongly inaccessible.

Indeed, use an ordinary normal measure at $p$, available from $p H u_2$, and restrict its ultrapower to the constructible hierarchy. Every strongly inaccessible above $p$ is fixed by the counting and bounded-range argument of Lemma 8, this time with index set of size $p$. Thus the restriction $r:D\to D$ fixes $o$ and all the $u_i$ for $2\le i<m$. It fixes every ordinal below $o$ as well. But
$$
                    p<r(p)<r^2(p)<\cdots<u_2.
$$
Every $c_n=c\circ r^n$ is an ambient label with exactly the same target as $c$. It agrees with $c$ on every input of its critical orbit, even giving the identical final, unclipped crossing value. Each $c_n$ even answers the same pair $(a,h)$ on the same starter orbit tests, since every visible $a(u_i)$ is $o$ or one of $u_2,u_3,\ldots,u_{m-1}$. Nevertheless the values
$$
                q_n=c_n(p)=c(r^n(p))
$$
are strictly increasing in $(u_2,u_3)$. As in Proposition 12 the tests give $u_2\to q_n\to u_3$, and each $q_n$ is a first move. Since $h(q_n)<u_4\le\gamma$, every $h(q_n)$ is also a visible first move. Theorem 9 allows only finitely many of these to be strongly inaccessible. $\square$

In particular, choosing labels by their critical orbit together with the target height and the exact crossing value still fails. The obstruction uses the freedom to change just the values on inputs missing from the orbit. The argument makes no claim about a rule that fixes some of those inputs as well.

## 9. What the construction still needs

Theorem 10 isolates a construction problem. A first necessary choice is which realizations of the orbit $o,u_2,u_3,\ldots$ to admit, controlling their values at $u_1$ simultaneously with the allowed first moves. It suffices to obtain finite tests among maps starting at inaccessible cardinals, with just the starter coming from an ordinary finite word, and with arbitrarily many passes. The direct representation of finite masks in §8 explains why it would be circular to choose the entire action on an already completed finite chain.

The alternative finite path bound comes from the least possible endpoint for a chain of **ordinary** huge steps. This part works with a fixed 2-huge assumption for arbitrarily large finite bounds. The conditional extraction only counts labels that contribute to paths returning to one terminal. No global bound on other critical points, on the number of targets of a huge cardinal, or on the ranks of the labels is needed.

For that alternative the outstanding task is to build actions with the finite-test law for which the points on those paths satisfy (3) and have compatible witnesses as in (5), possibly with more than one color. The two examples narrow this task. The unrestricted virtual construction reflects much too much, including the step at the current critical point. The composite with one ordinary huge ultrapower per orbit step does not preserve the required cardinal type even on positions forced by the first few equations. I do not obtain a weaker upper bound for DD from these results.

## Appendix. Finite checks for §2

This Python 3 check uses the two families in the earlier note. Bit $i$ records a visible output $i$. The code checks all original pairs, computes reachability, verifies the failed projection at 9, and checks every pair again after the two successful projections. These give 19 distinct masks on five visible points and 12 masks on four respectively. These examples check the projection only.

```python
from itertools import product

def check(width, codes):
    def mask(m):
        v = [i for i in range(width) if m >> i & 1]
        return tuple(v + [width] * (width + 1 - len(v)))
    B = {mask(m) for m in codes}
    def first(f):
        return next((i for i,v in enumerate(f) if i != v), len(f)-1)
    def compose(f,g):
        return tuple(f[x] for x in g)
    def complete(D):
        for a in D:
            have = {(first(c), compose(c,a)) for c in D}
            assert all((a[first(b)],compose(a,b)) in have for b in D)
    complete(B)
    assert all(compose(a,b) in B for a,b in product(B,repeat=2))
    # Identity and product closure make reachability a one-map test.
    assert tuple(range(width+1)) in B
    def path(x,y):
        return any(a[x] == y for a in B)
    def project(t):
        X = [x for x in range(t+1) if path(0,x) and path(x,t)]
        assert all(path(x,y) for x in X for y in X if x < y)
        labels = [a for a in B if first(a) in X or first(a)==width]
        idx = {x:i for i,x in enumerate(X)}
        m = len(X)
        D = {tuple(idx.get(a[x],m) for x in X)+(m,) for a in labels}
        for f in D:
            assert all(f[i] < f[i+1] or f[i] == f[i+1] == m for i in range(m))
        complete(D)
        return X,len(D)
    if width == 10:
        A = [x for x in range(10) if path(0,x) and path(x,9)]
        assert A == [0,1,2,3,4,5,6,7,9]
        assert (0,1,7,8,9,10,10,10,10,10,10) in B
        print(width, project(4))
    else:
        print(width, project(13))

check(14, [
    0, 1, 3, 5, 7, 8, 9, 11, 13, 15, 24, 31,
    40, 47, 56, 63, 64, 65, 67, 69, 71, 73, 127, 192,
    199, 255, 320, 327, 383, 448, 455, 511, 512, 513, 515, 517,
    519, 521, 523, 525, 575, 577, 585, 967, 1023, 1536, 2047, 2560,
    4095, 4608, 4621, 6143, 6656, 8191, 8192, 8193, 8195, 8197, 8199, 8201,
    8203, 8205, 8255, 8257, 8265, 8647, 8703, 8704, 8717, 10239, 10752, 12287,
    12800, 12813, 14335, 14848, 16383,
])

check(10, [
    0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12,
    15, 16, 17, 19, 20, 31, 32, 33, 34, 35, 36, 37,
    47, 48, 51, 63, 64, 65, 66, 67, 68, 69, 79, 80,
    83, 95, 96, 127, 128, 129, 130, 131, 132, 133, 135, 140,
    143, 144, 147, 148, 159, 160, 165, 191, 224, 255, 256, 257,
    258, 259, 260, 261, 263, 264, 267, 268, 271, 272, 275, 276,
    287, 288, 293, 319, 352, 383, 384, 387, 396, 511, 512, 513,
    514, 515, 516, 517, 519, 524, 527, 528, 531, 532, 543, 544,
    549, 563, 575, 608, 639, 640, 660, 899, 1023,
])
```
