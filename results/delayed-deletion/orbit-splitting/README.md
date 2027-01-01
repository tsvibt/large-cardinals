> **Provenance.** Imported 2026-12-31. Source: branch cardinals/orbit-splitting-proposal, commit e9e7e92675cd, path jobs/2026-12-25-cardinals-orbit-splitting/README.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: 20 links remapped; the closing paragraph restated as an open next step. Not peer reviewed.

# Can forced orbit splits recover unbounded Laver periods?

**Research proposal · Large cardinals and finite principles**  
**First problem** — Given four surviving passes, must the final interval contain three disjoint intervals witnessed from the same earlier critical point?

Two overlapping paths on a delayed-deletion board force an intermediate point that two different masks must use in complementary ways. That is enough to split one interval in two. The question is how much of the structure of a Laver table can be recovered by repeatedly forcing shared points, even though the board is free to answer different challenges independently.

The investigation has two tests of success. The first is a new finite lemma that can be used again on a later part of an orbit. The second is a comparison with the actual periods of the classical tables, strong enough to prove $\mathrm{DD}\Rightarrow\mathrm{LT}$ over Peano arithmetic (PA). A useful negative result would identify a precise limit of the splitting method. The reversal remains open.

**What this proposal adds.** Section 2 recovers the split from the earlier $P$ investigation. Section 3 gives a further argument that turns $m$ earlier links into at least $2^m$ later ones, and shows how to feed the output into the next window. Section 4 proves a limit on a natural way of seeking a third link. Sections 5–6 turn these observations into an experimental and proof program. The new arguments are research deductions for review. No priority claim is intended.

## 1. The problem and the standard of proof

A width-$s$ mask keeps a subset of the positions $0,\ldots,s-1$ in increasing order. Its function $f$ lists the kept positions starting at index zero, takes the value $s$ after the list ends, and fixes $s$. Call points below $s$ visible. Let $\delta(f)$ be the first input moved, defaulting to $s$. Use composition with the right factor applied first.

A finite board is complete when, for every ordered pair $f,g$ on it, there is an answer $h$ on it satisfying

$$
hf=fg,\qquad \delta(h)=f(\delta(g)).
\tag{1}
$$

Write $f\triangleright g$ for **one chosen answer**. Reusing its name means reusing that same answer. Two separate choices need have no compatibility beyond (1).

**Delayed deletion (DD)** asks for every $k$ for a complete board and a starter $j$ with $\delta(j)=0$ and $j^k(0)<s$. This is exactly [the earlier principle $P$](../commuting-squares/finite-squares.md#L9). A map moving zero moves every visible input strictly upwards, so survival gives the strict orbit required there. The [mask formulation](../statement/delayed-deletion.md#L11) also explains the order of composition.

**LT** says the first-row periods $p_s$ of the classical Laver tables of size $2^s$ are unbounded. The tables have cyclic successor $x*1=x+1$ and left distributivity. At level $s$, write

$$
J_s(t)=v_s(1*_s 2^t),\qquad
\ell_s=\max\{i:J_s^i(0)<s\},
$$

with $v_s$ the two-adic valuation capped at $s$, including $v_s(0)=s$. The row actions obey (1). Their visible outputs record period doublings. Thus $\mathrm{LT}\Rightarrow\mathrm{DD}$, and $\ell_s\ge k$ implies $p_s\ge 2^k$. See [the forward construction](../statement/delayed-deletion.md#L38) and [Hu, §§3–4](https://hexagonmath.org/pdf/2612.03816v1#page=7).

**Sharp conjecture.** Every starter surviving $k$ passes at width $s$ satisfies $k\le\ell_s$. Equivalently, at each pass count the least possible DD width equals the least successful classical level, whenever either exists.

**Sufficient target.** Find PA-provably total functions $F(k,s)$ and $b(k)$ with $b$ provably unbounded in PA, and prove in PA that

$$
\text{a width-}s\text{ starter survives }k\text{ passes}
\quad\Longrightarrow\quad p_{F(k,s)}\ge 2^{b(k)}.
\tag{2}
$$

The sharp conjecture would suffice. So would a comparison that spends extra passes or changes width. For (2), given a desired exponent choose a sufficiently productive $k$ and use DD once. A search for $F$ that waits for the desired period to appear would be circular.

## 2. The original split, with the shared point exposed

A path $a\to b\to c\to d$ means **one mask** with first move $a$ and the three displayed values. A line based at $a$ from $x$ to $y$ of length $m$ consists of

$$
x=x_0<x_1<\cdots<x_m=y,\qquad
a\to x_i\to x_{i+1}\quad(0\le i<m).
$$

Witnesses may differ from link to link. Transporting a path through $f$ means applying $f$ to its points and taking an answer in (1) with $f$ on the left. This works whenever the final image is visible. It also transports whole lines, with a separate answer for each link.

Suppose $j$ witnesses $a\to b\to c\to d$ and $r$ witnesses $b\to c\to d\to e$. Four passes of one starter suffice, since $r=j\triangleright j$ then supplies the second path. The proof only uses the overlap.

| Chosen mask | Forced data | Reason |
| --- | --- | --- |
| $g=r\triangleright j$ | $a\to c\to d\to e$ | Transport the first path, using $r(a)=a$. |
| $q=g\triangleright j$ | $c\to v\to d\to e$ | Name $v=g(b)$, so $c<v<d$. |
| $R=q\triangleright g$ | $R(a)=v,\ R(b)=d,\ R(v)=e$ | Evaluate the square at $a,b,c$. The first two inputs are fixed by $q$. |

Now name **$w=R(c)$**. Strict increase gives $d<w<e$. Nothing so far prescribes the numerical value of $w$. Its usefulness comes from keeping $R$ fixed when asking the next two questions.

| Mask | First move | Image of $v$ | Image of $d$ |
| --- | --- | --- | --- |
| $K=R\triangleright j$ | $v$ | $d$ | $w$ |
| $M=R\triangleright g$ | $v$ | $w$ | $e$ |

Both fix $c$. Transport the initial part $c\to v\to d$ of $q$ through each. The result is

$$
\boxed{c\to d\to w,\qquad c\to w\to e.}
\tag{3}
$$

These are two links with a common base. Combining them into a single longer orbit would be an error. In fact $H=K\triangleright q$ satisfies $H(w)=K(e)>e$, possibly the marker. See [Orbit split, §2](../commuting-squares/orbit-split.md#L34) and the [symbolic checker](../commuting-squares/orbit_split.py).

### Why the number of links matters

If there are $l$ successive $c$-links from $d$ to $e$, each witness copies the accumulated paths with prefix $(a,b)$, beginning with $a\to b\to c\to d$. This gives $2^l$ links with that prefix from $c$ to $e$. Define $C(0)=0$ and $C(t+1)=C(t)+2^{C(t)}$.

Each next path $a\to b\to x\to y$ converts the $C(t)$ already accumulated $b$-links ending at $x$ into $2^{C(t)}$ additional $b$-links inside $[x,y]$. First use the old $b$-links to double the initial $a$-link from $b$ to $c$, then transport the resulting line through the new path. Finally, copying once more gives $2^{C(2^l)}$ links based at $a$. Each at least doubles the distance from $a$. Hence

$$
e-a\ \ge\ (b-a)\, 2^{\,2^{C(2^l)}}.
\tag{4}
$$

The same bound works with ordered disjoint interiors and gaps, by copying only what has already been reached. See [the exact count](../commuting-squares/orbit-split.md#L81) and [the version with gaps](../laver-reversal-attempts/dd-trimming.md#L144).

For $l=2$, $C(4)=2059$, so a four-pass board has width at least $1+2^{2^{2059}}$. A third link would replace $C(4)$ by $C(8)$. The research value of such a link depends on whether the method generalizes. Every one of these fixed estimates is compatible with PA.

## 3. A reusable consequence — copying a whole earlier line

**Proposed lemma.** In the setting of §2, suppose there is an $a$-based line of length $m$ from $b$ to $c$. Then there is a $c$-based line of length $2^m$ from $d$ to $e$. More generally, if the chosen $v$ also admits a $c$-based line of length $n$ from $v$ to $d$, the conclusion is $n2^m$ links. The path for $q$ always supplies $n=1$.

**Proof.** Keep the same $R,v,w,M$ as above.

1. Transport the $a$-based line through $R$. Its base becomes $v=R(a)$, and its endpoints become $d=R(b)$ and $w=R(c)$. This gives $m$ successive $v$-links from $d$ to $w$.
2. Start with the given $n$ links based at $c$ from $v$ to $d$. For each successive $v$-link $v\to x_i\to x_{i+1}$, the accumulated line presently runs from $v$ to $x_i$. The witness for this $v$-link fixes $c$ and maps that whole line onto a copy from $x_i$ to $x_{i+1}$. Append the copy. All images are visible because the largest is $x_{i+1}\le w$. After $m$ doublings the line from $v$ to $w$ has $n2^m$ links.
3. Discard the original $n$ links from $v$ to $d$. This leaves $n(2^m-1)$ links from $d$ to $w$. Transport those **original** $n$ links through $M$, which fixes $c$ and sends $(v,d)$ to $(w,e)$. Append them at the right. This restores exactly $n2^m$ links, now from $d$ to $e$. $\square$

The role of the second transport in (3) is now clearer. It lets the proof move the original block from the left end to the right and retain the full count. No calculation of $M(w)$ is needed.

**Six-pass check.** Write $u_i=j^i(0)$ for $0\le i\le6$. The first window $u_0,\ldots,u_4$ gives two $u_2$-links from $u_3$ to $u_4$. These are precisely the input line required by the second window $u_2,\ldots,u_6$. The lemma gives **four $u_4$-links from $u_5$ to $u_6$**. Tail paths exist by repeated self-transport. In general the number of links guaranteed on the last interval of a $2t+2$-pass orbit, based at $u_{2t}$, is at least $L_t$, where

$$
L_0=1,\qquad L_{t+1}=2^{L_t}.
$$

This is a statement about the **location and base** of the links. It does not claim a better overall growth rate than every previous counting argument. The output fits the input of another split, which is why its location matters.

**Control.** This proof also works for the [three-rank variant](../statement/delayed-deletion.md#L222) in which each answer need only satisfy the square at up to three specified inputs, with the first-move law unchanged. To obtain $r$ from $j$ request $a,b,c$. For $g,q,R$ request $a,b,c$ each time. For $M$ request $a,b$. A line link needs two ranks. For a later window use the original starter to shift the required three edges one position at a time as in the linked note. In particular the four-pass estimate itself uses very little simultaneous agreement. A future proof should record the first step where it needs more.

## 4. The first open test — a third interval in the tight case

Start with the hard local geometry $d-a=4$. Necessarily $(a,b,c,v,d)=(a,a+1,a+2,a+3,a+4)$. Both input intervals in §3 have room for just one link. In this section set $j_1=j$ and choose $j_{i+1}=j_i\triangleright j$ throughout. Use $j_2=r,j_3=g,j_4=q$. Extra length must come from another feature of the board.

**Problem A.** For every complete board with a starter orbit $0,1,2,4,e$ below saturation, must there be three masks witnessing

$$
2\to x_i\to y_i\quad (i=1,2,3),\qquad
4\le x_1<y_1\le x_2<y_2\le x_3<y_3\le e?
\tag{5}
$$

Start with disjoint interiors. After proving (5), ask for abutting intervals covering $[4,e]$. That stronger conclusion feeds directly into §3. Test separately whether the proof works for two overlapping paths and for nonconsecutive initial positions. A result restricted to $0,1,2,4$ cannot by itself improve the universal four-pass bound.

### A class of searches that cannot succeed

Consider trying more maps $D=R\triangleright A$ with the **same** $R$, and transporting $q$ through $D$ when $D$ fixes $c$. The two endpoints are forced.

$$
(D(v),D(d))=(R(A(a)),R(A(b))).
$$

To lie inside $[d,e]=[R(b),R(v)]$ with positive length requires $b\le A(a)<A(b)\le v$. This follows from strict increase on the visible part. Disjoint interiors after applying $R$ require disjoint interiors beforehand. Thus there are at most $v-b$ such intervals. In the tight case this is **two**, already attained by $K$ and $M$.

This rules out every one-step construction of this specific form, including attempts that search over arbitrarily complicated $A$. It leaves open other maps fixing $c$, different shared masks, different source paths, and successive transports. The bound relies on the full square at $a,b$.

### Where to search first

1. **Use the later DD calculation.** In [Trimming, §5](../laver-reversal-attempts/dd-trimming.md#L144), rename its endpoint $S$ to $e$, its $t$ to our $v=3$, and its $R$ to our $d=4$. Its $j_8$ supplies an additional candidate interval when applied to the path $2\to3\to4$. Its endpoints are $j_8(3),j_8(4)$. In that note’s notation these are $v,T$, distinct from this proposal's $v,w$. Derive their order relative to $w$ using one common choice for $j_1,\ldots,j_4$. A single extra interval overlapping the old two need not yield a third. Look for another compatible cut or an interval wholly inside one old piece **with a complementary remainder**.
2. **Distinguish the successful case from the obstruction.** The same note obtains eight intervals if $j_{10}(4)\le e$. Work first under $j_{10}(4)>e$, including saturation. In that case the note's final inequalities force $j(3)>j_7(1)$. Ask whether this reversed inequality makes another transport possible. Never infer visibility of a value merely because its input is visible.
3. **Change the shared mask.** Build a second pair of links cut at $w'\ne w$. Two decompositions alone still give at most two disjoint links. If $w<w'$, the missing witness is $c\to w\to w'$ or a positive-length interval inside $[w,w']$. Search specifically for a mask fixing $c$ that sends $(v,d)$ inside that gap. The reversed order is symmetric. This gives a short, checkable sufficient condition.

## 5. How to test a claim without constructing an enormous board

Use [orbit_split.py](../commuting-squares/orbit_split.py) as the starting certificate. Its partial maps record named points, first moves and selected values. Generalize the proof search, keeping certificate verification simple.

| Stage | Output required | Error to avoid |
| --- | --- | --- |
| Replay | Derive (3) and record the exact inputs used in each square. | Replacing an old choice by another answer with the same operands. |
| Search | Start with the seven masks $j,r,g,q,R,K,M$ and the successive $j_i$ above. Branch on comparisons of unknown values, including equality and saturation. | Assuming distinct names imply distinct points, or assuming an unknown image stays visible. |
| Check intervals | Collect every witnessed $c$-interval in $[d,e]$. Sort by right endpoint and greedily take the next interval whose left endpoint is at least the previous end. | Counting overlapping intervals as independent doublings. |
| Certify | Give a finite derivation for every consistent branch, with only order, fixation, (1), and proved copying lemmas as rules. | Treating failure at a fixed term depth as a counterexample to DD. |

The interval selection step is exact for a fixed total order of the named endpoints. Replacing the first interval of an optimal collection with the earliest finishing interval leaves room for all subsequent ones. With only a partial order, split cases or use comparisons already proved. A solver may suggest which facts to prove. Each answer claimed as forced must follow for all permitted choices, or the proof must explicitly justify why a favorable choice is available.

**First deliverable.** A short proof of (5), or a precise description of a restricted family of expressions in which (5) is impossible. A finite diagram consistent with the local checks may still fail to extend to a complete board. To refute (5) itself requires an actual complete counterexample or a mathematical construction of one.

**Second deliverable.** Express the successful construction as an implication between diagrams with named bases and endpoint constraints. Prove that its hypotheses recur in a longer orbit, with an explicit count of the extra passes spent. Replay it on two consecutive windows. Test whether three-rank DD still suffices.

## 6. How this could reach LT, and when to change course

The four-pass comparison provides a diagnostic. At levels $s\ge5$ the classical starter begins $0\to1\to2\to4$. Its next value is visible exactly when $p_s\ge32$, since the row period is a power of two and $J_s(4)$ tests column 16. Thus the sharp four-pass question is already whether a width-$s$ DD witness forces **an actual period of at least 32 at level $s$**. A large explicit lower bound on $s$ supplies no such inference on its own. See [Hu, §3.1](https://hexagonmath.org/pdf/2612.03816v1#page=7) and [the period-32 question](https://mathoverflow.net/questions/518290/does-any-classical-laver-table-have-first-row-period-32).

**The next comparison to attempt.** Work backwards from the assumption $p_s<2^r$. Seek a finite obstruction to long DD orbits indexed by the successive projections of the classical first row. At each projection, record which marked intervals can be copied while keeping a specified prefix fixed. Try to prove that a split forces the consumption of a distinct available position in the classical record, or a descent in a finite order computable from the classical table. Start with $r=5$. Identify exactly what property of the classical table rules out the DD diagram. The desired conclusion is a bound on passes uniform in $s$ for each $r$, with PA-provably available bounds. This would give LT by contrapositive. This comparison is conjectural.

Three constraints keep this test meaningful.

- [Pointwise domination already fails at width eight](../commuting-squares/orbit-split.md#L138). A proof can compare marked orbits or ordered intervals. It cannot presume domination at arbitrary inputs.
- [Enlargement](../laver-reversal-attempts/dd-enlargement-counterexample.md) and [the successor obstruction](../laver-reversal-attempts/dd-successor.md#L116) show the cost of demanding a coherent global operation on visible masks. Keep DD unchanged. Use extra names or auxiliary structures only when derived in the proof.
- The [stopping-time warning](../laver-reversal-attempts/DD-research-handoff.md) explains how a proposed comparison can simply restate the desired conclusion. Specify a local property checkable without first knowing when either orbit stops.

**Decision rule.** If the only improvement is a larger PA-provably total numerical recurrence, record the finite theorem and stop optimizing constants. If splitting supplies a stable comparison between different choices, test it against [paired transports, §§3–4](../laver-reversal-attempts/DD-paired-transports.md#L106). There the unresolved step concerns histories with different leading factors. A common numerical cut alone does not compare their actions on all later labels. Require an explicit bridge to condition (12) before treating it as progress on that route.

## Reading order and provenance

1. [Orbit split](../commuting-squares/orbit-split.md) and [its checker](../commuting-squares/orbit_split.py) contain the original local calculation, the higher recurrence and the width-eight obstruction.
2. [Trimming, §5](../laver-reversal-attempts/dd-trimming.md#L144) and [Delayed deletion, §§4–7](../statement/delayed-deletion.md#L87) supply the later interval arguments, copying rules, and weakened tests. The [integrated research guide](../../program/early-guides/cardinals-summary.md) places both approaches in the broader project.
3. [Dougherty, *Critical points in an algebra of elementary embeddings*, §2, Lemmas 2–6](https://arxiv.org/pdf/math/9205202#page=4) gives the copying and counting methods behind the calculation. [Qi, *Notes on Laver Tables*, §3](https://arxiv.org/pdf/2501.06733) develops a richer pattern analysis. For each proposed transfer, isolate the uses of actual application, agreement or left distributivity. Equation (1) alone is the standard here.

**Open next step.** In the tight case of (5), choose $j_2,j_3,j_4$ to be $r,g,q$ from §2. Keep $R=q\triangleright g$ distinct from $j_5=q\triangleright j$. Assume $j_{10}(4)>e$. Compare the interval $[j_8(3),j_8(4)]$ with the shared cut $R(2)$. Try to fill one remaining gap by a transport outside the one-step family excluded in §4. Give the shortest derivation found or identify the first comparison the current rules fail to force.
