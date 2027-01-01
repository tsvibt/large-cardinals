> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/diagonal-deadlines.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What the public deadlines erase

Large cardinals research · 26 December 2026 · Proof draft

**Main result.** There is a class of boards with the original finite test for which $N=\max(k,257)+256$ always suffices by elementary finite reasoning. Its displays consist of stopping times or lists with long paths on both sides. Its infinite version, requiring a determined coloring tested only on countable compact families compatible with one strategy of their color, is still equiconsistent over ZFC with a Woodin cardinal for arithmetic presentations.

This identifies a gap in using the infinite calibration as evidence for the numerical lower bound. One can preserve every comparison of whole trees, even on arbitrary input lists, while making the finite tests easy. The construction below gives an explicit transformation and proves why it works. The general numerical principle $P$ remains open here.

The argument has a second application. For lists of paths of length at most two in the specific stopping-time form of §3, the corresponding infinite assertion for arbitrary real presentations is equivalent to analytic determinacy. The same elementary numerical upper bound applies. Separately, §7 proves the original numerical test from one measurable cardinal whenever the number of large branching nodes along a path is uniformly bounded for each fixed $k$.

## 1. The finite rule

Fix $2\le k<N$. Digits are $0,\ldots,N$. A word has $N$ digits indexed from 0. A tree is a prefix-closed set of digit strings of length at most $N$, containing the empty string. Write
$$
 |s|_*=\max(\{|s|\}\cup\{s_j:j<|s|\}).
$$
Thus a test through $m$ sees source nodes of length at most $m$ with labels at most $m$. Target labels may be larger.

**Public game.** Blue and Red alternate bits, Blue first, for $4N^2$ pairs of bits. A rule assigns to each completed play $x$ two lists of trees, written $T_i(x,u)$ with side $i=0,1$ and word $u$. For a nonempty node $s$ put $d=|s|_*$, $b=\max(d,|u{\upharpoonright}d|_*)$. Membership of $s$ may use only the first $d$ digits of $u$ and the first $4b^2$ bit pairs of $x$. The square gives room to write a finite array of bits. The timing convention ensures boards at different sizes restrict to one another. No effectiveness condition is imposed on an individual finite table.

**Reply.** At play $x$ on side $i$, the input word $w$ names the opposing tree. A proposed reply $R=(u,f)$ consists of a word and a digit $f(s)$ for every nonempty node address, whether used or unused. Write
$$
 f^*(s)=(f(s{\upharpoonright}1),\ldots,f(s{\upharpoonright}|s|)).
$$
A reply passes through $m$ if
$$
 s\in T_i(x,u),\quad |s|_*\le m
 \quad\Longrightarrow\quad f^*(s)\in T_{1-i}(x,w).
$$
All tests below use the same side. When transmitting $R$, interleave $u$ with the values of $f$, taking the first $N$ digits. List nonempty addresses in increasing order of $|s|_*$, then length, then lexicographically. The resulting word is denoted $[R]$. In particular its first digit is $u_0$. The first $m$ digits use only addresses of size at most $m$.

**Test a set $K$ of public outcomes.** Use the following order of choices. Plays can repeat.

1. The challenger names $x_0,\ldots,x_{N-1},x$ in $K$. The defender proposes replies $R_j=(u_j,f_j)$ on the $x_j$, all to the zero word, with $u_j(0)<N$.
2. The challenger picks any word $w$ with $w_j\le u_j(0)+1$. The defender proposes a reply $R$ at $x$ to $w$.
3. The challenger picks $y\in K$. The defender picks $k\le m\le N$ and a final reply $(v,g)$ at $y$ to $[R]$. Require $v_0<m$ and $g((0))<m$. Here $(0)$ is the one-letter address. An unused map entry can be set to zero. The first $m$ replies $R_0,\ldots,R_{m-1}$, the middle reply $R$, and the final reply must all pass through $m$.

Only the final reply has the two strict $m$ bounds. Proposals on earlier plays are fixed before the later challenges. The first-stage $N$ bound leaves room for a successor digit. Empty $K$ passes vacuously.

Let $P(k,N)$ mean that for **every** such public rule there are a side $i$ and a public bit strategy for that side such that the set $K$ of all its possible plays passes the test. The candidate is
$$
\boxed{\displaystyle P:\quad \forall k\ge2\ \exists N>k\ P(k,N).}
$$
Everything inside is a finite search, primitive recursive in $k,N$. The family of ambient objects is elementary to construct. The quantifier over the public rule concerns continuous ways of presenting finite trees. There are no constraints that those trees be correct about a background theory.

Call an initial position a *feeder*, $x$ the *center*, and $y$ the *final position*. Write $K_\sigma$ for the set of plays consistent with a public strategy $\sigma$. A subset of a passing set passes, since every challenge on the subset is available on the larger set.

**Example at $k=2,N=4$.** At one display Blue has the root alone if $u_0=2$ and the path $(2,0)$ otherwise. Red always has the single edge 0. Blue has to start with 2. Blue can pass with $m=3$. Red can also pass on this display alone by starting with 0 on every preliminary and middle answer. The center then receives first digit at most 1, the last play receives first digit 0, and the map sends the 0 edge to 2. If another display supplies a compulsory first digit 1 on a Red feeder, the challenger can force input 2 at the center and the Red defense breaks.

## 2. One reference list is enough

For a tree $T$, let $T|m$ consist of the nodes of weight at most $m$, and let $h$ denote height in edges. In a finite comparison all visible source nodes can be sent level by level into one target path of sufficient length. If the path starts below $m$, this also satisfies the last map bound. An unused map entry can be zero.

Suppose an initial block of $p$ public bit pairs determines **which side** will be the reference at a play. There are at most $M=2^{2p}$ starting histories. More generally one can take $M$ to be the number of leaves of a public prefix tree at which this choice has been made. Put
$$
 m_* = \max(k,M+1),\qquad L=m_*+M,\qquad m_j=L-j\quad(0\le j\le M).
$$
Assume $N\ge L$. At each individual completed play $x$, write $T$ for the reference list and $S$ for the other. Suppose there is an integer $0\le r\le L$ such that

1. $h(T(0)|L)\le r$, where the argument 0 is the all-zero word.
2. For every $w$ with $w_0\le M+1$, the tree $T(w)$ contains a path of length $r$ whose first edge has label below $m_*$, with no label requirement when $r=0$.

Only the side must be known early. The number $r$, the paths and the rest of the trees may depend on the entire play, subject to the original timing rule.

**Theorem.** Every such board has a passing strategy. It can use the same cut for every final challenge.

### 2.1 Private sets of positions

Define
$$
 d_x(u)=\min\big(\{e\le L:h(S(u)|e)>r\}\cup\{L+1\}\big).
$$
For each $j=0,\ldots,M$ put a play in the following sets, assigned to the actual public colors at that play.

* The side with list $S$ gets it if some $u_0\le j$ starts a word $u$ with $d_x(u)>m_j$.
* The side with list $T$ gets it if every word with first digit at most $j+1$ satisfies $d_x(u)<m_j$.

Call the resulting two sets $G_B(j)$ and $G_R(j)$. At a fixed $j$ they may leave some plays uncovered.

**Claim.** Each set passes for its assigned side with cut $m_j$, even when the reference side varies among the plays in that set.

On an $S$ play use the stated witness as the answer word, choosing any one if there are several. Its visible height is at most $r$, so it maps into any target in item 2 above. On a $T$ play use the zero word as the answer word. Its visible height is at most $r$ and the target at every relevant input has a path of length greater than $r$ already visible by $m_j-1$. In either case we can start the answer word at or below $j$ and choose the image of the 0 edge below $m_j$. The first digit of a challenge is at most $j+1$ because feeder zero has first digit at most $j$. The first digit of the final packet is at most $j$ because it is the first digit of the middle answer. Finally $j<m_j\le N$. This verifies all three stages with their actual order of choices. Other packet digits do not affect the proof.

The crucial point is how the sets at different indices cover one another. For $j<l$ every play satisfies
$$
 \text{the reference side gets the play at }j
 \quad\text{or}\quad
 \text{the other side gets the play at }l .
$$
Indeed, failure of the first gives $u_0\le j+1\le l$ with $d_x(u)\ge m_j>m_l$. This strict step is why the two parameters move in opposite directions.

### 2.2 The deadline argument

Suppose no strategy passes. For each $j$ Blue cannot force the play into $G_B(j)$, so by backward induction Red has a strategy $\tau_j$ avoiding it. Likewise Blue has a strategy $\sigma_j$ avoiding $G_R(j)$. Write $x_{ab}$ for the joint play of $\sigma_a$ and $\tau_b$.

There are $M+1$ diagonal plays $x_{jj}$ and at most $M$ possible early histories. Two, at $j<l$, have the same history. Both crossed plays $x_{jl}$ and $x_{lj}$ have that history too, since before the first difference the individual prescriptions agree.

If Red is the reference on this history, $x_{jl}$ avoids Red's set at $j$ and Blue's at $l$, contradicting the disjunction. If Blue is the reference, use $x_{lj}$. This proves the theorem.

In the communication language of §5 of `diagonal-restart.md`, the two private indices must be compared before the reference side is announced. No distributional assumption or restriction on subsequent communication is needed. Equivalently, within any one starting history the other side's ability to force its set increases with $j$, and a failure at $j+1$ lets the reference force its own set at $j$. So that history can spoil at most one index. This gives an alternative direct algorithm by backward induction. The finite proof uses only elementary bounds on the truth tables, strategies and inductions.

## 3. An explicit class and its stopping-time subclass

For a particularly simple, restriction-compatible class allow either of the following displays at every outcome.

* **Stopping.** One side always has the single edge 0. The other side has either just the root, or exactly the path $(l,0)$ for some $l\ge2$, depending on its word. Its first label is the time of a stop. The public rule must still respect the timing requirement, so deciding to stop at $l$ can use only the first $l$ word digits. No stop gives the bare root.
* **Long paths on both sides.** For every word both trees have a path of length $N$ starting with 0. When considering all restrictions of a single infinite board, require that through each size $n\ge2$ there is such a path of length $n$ using labels at most $n$. The path may change with $n$.

At the all-zero word the presence of the 0 edge on each side is known after **four pairs**. If only one side has it, that is the reference, with $r=1$. If both have it choose either side, with $r=L$. Thus $M=256$ works. The class has the elementary bound
$$
 N\ge \max(k,257)+256 .
$$
For this numerical result alone, the long paths need only have length $L$, and their labels after the first may be arbitrarily large within the size-$N$ alphabet. The full-height version makes the class especially simple to state.

### 3.1 Nontriviality at small sizes

For every $2\le k<N\le128$ there is already a counterboard in the stopping subclass. Give the owner of an endpoint with digit $n$ the bare root at first digit $n$ and the path $(k,0)$ otherwise. The other side has the edge 0. Denote the endpoints by $B_n$ and $R_n$ for $0\le n\le N$.

Any Blue-passing set is contained in
$$
 C_b=\{B_n:n\le b\}\cup\{R_n:n>b+1\}
$$
for some $0\le b<N$. Use its largest owned digit, or 0 if absent. Owning $N$ defeats the final bound. Any opposing digit at most $b+1$ can be challenged using the largest owned digit at feeder zero, with digits 0 and 1 always available. The analogous Red sets are $R_r^*=\{R_n:n\le r\}\cup\{B_n:n>r+1\}$. Conversely each of these sets passes by using the required owner digits and zero elsewhere, with $m=N$.

Use the four-pair protocol from §5 of `diagonal-restart.md` with Alice holding $r$ and Bob holding $b$. In the first three pairs Alice sends $H=\lfloor r/16\rfloor$ and Bob sends $j=\lfloor(b\bmod16)/2\rfloor$. Alice's last bit is $p=[r\bmod16\ge2j+1]$. Bob sends Blue if $\lfloor b/16\rfloor<H$ or if the high parts agree and $p=1$. Otherwise he sends Red. Decode the endpoint as follows.

| Color sent | $p$ | Digit |
| --- | --- | --- |
| Blue | 1 | $16H+2j+2$ |
| Blue | 0 | $16H$ |
| Red | 0 | $16H+2j+1$ |
| Red | 1 | $16(H+1)$ |

A Blue result has $b<n\le r+1$ and a Red result has $r<n\le b+1$, so the endpoint is outside both private sets. Delete transcript children compatible with no input pair and fill the missing child with a copy of its sibling. This preserves the depth. Against a supposedly successful Blue strategy with range in $C_b$, Red uses Bob's prescription for this $b$. Red's input stays possible since only the other coordinate is restricted at a Blue move. Thus the result lies outside $C_b$. Similarly use Alice against Red. The board is legal because the entire answer is known by pair four. In particular the least universal size at $k=2$ for this subclass lies between 129 and 513 inclusive.

### 3.2 Even simpler boundaries

**Height one.** If all trees have height at most one, with arbitrary branching, the original rule holds at every $N>k$. At each outcome choose a side by the first applicable test.

1. Its tree at the zero word is empty above the root.
2. It has such an empty tree at a word starting with 0 or 1.
3. It has a word starting with 0 or 1 whose tree omits the edge 0.
4. Either side.

Use input word zero as the proposed feeder word on the chosen side. This works by case 1 or because neither zero tree is empty. The first digit of the challenge is now at most 1. At the center and last play use the chosen witness in cases 1–3 and zero in case 4. In case 3 all relevant targets are nonempty and the 0 map entry is unused. In case 4 every relevant target contains the edge 0. Thus every monochromatic set passes at $m=N$. Ordinary backward induction supplies a strategy.

**Two adjacent cuts.** For any fixed pair of words, take $m$ strictly above their first digits, with $m+1\le N$. One of the two directions of comparison has a valid capped final answer at $m$ or $m+1$, using those words. Trim both trees to weight $m+1$. If the height of one source through $m$ exceeds the entire trimmed height of the other, the reverse map works at $m+1$ into a path visible by $m$. Otherwise both uncapped maps at $m$ are possible. Compare the heights through $m$ of the two branches starting with 0, assigning height 0 to absence. Map the smaller into the larger and all its sibling branches into an arbitrary sufficiently tall target path. This works at $m$ with the required map bound. This local result does not synchronize different plays or allow the side to vary after the public strategy has been chosen.

## 4. Preserving comparisons while changing the finite game

A root-preserving map sending each child to a child exists between finite trees precisely in order of height. For countably branching trees replace height by ordinal rank, assigning $\infty$ to trees with infinite branches. A map into a well-founded tree implies the rank inequality by induction. Conversely choose suitable target children recursively using the rank inequality. A target with a branch can receive everything along that branch.

### 4.1 A finite transformation retaining every whole-tree comparison

Start with any board of size $n$ and any fixed $k$. Use $L=\max(k,257)+256$ and new size $N=n+L+1$. Replace a tree $U$ by the following tree.

* Start at a fresh root with a path of length $L$ labelled entirely by zeros.
* Attach a copy of $U$ under the edge 1, increasing each old edge label by 1. At **every** node of the copy, including its root, add a private all-zero path of length $L$.

The new height is exactly $L+1+h(U)$. Thus this transformation preserves and reflects every comparison of original trees, including comparisons across the two lists. For the new word $u$ read the original word as $w_j=\min(n,\max(0,u_j-1))$ for $j<n$. This is onto. Read the old public play after one extra pair and ignore unused moves. The weight of a copied old address increases by at least one. If the old allowed stage is governed by a positive input digit, that digit also had to be increased by at least one. Thus every old observation fits after the extra pair. Deciding membership on a private tail needs only the earlier node. The construction is legal.

Now both sides always have a path of length $L$ starting with 0. Either player can simply use zero words and map all inspected levels onto that path at cut $k$. This example uses the relaxed length-$L$ hypothesis of §3. It shows directly why a reduction that preserves comparison of entire trees need not preserve failure of the finite test.

### 4.2 One infinite transformation, valid at all restriction sizes

Let $Q$ consist of the edge 0 and, for every $l\ge2$, the path
$$
 (0,l,\underbrace{0,\ldots,0}_{l-2}).
$$
Through every weight $n\ge1$ its height is $n$, yet it has no infinite branch. After the first edge, a particular choice of $l$ bounds all further progress. Its root rank is $\gamma=\omega+1$.

For a tree $U$ form $F(U)$ by increasing all its labels by one and attaching $Q$ at **every original node**, using 0 for the first edge of the attachment. Put a fresh root over $F(U)$ with edge 1 and give that root its own copy of $Q$. Call the result $J(U)$. The new paths are disjoint from the shifted original children. A branch exists exactly when there was an original branch. For a well-founded $U$, induction gives
$$
 \operatorname{rk}(F(U))=\gamma+\operatorname{rk}(U),
 \qquad \operatorname{rk}(J(U))=(\gamma+\operatorname{rk}(U))+1 .
$$
At a node take the maximum of $\gamma$ and the supremum of the successor ranks of the shifted children. The order of addition matters. Left addition by a fixed ordinal is strictly increasing in the right argument and continuous at limits. This again preserves and reflects every comparison.

Use $w_j=\max(0,u_j-1)$ without the finite bound. The same timing argument works. In particular, one can take **an arbitrary original game** as the part after the opening pair 00, with every tree replaced by $J(U)$. These main plays satisfy the long-path requirement at every finite restriction. The ordinal information is intact even though any single finite height test of the two lists has a trivial answer.

## 5. The infinite comparison on the same class

Fix $k=2$ here. On the infinite board the game has infinitely many pairs, the words are in $\omega^\omega$, the feeder list is infinite, and the chosen cut is finite. Remove the $N$ caps. Keep the two strict terminal bounds. A side is **honest** at $x$ if for every opposing word there is an answer that maps the entire source into the target. At least one side is honest by comparison of the minimum ranks of the lists. Every family honest for a side passes for that side, by using genuine answers and finally taking $m$ large enough for the two strict bounds.

A family of plays is compatible with a side if it is contained in the range of one public strategy of that side. Equivalently each pair of distinct plays first differs at an opponent move. This ensures consistent prescriptions at every common history.

The infinite assertion asks for a coloring of all public plays such that

* every countable compact monochromatic family compatible with its color passes for that side, and
* the public game of playing for one's assigned color is determined.

This is the comparison assertion from `diagonal-stages.md`. It is stronger than asking for just one passing strategy. We now restrict the available displays as in §3.

### 5.1 Forcing honesty with only the stopping displays

The following is the routing argument from the previous research, with one crucial simplification. At a prefix check use **only the first failed test**. The entire auxiliary construction now uses at most one path of length two at any input.

Use the first bit pair for routing. On 00 play the main game. On 11 give any fixed stopping display. If one player chooses 1 and the other chooses 0, call the latter $i$. In that region let $i$ choose at pair 2 between an exit and proceeding. The exit is a bare root for $i$ against the edge 0. At pair 3, $i$ chooses the ordinary or the four-choice route. At pair 4, on the ordinary route, the opponent selects one of the next two displays.

* $H^i_{j,n}$ gives $i$ a bare root when $u_0=n$, otherwise the path $(\max(2,j+1),0)$. Its opponent always gets the edge 0. The opponent codes $j$ in unary after pair 4 and then $i$ codes $n$ in unary. No end to the first code gives $H^i_\infty$, a permanent bare root against the edge. No end to the second means the exception never occurs.
* $E^i_s$ gives $i$ the single edge 0. At opposing word $z$, the other side receives $(l,0)$ at the **least** $l\ge2$ for which $z\upharpoonright l$ is not a prefix of $s$, or a bare root if there is none. The opponent proposes digits of $s$ in successive unary blocks $1^a0$, starting after pair 4. Side $i$ can veto a stop one pair later, discarding this and all subsequent blocks. An unfinished block is discarded.

On the four-choice route the bits at pair 4 specify an $H$ with $j=0$. Its owner is Blue on equal bits, Red otherwise. The owner writes $n$ in unary starting after pair 4. In every case the 0 edge is decided by pair 4. For $H$ at stage $b\ge2$, at most $4+b+(b+1)$ pairs are needed. For $E$ one needs at most $4+b(b+1)+1\le4b^2$ pairs to check blocks against the first $l\le b$ input digits bounded by $b$, including the possible veto. A proposed digit that would be too large is detectable without waiting for its eventual stop. Earlier comparisons only use smaller prefixes. Hence all these rules meet the deadlines.

**Auxiliary colors.** The exit forces color $i$ on singletons. In the four-choice region follow the cycle
$$
 00\longrightarrow10\longrightarrow11\longrightarrow01\longrightarrow00 .
$$
The next choice has the opposite owner and the first difference is at the present owner's move. Every finite $n$ is forced to have its owner's color by induction simultaneously over the four choices. At $n=0$ the zero challenge defeats the wrong side. For $n>0$, use the next choice at $n-1$ as feeder zero and the disputed play at the center. Clip the challenge digit to $\min(n,p_0+1)$ where $p_0$ was the offered first digit. Any success forces $p_0=n-1$, and the center's edge has nowhere to go. These two plays are compatible with the supposed wrong color.

For an ordinary $H^i_{j,n}$ use the four-choice route as the source of the opposite feeder instead, with first difference at $i$'s pair 3 bit. This forces color $i$ for all finite $n$, and $H^i_\infty$ is forced by the zero challenge. For an ordinary $E^i_s$ with finite $s$, a purported wrong color would allow a four-choice endpoint of that wrong color with digit $a=\max(2,|s|+1)$ as the final play. Its cut must be greater than $a$. At the center the two-edge source has first label at most $a$, so it cannot fit in one edge. This forces color $i$.

**Main colors.** Suppose a main play $x$ is assigned a side $i$ that has no genuine reply to $w$. Choose ordinary feeders $H^i_{j,\max(0,w_j-1)}$ and their limit $H^i_\infty$. After the feeders use $w'_j=\min(w_j,p_j+1)$. At any successful cut $m$ these words agree on the first $m$ coordinates because each feeder $j<m$ has its delayed edge visible.

Form a tree $S$ of prefixes of proposed transmitted middle replies. At length $l$ reject a prefix if a defect at $x$ against $w$ is detectable with source and image addresses both of weight at most $l$ and all required word and map entries decoded. All previous rejections persist. Every actual defect is eventually checked. Thus $S$ is well-founded.

Use the ordinary $E^i_s$ plays for $s\in S$ with their canonical proposals, the unary blocks of $s$ followed by ones. On the $E$ route let $i$ veto a proposed stop precisely when it would leave $S$. The canonical plays require no veto. They form a countable compact family. An infinite sequence of completed blocks in a limit would be a branch of $S$. A limit with finitely many blocks is again a canonical proposal in the family. Fix unused bits throughout. The feeders and their limit, this compact family and $x$ are compatible with a single strategy. The opponent chooses the departure from 00 and the ordinary type, and the owner can encode the feeder digit after learning $j$.

After the middle answer pick the longest prefix $s$ of its packet in $S$ and use $E^i_s$ last. The bound $g((0))<m$ forces $m>|s|$ since the first failure is later than the matched prefix. But a middle pass through $m$ implies the length-$m$ packet prefix is still in $S$. The image-weight bound in the check ensures only the first $m$ digits of $w$ matter, where they agree with $w'$. Contradiction. Thus all main plays receive honest colors.

### 5.2 Exact force of the infinite assertion

**Board-by-board reduction.** From any original infinite board $G$, build $G^*$ by using the $J$ transformation of §4.2 on the main part and the stopping displays of §5.1 elsewhere. Over ZFC,
$$
 \text{$G$ has a strategy honest on its entire range}
 \quad\Longleftrightarrow\quad
 \text{$G^*$ admits the determined coloring of §5}.
$$
For the forward direction choose main, play the original strategy on 00 and take the exit against a deviation. This strategy is honest throughout. Assign its color on the range and any honest color elsewhere. Conversely the exit property makes unilateral deviation against a main choice losing. A winning strategy for the coloring restricts to a winning strategy on 00. There the colors are honest, and the rank and word transformations reflect honesty back to $G$. This argument uses the actual clock and does not appeal to large cardinals.

**With both kinds of displays.** For arithmetic presentations the assertion for all such $G^*$ is equiconsistent over ZFC with a Woodin. For the lower bound apply the reduction to any lightface $\Delta^1_2$ game. Represent the payoff of each side by existence of a word whose section of a recursive tree is well-founded. This is the usual projection-of-coanalytic normal form. One uses the first $e$ parameter bits, choice digits and path labels at depth $e$. Exactly the winning side has a well-founded section, so only that side is honest. Thus the assertion yields lightface $\Delta^1_2$ determinacy. Integer moves are coded by unary blocks with dummy turns and loss for stalling, preserving the pointclass. [Koellner and Woodin, Theorem 6.1, p. 145](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=145) gives an inner model with a Woodin.

For the upper bound the argument works for all arithmetic boards. Collapse a Woodin $\delta$ by $\operatorname{Col}(\omega,\delta)$. The two disjoint sets of plays of dishonesty are lightface $\Sigma^1_2$. Represent them in the extension by projections of ground-model trees using the defeating word and a decreasing ordinal ranking of the search tree of replies, with ranks below ground-model $\delta^+$, now $\omega_1$. Apply [Neeman, Corollary 6.10 and the proof of Lemma 6.11](https://www.math.ucla.edu/~ineeman/detLR.pdf#page=55) to Red's failure. Either Red can avoid it in the extension, or Blue can force it in the ground model. In the latter case the same Blue strategy still avoids Blue's own failure in the extension. Otherwise the ground-model tree of plays following it with witnesses for Blue's failure has a branch in the extension, hence already in the ground model. Both witnesses would persist, violating disjointness. Choose the strategy's color throughout its range and arbitrary honest colors elsewhere. This proves the upper consistency implication in the collapse extension.

**Stopping displays alone.** For arbitrary real presentations the analogous assertion is equivalent over ZFC to analytic determinacy. On each of the finitely many pair-4 prefixes, the variable side is honest exactly when some word never stops, an analytic condition. Otherwise the fixed side alone is honest. Use analytic determinacy or its dual on that prefix and backward induction on the first four pairs. For the converse, place any analytic payoff in the main branch by coding a tree on public bits and witness digits. Give Blue a bare root along a branch and $(l,0)$ at the first failed prefix $l\ge2$, testing the first two prefixes together if needed. Red gets the single edge 0. The main play is honestly Blue exactly on the analytic set. Use §5.1 unchanged. This time 11 can also be any fixed stopping display. By the [Martin–Harrington theorem, stated as Theorem 6.11 in Marker's notes](https://homepages.math.uic.edu/~marker/math512/dst.pdf#page=56), analytic determinacy is equivalent to the existence of sharps for all reals. A measurable suffices for this infinite comparison.

The difference in presentation parameters matters. The Woodin comparison above quantifies over arithmetic boards. The analytic statement in the preceding paragraph quantifies over arbitrary real codes. Neither is a reversal from the finite assertion.

## 6. Testing the method on unrestricted boards

Here is a necessary condition for a bad board, followed by a family showing the condition can hold even where both sides pass. This gives a concrete diagnostic for the next attempt.

Let $M\ge1$, $m_*=\max(3,k,M+1)$, $L=m_*+M\le N$, and $m_j=L-j$ for $0\le j\le M+1$. For a play $x$ and side $i$ put
$$
 q_i(x,j)=\min\{ h(T_i(x,u)|m_j):u_0\le j,\ \text{all digits of }u\le L\}.
$$
These numbers decrease weakly in $j$. Define $C_i(j)$ by $q_i(x,j)\le q_{1-i}(x,j+1)$ for $j\le M$. This set passes for $i$ with cut $m_j$. Use a minimizing word, and map into a path of the target visible through $m_{j+1}=m_j-1$. Every feeder first digit is at most $j$, all middle challenge digits are at most $j+1$, and every digit of the packet can be kept at most $L$, setting unused entries to zero. The first packet digit is at most $j$. Hence the minimum on the right really bounds all targets encountered, including the last one.

If no strategy passes, backward induction again gives $\sigma_a$ avoiding $C_R(a)$ and $\tau_b$ avoiding $C_B(b)$. At their joint play $x_{ab}$ we have
$$
 q_R(x_{ab},a)>q_B(x_{ab},a+1),\qquad
 q_B(x_{ab},b)>q_R(x_{ab},b+1).
$$
When $a<b$, monotonicity gives a drop by at least **two** for Red between $a$ and $b+1$. For $x_{ba}$ the corresponding two-step drop is Blue's. If $M+1$ exceeds the number of early transcripts, both drops must be possible under one and the same early transcript. This is incompatible with some simple display classes. The following example shows why it is still too weak.

### 6.1 The hidden digit

Allow only paths of height at most two. Have Blue and Red each name an index $a,b\in\{0,\ldots,M\}$ during the block from pair $4(L-1)^2+1$ through $4L^2$. The block has ample room. Put $t=\min(a,b)+1$. For **every** word with $u_1\ne L$, give both sides $(2,0)$. For words with $u_1=L$ use these lists.

* When $a\le b$, Red gets $(2,0)$ for $u_0<t$ and the root alone for $u_0\ge t$. Blue gets the edge 2.
* When $a>b$, exchange the two roles.

This is legal. All nonempty addresses affected by the choice have weight at least two and the exceptional input digit allows public stage $L$. The resulting values of $q$ are constant 1 on one side and jump from 2 to 0 at index $t$ on the other. Both strict inequalities above now hold for **every** pair of announced indices, while all earlier public observations agree.

Nevertheless the entire range passes for both colors. Use the zero word everywhere, send the path $(2,0)$ identically to itself, and set the unused value $f((0))=0$. The center challenge has digits at most 1, and the second transmitted digit is zero, so none of the target inputs can trigger the exceptional case. The cut $k$ works.

Thus even a very strong pattern of changes in the heights of the available trees can be caused entirely by inputs outside the challenges the strategy actually allows. This example defeats the proposed proof by $q_i$ alone. It does not settle the general height-two problem.

## 7. A smaller upper bound for the original test with limited branching

There is a separate intermediate result for boards with both lists fully variable. Fix integers $b\ge0$ and $d\ge1$. Along every path allow at most $b$ nodes that have more than $d$ children in their tree. Count the root when appropriate. This restriction is inherited by truncations, and a violation on an infinite board has a finite witness. The numerical result below also allows fixed finite bounds $b(k),d(k)$ at each $k$, with no dependence on $N$.

**Theorem.** ZFC plus one measurable cardinal proves the numerical principle for this class. No additional bound on input coordinates, path length, or the total number of nodes with more than $d$ children is needed. In particular this covers arbitrary single paths and all fixed finite height bounds.

**Rank calculation.** Every well-founded tree satisfying the restriction has rank less than
$$
 \lambda=\omega\cdot (b+1).
$$
For $b=0$ this is König's lemma. For $b>0$ cut the tree at the first node with more than $d$ children along each path, retaining that node. The resulting well-founded finitely branching tree is finite. Under each cut node all child trees have rank below $\omega\cdot b$ by induction, so the node has rank at most $\omega\cdot b$. The finite tree above adds only finitely many successor steps. Branching off different parts of the tree need not be synchronized.

**Upper bound.** On an infinite board let $A_{i,\xi}$ for $\xi<\lambda$ consist of plays where some word on list $i$ has tree rank at most $\xi$. Each is analytic. Rank at most a fixed countable ordinal is Borel by induction on the ranks of the children, and the word is existential. Inspect these sets in order of $\xi$, Blue then Red at each level, assigning the first side with a hit. If there is no hit choose Red. This is an honest coloring. It suffices to determine this payoff.

For precision, take the complements of the accumulating unions of tests. They form a decreasing sequence of coanalytic sets, and the index of first exit determines the winner by parity. Inserting one initial dummy test if needed puts Blue on the odd indices. The order type remains $\lambda$, since $2\cdot\lambda=\lambda$ and $1+\lambda=\lambda$. The no-hit case has even default parity. The complementary payoff has the same construction with the opposite parity and an unconditional final test at $\lambda$ or $\lambda+1$ to set the default. Both codes can be extended by empty coanalytic sets to length $\omega^2+1$. Thus [Martin, *Determinacy of Infinitely Long Games*, Theorem 5.2.31, p. 252](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=252) applies using a single measurable cardinal. The strategy obtained is honest on its entire range.

To see the finite consequence, if there were bad boards at all sizes above one $k$, their restrictions would form a finitely branching tree with an infinite branch. A passing smaller strategy persists in a larger extension by ignoring new public moves, padding replies and retaining all inspected entries. The preliminary strict upper bound keeps the old successor challenge digits inside the old alphabet. Thus the infinite branch is bad at every finite size and obeys the branching restriction.

The range of the infinite honest strategy is compact. Freeze genuine feeder replies for each list and center. The admissible challenges form a compact product of finite intervals. At each challenge freeze a genuine middle reply. For each final play there is a successful finite inspection of that answer and the feeders, since the two final caps are met at a sufficiently large cut. This finite success persists on a cylinder. Use finite subcovers first over the final plays, then over the challenge box and finally over the compact space of lists and centers. Only finitely many entries, digits, coordinates, cuts and public bits are now needed. Take $N$ beyond them with room for successors. Keep the feeder digits used by the covering cylinders, fill unused entries and extra slots by zero, and extend finite challenges to the original boxes on irrelevant coordinates. This gives a passing strategy on a finite restriction. The contradiction proves the claimed upper bound for the actual numerical test.

### 7.1 What the limited-branching infinite comparison measures

For arbitrary real presentations one can describe the corresponding infinite assertion exactly without any terminology about large cardinals. Consider a public bit game with two sequences of analytic tests $A_{i,\xi}$ for $\xi<\lambda$. Each side's score on a play is the first index at which one of its tests holds, or $\infty$ if none holds. A strategy succeeds if throughout its range its score is no larger than its opponent's. A tie is acceptable for either player.

**Equivalence.** The assertion that one side has such a strategy in every such game is equivalent to the determined compatible coloring assertion for the bounded-branching class at $k=2$.

One implication follows from the rank tests above. A successful strategy gives a determined coloring by assigning its side on its range and an arbitrary honest side elsewhere. For the converse we describe how to realize every score as a minimum tree rank. These main plays use the original trees directly, without $J$.

Write $\xi=\omega j+n$ with $j\le b$ and $n$ finite. A positive initial word digit selects an index, and the remaining word is a proposed witness for that analytic test, represented as a branch through a tree on play and witness prefixes. For a successful witness use a fixed tree of rank $\xi$ with at most $j$ nodes of large degree on any path. Start with a chain of $n$ edges labelled 0, ending at a tree of rank $\omega j$. The tree for $j=0$ is just a root. For $j>0$ give its root one child for each positive integer $p$, with a subtree of rank $\omega(j-1)+p$ made by the same recursion. The supremum of the successors of the child ranks is $\omega j$.

If the proposed witness fails, attach one infinite path at the end of the initial chain of length $n$. Its first label is an even positive code for the first failed test length $l$, for instance $2(l+2)$. Reserve odd positive labels for the old fan children. All later labels on the new path are zero. For $j=0$ the attachment turns a leaf into a node of degree one. For $j>0$ it adds a child at an already counted fan. It creates no extra large-degree node. The code guarantees enough weight to read $l$ witness digits after the index and $l$ bits of the main public stream, including room for the opening routing pair. At zero initial digit one may give a fixed infinite path. All base shapes use only the index. The lists therefore satisfy the original timing rule. Their minimum ranks are exactly the two scores.

Use §5.1 to force the honest colors on this main region. All its auxiliary trees are single paths, so even $b=0,d=1$ permits them. A winning strategy for the resulting determined coloring restricts to one meeting the desired score comparison. This proves the equivalence. It calibrates an infinite comparison. The argument gives no numerical lower bound against ZFC.

## 8. Checks, literature and decision

Run `python3 check-diagonal-deadlines.py` with assertions enabled. The program checks 18,432 two-cut comparisons with explicit edge maps, 4,096 small height-one profiles, 1,356,411 monotone threshold sequences, 200 small public games by backward induction, all 16,384 pairs in the four-bit-pair protocol at capacity, 2,154 padded trees, 3,159 cuts of the fixed tree $Q$, and 13,684 hidden-digit inputs. These are independent checks of selected finite claims. They do not constitute a formal proof or verify the determinacy arguments.

The nearest project results are §5 of `diagonal-restart.md` on deadlines and §3 of `diagonal-stages.md` on compatible families. The two private sets at different indices use the rectangle argument from deterministic communication complexity, as in the [monotone Karchmer–Wigderson correspondence](https://www.ias.edu/sites/default/files/math/csdm/19-20/deRezendeMeNoPiRo-KRW.pdf#page=14). A close external comparison is [Evan Leach, *Infinite Communication Complexity and KW Games*](https://arxiv.org/abs/2609.00633). His protocols use well-founded communication trees to characterize Borel separation. The output here has a finite deadline for each table fragment. In the limit it can take infinitely many moves to reveal the whole output. I have no priority claim for the new applications.

The single-Woodin upper bound for unrestricted numerical $P$ from `woodin-diagonal.md` and the iterated Ackermann lower bound in `diagonal-restart.md` are unchanged. Neither follows from the elementary bound on the subclass. No model fragments or added correctness requirements are used.

**Decision — redirect away from the infinite coloring calibration as a test of numerical strength.** The very same comparison can have the full one-Woodin calibration on a class admitting an elementary finite proof. A new numerical lower bound would have to use information missing from whole-tree order, for example how an actual reply controls which digits may occur in the final target. The first open case suggested by §6 is the class of all single paths of length at most two with neither list fixed in advance. The larger arithmetic target $\mathsf{PA}+P\vdash\operatorname{Con}(\mathsf{ZFC})$ remains open here. This draft proves neither PA independence nor ZFC independence for $P$.
