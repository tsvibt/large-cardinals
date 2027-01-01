> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/supercompact-pair-agreement.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped, the sentence stating the goal reworded. Not peer reviewed.

# Supercompactness from two choices at a time

**Research note · 26 December 2026**  
[Project agenda, supercompact case](../../program/questions-by-cardinal/README.md#supercompact) · Companion program `check-pair-agreement.py`

Let $T$ be ZFC together with the assertion that a supercompact cardinal exists. This note looks for a brief finite question which PA proves equivalent either to $\mathrm{Con}(T)$ or to uniform $\Sigma^0_1$ reflection for $T$. I found an exact **infinite** characterization that makes the contribution of normality visible in a single rule. I have no such arithmetic equivalence yet. The results below are research arguments, with no claim of priority.

## 1. The question

Each player owns a nonempty bag of distinct tokens. Different players' bags are disjoint. For every small group of players, we are given one record of a meeting. Each participant picked one token belonging to somebody present. Tokens may be picked more than once. Meetings need agree on nothing.

> Can we assign one token to every player so that **each pair of assignments occurred together at some meeting**?

Different pairs may use different meetings. The other players at that meeting can have chosen anything. Count a single assignment as a test too.

Fix a regular uncountable $\kappa$. Small means fewer than $\kappa$ players, and each bag has size less than $\kappa$. Quantify over every set of players and every table of meetings. In ZFC the answers are as follows.

| Rule at each meeting | Exactly when the answer is always yes |
|---|---|
| Each player picks from their own bag | $\kappa$ is strongly compact |
| Each player can pick from any bag present | $\kappa$ is supercompact |
| Everyone has one token and can pick anyone present | There is a supercompact cardinal $\leq\kappa$ |

In the last line a meeting is simply a function $f_s:s\to s$. Even requiring $f_s(f_s(x))=f_s(x)$ leaves that line unchanged. Equivalently, **the least infinite cardinal at which the one-token rule works is the first supercompact**, if either exists. Section 3 treats the cutoff carefully.

The third line is especially useful for the project's purpose. All that is visible is a family of finite or infinite partitions with one representative per class, and a question about simultaneous representatives. There is no stationarity requirement and no demand for agreement on large subfamilies.

## 2. Why the choice of bag matters

Write $P_\kappa I=\{s\subseteq I:|s|<\kappa\}$. A fine ultrafilter on this set contains every cone $\{s:i\in s\}$. Normality means that a function choosing an element of $s$ almost everywhere is constant almost everywhere. A $\kappa$-complete ultrafilter is closed under intersections of fewer than $\kappa$ members. Here and below “almost everywhere” refers to the ultrafilter.

**Forward.** Take a fine $\kappa$-complete ultrafilter on the meetings, normal in the supercompact case. Each player is present almost everywhere. With private bags, completeness selects one token almost everywhere. With shared bags, apply normality to the **owner** of the chosen token. Once the owner is fixed, completeness selects the token. Intersect the two sets where the chosen answers occur. In fact any fewer than $\kappa$ answers occur simultaneously. The private and shared proofs differ precisely at the owner step.

**Reverse.** Fix any $\lambda\geq\kappa$ and put $D=P_\kappa\lambda$. Use the elements of $\lambda$ as players, each with a single token, called data players. Use disjoint names for all further players. At a meeting $s$, let $a=s\cap\lambda$. The following table is constructed only in the proof.

1. For every partition $P$ of $D$ into fewer than $\kappa$ nonempty cells, add a player with one private token per cell. When present, this player picks the cell containing $a$.
2. Data players choose their own tokens. In the shared version, for every function $r:D\setminus\{\varnothing\}\to\lambda$ with $r(a)\in a$, add a player who picks the token of $r(a)$ when $a$ is nonempty and their own token otherwise.

Take a global assignment. The selected partition cells are pairwise intersecting, since any two have a common meeting. Let $U$ consist of the sets selected by binary partitions, including $D$ and excluding $\varnothing$. Use the one-cell partition in degenerate cases. Every selected cell belongs to $U$, by comparison with its binary partition.

**Why pairs suffice.** $U$ decides complements and is upward closed by pairwise intersection. If $A,B\in U$, the chosen cell of the partition

$$
A\cap B,\quad A\setminus B,\quad D\setminus A
$$

must meet both $A$ and $B$. Only the first cell can, so $A\cap B\in U$. Empty cells are always discarded. For $(A_i)_{i<\delta}$ in $U$ with $\delta<\kappa$, partition by the least $i$ with $a\notin A_i$, plus the all-success cell. Each failure cell misses a selected $A_i$. This proves $\kappa$-completeness.

Pairing the binary test for $\{a:\alpha\in a\}$ with the player $\alpha$ forces that cone into $U$. Thus $U$ is fine. In the shared version pairing $r$ with even one data player excludes its fallback, so it names a data token $\beta$. Pair it with the binary test for $\{a\ne\varnothing:r(a)=\beta\}$. That fiber belongs to $U$. This proves normality, since a regressive function defined only on a set in $U$ can be extended away from the empty sample.

The standard fine-ultrafilter characterizations now give both equivalences. This recovers the hypotheses at the specified cardinal. It is a comparison of properties of $\kappa$, with no assertion of strict consistency separation between the two existence theories.

## 3. Removing the bags and all large tests

Suppose the one-token rule holds even just for idempotents. Repeat the reverse proof with two changes.

* Use only partitions with at most three cells. Add three points $t_0,t_1,t_2$ for cell numbers and a point $g$. Data and cell-number points fix themselves. When all three numbers are present a partition player points to the appropriate number. Otherwise it points to itself. Each regressive player still points directly to a data point, or to itself if there are none.
* Whenever $g$ is present, read $g,t_0,t_1,t_2$ from left to right. Point $g$ at the last point before the first absence, or at $t_2$ if all are present.

All rows are idempotent. In a global solution $g$ must point at $t_2$. Each earlier answer is incompatible with the presence of its successor. Thus pairing with $g$ forces every partition player to name a genuine cell. The preceding binary and ternary argument gives a **fine normal ultrafilter** $U$ on $P_\kappa\lambda$. We have not obtained $\kappa$-completeness.

Here is why the weakened conclusion suffices.

1. **Countable completeness.** Otherwise there is $h:P_\kappa\lambda\to\omega$ unbounded modulo $U$, by taking the first failed test in a countable sequence witnessing failure of completeness. Choose the largest member of $s\cap\omega$ at most $h(s)$ whenever possible. By fineness and unboundedness modulo $U$, this choice is at least $n$ almost everywhere for each $n$. This contradicts normality. In particular $\kappa=\omega$ cannot work, since a countably complete fine measure cannot concentrate on finite samples.
2. **Closure.** The well-founded ultrapower $j:V\to M$ satisfies $[\mathrm{id}]_U=j''\lambda$ by fineness and normality. The seed belongs to $j(P_\kappa\lambda)$, so $j(\kappa)>\lambda$. The model $M$ contains every $\lambda$-sequence of its elements. Given representatives $f_\alpha$ for such a sequence, evaluate $j(\langle f_\alpha:\alpha<\lambda\rangle)$ at the indices in the increasing enumeration of the seed, then evaluate each resulting function at the seed itself.
3. **Reflection.** Given $\theta$, choose $\lambda$ above $\kappa,\theta,|V_\theta|$. Closure gives $V_\theta^M=V_\theta$ and $j\upharpoonright V_\theta\in M$. For the first assertion use induction on rank, enumerating each subset of an earlier rank by a sequence of length at most $\lambda$. In $M$ the rank $V_\theta$ has size below $j(\kappa)$ and embeds elementarily into $V_{j(\theta)}^M$. By elementarity, some $V_\eta$ with $\eta<\kappa$ and $|V_\eta|<\kappa$ embeds elementarily into $V_\theta$. Magidor's first-supercompact characterization by reflection of the rank structures gives a supercompact $\leq\kappa$.

Conversely, if $\mu\leq\kappa$ is supercompact, use the rows of size $<\mu$ and a normal fine measure there. That proves the one-token result. For $\kappa>\mu$ it need not recover supercompactness of $\kappa$ itself. The small private bags in §2 supply the full range of partition tests that made that stronger conclusion possible.

## 4. How sparse can the comparisons be?

Test only the pairs that are edges of a given graph on the players, together with single players.

**Forests cost nothing in ZFC.** Root each component. Select the root's answer on a stationary family of meetings containing the root. For a child intersect the parent's family with the cone containing the child, then select a constant answer on a stationary subfamily. Continue by finite distance, choosing independently on different branches. This works because the pressing-down lemma on $P_\kappa I$ fixes the owner on a stationary subset, and fewer than $\kappa$ token choices let us fix the token there. Every edge has a witness. For $|I|<\kappa$ simply use the full meeting.

**Long cycles can still carry the full strength.** The first two equivalences of §1 survive if we test only bipartite graphs of any prescribed finite minimum girth in which every nonempty subgraph has a vertex of degree at most two. To see this, start from any table. For each forbidden pair of answers $(i=a,j=b)$, put a separate path of the same even length $L\geq 2$ between $i$ and $j$. All internal players have private binary tokens. At a meeting use the original row on the original players present. Every internal player of this path who is present reports the bit “$i$ is present and chose $a$.”

In any solution the bits along each path agree. The answer $i=a$ forces the first bit to be one, and $j=b$ forces the last to be zero. Thus all forbidden pairs remain forbidden. Original players can only choose original answers. The constructed graph is bipartite, has girth at least $2L$ if it has any cycle, and removing its internal vertices leaves an independent set. The reverse restriction is immediate. This transformation uses binary bags, so it does not by itself prove the same sparsity claim for the one-token version.

## 5. The first finite test fails sharply

Use all nonempty groups of size at most $m$ on $n$ players. Define the threshold of a test graph as the least $m$ for which every table admits a solution.

**Shared tokens.** On a connected graph the threshold is $n$. Fix a cyclic order. In each nonempty proper sample choose $v$ present with its successor absent. Have everyone pick the same token of $v$. Every tested edge now forces equality, hence the global answer must be constant. The successor of the selected owner can never be present in a meeting with that answer. This even works for constant idempotent rows.

**Private tokens on a tree.** With bag sizes $b_v$, the threshold is exactly the maximum number of vertices of a connected subtree $H$ satisfying $\deg_H(v)\le b_v$ for all $v$.

* Lower bound. For a largest such $H$ of size at least two, allocate one token at each vertex per incident edge of $H$. For a meeting missing a vertex $w$ of $H$, have the participating vertices of $H$ point along their respective paths toward $w$. Other players act arbitrarily. No edge of $H$ ever points both ways, whereas every global choice of an outgoing neighbor on a finite tree must contain a two-cycle.
* Upper bound. Treat observed single answers as allowed values and observed pairs on each edge as allowed pairs. If unsatisfiable, choose a smallest unsatisfiable connected subtree $H$. At a vertex $v$, each component of $H-v$ allows some set of values at $v$ compatible with solving that component. The intersection within the allowed values at $v$ is empty, and dropping any component makes it nonempty by minimality. Each component therefore excludes a distinct value that all others allow. Thus $\deg_H(v)\le b_v$. The meeting containing exactly $H$ would solve it, a contradiction at the claimed threshold.

For a center with three leaves and two private tokens apiece, meetings of size three suffice. Of the three center-plus-two-leaf meetings, two give the center the same token, covering all leaves. In the shared case one needs all four. On a long path even private binary answers can require the whole path. On the complete graph with two private tokens per player the same lower bound follows by imposing the path obstruction and testing additional edges.

## 6. Requiring all short records to extend still fails

Here is a finite question that rules out the cyclic counterexample. On $X$ put an idempotent map $f_s:s\to s$ on every proper subset. A record on $P$ is observed if some row on $s\supseteq P$ restricts to it. Require that every observed record on fewer than $k$ inputs extend to an observed record after **any** one extra input is named. Answers already given must stay unchanged. Players can also erase any answers and continue.

**For every fixed $k\ge2$ there are such tables with no global pair solution.** The construction works for all sufficiently large $n=|X|$ with $k$ up to a constant times $n/\log n$. It is important that there is still only one row per sample.

### Proof by counting colors

Give the $n$ points $n-1$ cyclically ordered colors, all used, with just one repeated. Write $c(x)$ for the color of a point. Charge an arrow $x\to y$ the color

$$
\chi(x,y)=\begin{cases}c(y)&x=y,\\ c(y)+1\pmod{n-1}&x\ne y.\end{cases}
$$

Call a row legal when it is idempotent and all its charges are distinct. Every proper sample has a legal row. Use the identity unless both copies of the repeated color occur. In that case some represented color has an absent successor. Choose a representative $t$ of that boundary color, and send one of the duplicated points other than $t$ to $t$. Fix everyone else. This frees the duplicate charge and uses the absent one.

No global solution is possible. Every pair of its arrows would have different charges, giving $n$ distinct colors.

We can store every legal row on at most $2k$ points as part of the table. For a row on $d\le2k$ points, at least $n-1-2d$ colors are neither charged nor the default color of a point in its domain. Take one representative of each such color and add any subset as fixed points. These produce at least $2^{n-1-4k}$ different legal extensions, all proper by the color count. There are at most

$$
\sum_{d=0}^{2k}{n\choose d}d^d\le (2k+1)(en)^{2k}
$$

demands, counting the empty demand once. When this is smaller than the extension count, greedily assign distinct samples to the demands. Fill all unused samples legally. One can replace $e$ by $3$ for an integer bound.

Take any observed record on $p<k$ inputs. Add its targets, which must fix themselves, to get a legal closed row on $d\le 2p$ points. If the new input $x$ is already included, its answer is known. Otherwise choose a fresh root $t\ne x$ outside the row with both $c(t)$ and its successor uncharged. There are at most $3d+1$ colors excluded by these requirements, so $n-1>6k+1$ suffices. Set $x\mapsto t$ and $t\mapsto t$. This legal row has at most $2k$ points and was stored. This proves the extension claim.

**A useful converse.** In the same all-proper-samples problem, if any one input has fewer than $k$ possible answers, full extension gives a global pair solution. Take the row omitting that input. If no answer works, select one conflicting coordinate of that row per possible answer. Fewer than $k$ coordinates now block extension. So any counterexample must make every input genuinely variable.

**Check.** On 15 points the companion program packs just the closures of the two-arrow demands. It assigns 16,538 demands to distinct samples, checks all 32,767 proper samples including the empty one, and verifies that all 225 possible arrows extend across every other input. This smaller example uses $k=2$. The asymptotic bound above is only sufficient.

### A different obstruction when only surviving records must extend

One might keep only a nonempty collection of observed records closed under erasure and extension up to width $k$. Even a fixed bound on the available answers then fails. This is the distinction between requiring extension everywhere and allowing a strategy to discard losing positions.

Use a connected graph of degree at most four with an odd total demand for parity, say demand one at one vertex and zero elsewhere. An answer at a vertex specifies its incident edge bits with the prescribed parity, using at most eight labels. An agreement on every adjacent pair would give a global edge labeling, impossible since each bit contributes twice. Every proper sample admits answers from an edge labeling with a single parity error outside the sample. Choose the error vertex as the root of a spanning tree, set non-tree bits to zero, and solve the parity equations from the leaves up. The odd total leaves the root wrong. To move the error between two vertices flip the bits along a path joining them.

For arbitrarily large fixed $k$ use an $l\times l$ square torus with $l$ sufficiently large compared to $k$. Deleting any $p\le k$ vertices leaves a unique component of more than half the vertices, since the intact rows and columns form a connected set containing at least $(l-k)^2$ vertices. Keep those records on $P$ obtained from a labeling with the error in this large component of the complement. Erasing enlarges the component. For a new input move the error within the old component into the new large component, preserving every old answer. To store these records assign each its own sample containing $P$ but omitting its chosen error. With $N=l^2$ there are at most $\sum_{p\le k}{N\choose p}8^p$ demands and at least $2^{N-k-1}$ choices each. Again fill remaining rows from any error outside the sample.

To obtain literal idempotents, add eight label points and a guard as in §3. Label points fix themselves. When the guard is present and reaches the final label, use the data row on the vertices present. Otherwise fix the data vertices. In any global solution the guard must reach the last label, forcing all data vertices to choose labels. In the strategy always use the final guard answer and fixed label points. All its witnesses may include these nine points.

The program checks a smaller variant, a 16-cycle with antipodal chords, four labels and one guard. Of 65,535 proper data rows it extracts 64 singles, 1,728 pairs and 25,856 triples. All survive the erase-and-extend test at width three. Exhaustive backtracking gives zero global pair solutions. The general argument uses the standard parity and pebble-game ideas cited below. The extra step is storing the records with a single map on each sample.

## 7. Choosing the ground set after seeing the table

Allowing a choice of the ground set makes the first version below provable in PA. The second version still fails.

**Loose agreement.** For all $k,r\ge1$ some $N$ works as follows. Give every nonempty subset $s$ of $[N]$ a map $f_s:s\to s$. There exists $S$, $|S|\ge r$, such that for every nonempty $P\subseteq S$ of size at most $k$ some $T$ satisfies

$$
P\subseteq T\subsetneq S,\qquad |T|\ge r,\qquad f_T|_P=f_S|_P.
$$

Idempotence is unnecessary. The statement has a uniform PA proof.

First use simultaneous finite Ramsey thinning to get an ordered set of length $L$ on which maps depend only on subset size, after increasing renumbering. For each $n=r,\ldots,L$ take the pattern at length $n$. If it fails, mark a failing tuple of up to $k$ inputs and its outputs. Record the order and equality type of these at most $2k$ points together with the numbers of unmarked points in the intervening and two outer gaps. An earlier mark of the same type with every gap no larger can be embedded into the later pattern, filling unused positions in order. This realizes the earlier map on a proper subset and witnesses all later marked arrows, a contradiction.

For clarity about uniformity, the gap vectors have dimension at most $2k+1$, finitely many types, and entries at step $i$ bounded by $r+i$. A controlled bad sequence has a PA-provable bound. Start with one copy of the appropriate dimension per type. After a vector in a $d$-dimensional copy appears, any later vector of that copy has a smaller value in some coordinate. Split it by the first such coordinate and its value, giving at most $d(r+i)$ copies of dimension $d-1$ after deleting that coordinate. A zero-dimensional copy disappears. Within each new copy, an increasing pair would have been increasing before the split too. Counts of copies read in decreasing dimension descend lexicographically. Uniform termination follows by ordinary PA induction on the dimension for the assertion “all initial multiplicities and start times terminate,” then induction on the number of top-dimensional copies, bounding the lower-dimensional stretches between successive top steps. All counts after a bounded stretch have elementary recursive bounds by iterating the displayed update. The Ramsey step has a uniform PA bound as well. This is the controlled form of Dickson's lemma.

**Exact agreement.** Now allow an arbitrary global answer $F:S\to S$, and strengthen the last condition to $f_T=F|_T$ on all of $T$. Every pair in $S$ must be covered by such a proper $T$. This fails for every $|S|\ge2$, even in one order-invariant example. Take the minimum witness size to be two.

On $2m$ ordered positions form $m$ matched pairs whose intervals cross as a path. For $m=1$ use the only pair. For $m\ge2$ give the first pair positions $(1,3)$, the last pair positions $(2m-2,2m)$, and each intermediate pair $i$ positions $(2i-2,2i+1)$. For odd sizes leave the last point single. Send both ends of the first pair to its left end, both ends of every other pair to its right end, and fix the single point. Use this pattern on every subset in increasing order.

Suppose an exact cover exists. Pair tests make $F$ idempotent, and two moving inputs cannot share a target because no row allows that. Thus the moving arrows of $F$ give disjoint matched pairs. Every witnessing row contains exactly one arrow pointing left. There can be only one such arrow globally by testing two left-pointing sources, so it belongs to every witness.

Every witness therefore gives a path in the crossing graph starting at that same arrow. **These paths must be prefixes of one another.** If two paths first diverge after a common initial segment, take a witness covering the sources of their two different next arrows. Its path must follow the common segment as far as it goes, by taking the earliest divergence among all paths. It cannot stop before the end of that segment since it contains both successors. But both successors cross the last common arrow, whereas a path starting with that segment has space for just one next neighbor. This is impossible.

The longest path therefore contains all matched pairs. At most one globally single point can exist, by testing two such points. If there is one, test it with the source of the last arrow of the longest path. Otherwise use the longest path itself. Either way a witness must be all of $S$, which was forbidden.

For six points numbered from zero, $F=(0,3,0,3,4,5)$ passes the loose pair tests against proper subsets. For example points 1 and 2 are witnessed on $\{0,1,2,3\}$, and points 4 and 5 on $\{0,1,2,4,5\}$. No answer has an exact cover. The program checks all cases on two through eight points, allowing arbitrary global answers in both tests. Here “loose” permits a freely chosen $F$ as well.

## 8. Where to go next

I would test the following change before putting effort into a reversal. The whole-sample version has a rigid path obstruction. The loose version can forget virtually the entire meeting. Does a vanishing fraction of discrepancies suffice?

> For all $k\ge2$, $q\ge2$ and $r\ge k$, is there an $N$ with this property? Give each nonempty subset of $[N]$ an idempotent map into itself. Find $S$ of size greater than $r$ and an idempotent $F:S\to S$. For every $k$-subset $P$ of $S$, there must be a proper $T\subset S$ containing $P$ with $|T|\ge r$, $f_T|_P=F|_P$ and
> $$
> q\,|\{x\in T:f_T(x)\ne F(x)\}|\le |T|.
> $$

This is a finite $\Pi^0_2$ question after grouping the parameters. The independent lower bound $r$ stops the witnesses from always using tiny meetings. The question has a useful exact reduction in PA. For fixed parameters it suffices to study one ordered map at each size $1,\ldots,L$, with all meetings of that size using that map in increasing order. A uniform bound $L$ gives the unrestricted bound by simultaneous finite Ramsey thinning. Conversely restrict the unrestricted assertion to such tables. Even the witness set can be renumbered in order.

Three controls matter.

* **The path obstruction disappears.** Take $S$ on $2m$ points in the path example, with $m-2>3k$ and $2m-2\ge\max(r,4q)$. Use $F=f_S$. For each query delete one interior matched pair $i$ such that neither it nor either adjacent pair meets the query. Each queried point rules out at most three choices. In the new order the right endpoint of pair $i-1$ and the left endpoint of pair $i+1$ exchange their roles. All other pairs retain their roles. Only the four points of those adjacent pairs can disagree. This proves the approximate claim on the very family that defeats exact covers.
* If all rows have at most $b$ fixed points for a fixed $b$, even exact agreement works in ZFC with $F=f_S$. In a bad sequence mark a failing $k$-tuple in each ordered row. Pass to constant root count. Write the row as a word giving each point's root number in increasing order of the roots, its fixed-point flag, and its mark or lack of one. Higman's lemma embeds an earlier word as a subsequence of a later one. Every root is retained, so the entire earlier row is reproduced and all marks are covered. The same conclusion holds with a finite bound by the finitely branching tree argument. Thus the unbounded number of different representatives matters.
* If only the selected arrows are ever checked, §7 rules out the desired strength. For approximate agreement, first try to enlarge a matching by inserting a second copy of a small part of it. The difficulty is a query touching both copies. In the other direction try to make a path remain recognizable after some of its arrows are lost. A proof by either ordinary finite combinatorics or a robust counterexample would be an informative early exit.

This is a diagnostic question. I have no evidence yet for a supercompact lower bound on it. The more direct route to such a bound is suggested by §2. A reversal along this route would need both the ability to compare choices with membership in their fibers and the ability to generate the three-way splits used to force intersection. The finite rules should generate those comparisons themselves. Supplying all partitions in the puzzle would bypass the project's central problem.

### Other routes checked

* **Trees and functional lists.** The nearest infinite precedent is the functional list characterization below. The reduction to pairs here needs freedom to enlarge the ground set with additional players in the proof. It does not convert pairwise agreement for an individual list on one fixed ground set into an ineffable branch for that list.
* **Laver prediction.** Merely asking a fixed sequence to guess strings at some positive initial length cannot work in finite length. One guess at each length $1,\ldots,n$ covers at most $\sum_{j=1}^n 2^{n-j}=2^n-1$ strings of length $n$. Allowing a free index unrelated to the sample permits plain enumeration. The substantive feature of a Laver function is how the embedding determines the evaluation. A finite prediction problem would need a reason for the index to be determined by the same operation that presents the target.
* **Structural reflection.** It already plays a useful role in §3 by turning arbitrarily closed ultrapowers into the existence of a supercompact without silently assuming the critical point equals the cutoff. This is the route I would keep for a reversal that manages to generate only binary and ternary tests.

### Literature and status

I searched both by cardinal and by operation, including finitary consistency statements, finite emulations, normality, functional lists, selector and matching problems, and omitting types. I did not locate a proved natural finite equivalence for one supercompact in the sources checked. This is a search result, not a claim that none exists.

1. [Fuchs and Minden, *Split Principles, Large Cardinals, Splitting Families and Split Ideals*, Definition 3.29 and Lemmas 3.31, 3.33](https://www.math.csi.cuny.edu/~fuchs/Split.pdf). A cofinal branch of a functional list $f_s:s\to s$ simultaneously agrees on every prescribed small input set in some larger sample. Their account of Carr and Magidor gives the all-$\lambda$ equivalence to supercompactness. This was the starting point for reducing to pairs.
2. [Fontanella, *The Strong Tree Property at Successors of Singular Cardinals*, introduction and Definitions 3.2–3.3](https://www.lacl.fr/~lfontanella/papers/JSL2014.pdf) gives the tree comparison at inaccessible cardinals. [Hayut's notes](https://www.logic.univie.ac.at/2020/Yair_Hayut_research_seminar_2020_03_05.pdf) give the fine measure and normal measure comparison. [Boney, Theorem 3.11(2)–(3)](https://people.math.harvard.edu/~wboney/papers/BoneyMTLC.pdf) describes the shift from a cover to the exact pointwise image by type omission.
3. [Bagaria and Lücke, *Patterns of Structural Reflection in the Large-Cardinal Hierarchy*, discussion immediately before Theorem 1.2](https://arxiv.org/pdf/2210.07120#page=3) cites Magidor's Theorem 1 on the least cardinal reflecting the rank structures. Theorem 1.2 on reflection with parameters is a different statement.
4. [Hamkins, *A Class of Strong Diamond Principles*, Theorem 1](https://arxiv.org/pdf/math/0211419) and [Habič, *Joint Diamonds and Laver Diamonds*](https://arxiv.org/pdf/1708.02145) for the prediction route. [Friedman, FOM 761, §6, Theorem 6.1](https://fomarchive.ugent.be/2017-April/020444.html) announces EFA equivalences with SRP and HUGE consistency. The post defers reversals and does not give the proposed calibration to one supercompact.
5. [Atserias and Dalmau, *A Combinatorial Characterization of Resolution Width*, Definition 2 and Theorem 2](https://www.cs.upc.edu/~atserias/papers/width/ccc03.pdf) for the Boolean pebble-game comparison. [Håstad on the grid parity contradiction](https://people.kth.se/~johanh/jhgridfull.pdf) and [Figueira, Figueira, Schmitz and Schnoebelen on controlled Dickson sequences](https://arxiv.org/abs/1007.2989) give background for §§6–7.

The explicit finite constructions and upper bounds above use arguments formalizable in PA, except where ZFC is expressly indicated. No machine formalization was attempted. Computational checks are independent finite illustrations. They do not establish the infinite equivalences or rule out other finitary approaches.
