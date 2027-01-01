> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/precursors/woodin-diagonal.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Can a strategy survive a challenge assembled from its other plays?

Large cardinals project · 26 December 2026 · Research draft

**Candidate.** Play a game whose outcome gives each side a list of rooted trees. A reply to an opposing tree consists of choosing a tree on your own list and mapping it into the opposing tree, one edge at a time. Can a single public strategy still work when the opponent constructs the next challenge from the first digits of replies on other possible plays, and gets to pick one last play after seeing your map?

I obtain a finite statement $P$ and the following bounds.

* ZFC plus one Woodin proves $P$.
* In the timing convention below, the required size at parameter $k$ is greater than $2^{4k^2}$. The public bit budget contributes to this number.
* On one universal board, **every coloring whose compact monochromatic sets pass the finite tests must assign an honest side everywhere**. Even countable compact sets suffice. In particular no Borel coloring works. In fact no boldface $\Delta^1_2$ coloring works.
* For the version asking for such a coloring with a determined payoff on each arithmetically presented board, the consistency strength over ZFC is exactly one Woodin. The numerical version asks only for a strategy on one side.

The third result addresses the way the earlier linked-reply games were proved in ZFC. It is a theorem about a proposed proof method. **I do not have a proof of independence for the arithmetic assertion.** In particular, the coloring obstruction already occurs at fixed $k=2$.

## 1. The rule in brief

Write down a list of possible plays of the same strategy. Use the first number of each reply to bound one digit of a new challenge. Answer that challenge on a chosen play. The opponent now takes the answer, including the map, as the input on one last play. The final reply must have small first entries relative to a common inspection depth. The same depth determines how many of the initial plays are inspected.

There are two sources of dependence. Different possible histories jointly supply a single word, and the last play can depend on the proposed answer to that word. In the earlier game one specified a finite list in advance. Its first failed extension gave an analytic sequence of prefix tests and ultimately a Borel coloring.

### A tree comparison

An arrow $S\to T$ sends the root to the root and every child to a child of its parent's image. Siblings can coalesce. For example the two edges out of the root of a fork can both map to the one edge of a one-edge tree. A two-edge path cannot map there.

For finite rooted trees an arrow exists exactly when the source height is at most the target height. For arbitrary countably branching trees replace height by the ordinal rank of the root, assigning $\infty$ to a tree with an infinite path. Indeed, one can send each level into a single infinite path of the target if there is one. For a well-founded target, an arrow implies the rank inequality by induction, and the inequality lets one choose a target child of sufficiently large rank at each step. This simple comparison underlies the game.

## 2. Complete finite statement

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

**Example.** Take $k=2,N=4$. Ignore the public bits. Blue's tree is a root when $u_0=2$ and a two-edge path labelled $0,0$ otherwise. Red's tree is always a one-edge path labelled 0. Blue can use first digit 2 at every step and finish at $m=3$. At $m=2$ the final digit cannot be 2. Red can also pass. Use first digit 0 on all preliminary replies so that $w_0$ is 0 or 1, and again choose 0 in the middle. All the opposing trees Red then faces have a two-edge path. Send the one edge to 0. Red fails the honesty condition of §3 against any word beginning with 2, even though Red still passes the finite-cut test on this constant infinite board. This discrepancy is exactly the problem with inferring honesty from the success of one strategy.

## 3. Why one Woodin suffices

Use infinite bit plays, arbitrary natural digits and the same timing rule. A side is **honest** at $x$ if
$$
\forall w\in\omega^\omega\ \exists u\in\omega^\omega\quad
T_i(x,u)\longrightarrow T_{1-i}(x,w).
$$
At least one side is honest. Compare the minimum ranks of the two lists, allowing $\infty$. The side with smaller or equal minimum can always reply. Equivalently, if both sides had a defeating input, the two trees at those inputs could not be comparable in either direction.

For a rule presented arithmetically, the two sets of plays where a side fails honesty are disjoint lightface $\Sigma^1_2$ sets. Failure means some opposing word refutes every proposed reply by a finite defect. We use the following fact, as in the earlier [reply-game argument, §4](../../../woodin/linked-replies/woodin-reply-table-relay.md).

**Public strategy.** In the collapse extension by $\operatorname{Col}(\omega,\delta)$ of a universe with a Woodin $\delta$, on every arithmetically specified rule one player has a public strategy all of whose plays are honest for that player.

Here are the details for the use of determinacy. Represent the two failure sets in the extension by projections of ground-model trees $U,V$, with $U$ representing Red's failure and $V$ Blue's failure. Use the existential word and a decreasing ordinal ranking of the tree of attempts at a successful answer, with ranks below the ground-model $\delta^+$, which is $\omega_1$ after the collapse. The presentation can use a fixed arithmetical real in the ground model. By [Neeman, Corollary 6.10, p. 55](https://www.math.ucla.edu/~ineeman/detLR.pdf#page=55), either Red can avoid the projection of $U$ in the extension, or Blue can force that projection in the ground model. In the second case Blue's strategy still avoids the projection of $V$ in the extension. Otherwise the ground-model tree of plays following the strategy with witnesses for $V$ has a branch in the extension, so already had one in the ground model. Both witnesses for this play persist to the extension, contradicting disjointness. This is the argument of Neeman's Lemma 6.11 with disjointness in place of complementarity.

**Truncation.** Suppose $P$ fails at $k$. A good smaller board remains good when extended. Keep the old public moves, play later bits arbitrarily and extend the proposed tables by zero. Earlier first digits are strictly below the old $N$, so their successor challenges still fit. At extra first-stage positions use zeros. The test reads no new addresses before the old cut and the transmission order respects restriction. Thus finite bad boards form a finitely branching computable tree with nodes at every size above $k$. Choosing the first child having arbitrarily long extensions gives an infinite rule computable in the halting set. Restriction here uses only the timing convention in §2. The rule remains bad at each standard finite size in the collapse extension.

Let $K$ be the compact set of plays of the honest strategy given above. In the infinite version of the test use an infinite list $(x_j)$ and a finite cut $m\ge k$, with no ambient cap. Each fixed list and $x$ have honest first replies. Freeze them. The allowed words $w$ form a compact product of the finite intervals $[0,u_j(0)+1]$. At each such $w$ choose a genuine middle reply and freeze it. For every $y\in K$ choose a genuine final reply and then $m$ large enough for its two strict inequalities.

The finite success just obtained persists in a neighborhood of all the chosen data. First take a finite subcover over $y$ with the middle reply held fixed. This gives an open neighborhood of $w$ on which the same middle proposal works for every $y$. Then take a finite subcover over the compact box of $w$'s, with the first replies held fixed. This gives a neighborhood of the original list and $x$. Finally take a finite subcover over $K^\omega\times K$.

Only finitely many cuts, labels, coordinates, and public bits now matter. Take $N$ larger than all of them, with room for successor digits. Keep the finitely many used entries of each proposal and put zeros elsewhere. For the initial answers keep all first digits in the finitely many coordinates defining the covering cylinders in $w$ as well. Unmentioned coordinates of $w$ can be padded with zeros when choosing a cylinder. Any finite list of compatible plays extends to an infinite list in $K$. The finite covers therefore give a winning strategy on the size-$N$ restriction. This contradicts badness. The conclusion about finite codes is absolute back to the original universe.

No Woodin assumption is used for choosing the replies once the public strategy is given.

## 4. An actual numerical lower bound

The following tiny lists will also be useful for the more substantial obstruction. Fix a side $i$, a delay $j\ge0$ and a digit $n$. Define $D^i_{j,n}$ as follows.

* Side $i$ gets just the root if $u_0=n$. At other words it gets the path labelled $(j,0)$ of length two.
* The other side always gets the one-edge path labelled $j$.

At any cut $m\ge\max(2,j)$ a passing reply on side $i$ has to start with $n$. On side $1-i$ there is no reply when the incoming word starts with $n$. This uses only the heights 0, 1 and 2. The terminal bound on $v_0$ matters even when the source is just a root.

For the lower bound put $Z_n=D^{n\bmod 2}_{k,n}$ for $0\le n\le N$. All have identical observations strictly before size $k$, since the first edge, if present, is labelled $k$. A set passing for a given side cannot contain any of the following forbidden subsets for that side.

* $\{Z_0\}$ is forbidden for side 1. Choose the zero challenge at the center.
* $\{Z_{n-1},Z_n\}$ is forbidden for the side of parity $n-1$, for $1\le n\le N$. Repeat $Z_{n-1}$ as the initial positions and use $Z_n$ at the center. Any possible success forces the initial first digits at the tested positions to equal $n-1$. Hence the challenger can set $w_0=n$ and defeat the center. If the first proposal at index 0 is already wrong, any challenge succeeds in refuting it.
* $\{Z_N\}$ is forbidden for its own side since a final reply would have to start at $N$ but start below $m\le N$.

No two-coloring avoids these constraints. Starting at $Z_0$ the colors must alternate, which fails at $Z_N$.

For $N\le2^{4k^2}$ the first $4k^2$ Blue bits can name any of the forbidden sets for Blue. Use a surjection from these bit strings, ignoring previous Red bits. Red's last bit of this block picks a member of that set. The outcome is this member, independently of later moves. This is a legal public rule by the delay just noted. Every Blue strategy allows an entire forbidden Blue set by varying that last Red bit alone. Every Red strategy meets every forbidden Blue set, so its range contains a forbidden Red set. Otherwise color its range Red and the complement Blue. This proves
$$
P(k,N)\quad\Longrightarrow\quad N>2^{4k^2}.
$$
The exponent reflects the available public bits. This lower bound alone has no bearing on independence from ZFC.

## 5. What a coloring would have to do

Consider infinite positions, each a pair of lists satisfying the input timing restriction of §2. Give them the product topology on the bits that specify membership at finite addresses and input prefixes. At a fixed $k\ge2$, ask for a coloring of these positions by the two sides such that **every countable compact monochromatic family passes the infinite-board finite-cut test for its color**. The same definition works on public plays of a single board using the positions they display.

**Theorem.** On the full space of positions, this requirement is equivalent to choosing an honest side everywhere. It already forces honesty on any collection containing the auxiliary positions below together with their indicated limits. In particular the witnesses to any failure of this coloring requirement can be chosen compact and countable.

Honest colorings work by using actual answers and then choosing the cut. For the converse we derive three consequences of the compact tests. No definability assumption on the coloring is needed.

### A. Arbitrary words can be supplied

Use $H^i_{j,n}$ for $j\ge1$, the version of $D^i_{j,n}$ in which the other side's one edge is always labelled **0**. Only the two-edge path is delayed. Also use $H^i_\infty$, a bare root for $i$ and a single 0 edge for $1-i$.

Every $H^i_{j,n}$ is forced to have color $i$. Induct simultaneously for both sides on $n$. If colored the other way, $w_0=n$ kills the center at every cut since the source has its 0 edge and the target is a root. The zero digit is always available. To supply $n>0$ repeat the already forced $H^{1-i}_{1,n-1}$ as the initial positions. Any possible success requires first digit $n-1$ at position zero, so the challenge is available. The same argument with the zero challenge forces $H^i_\infty$ to have color $i$.

Fix a desired word $w$ and take
$$
 x_j=H^i_{j+1,\max(0,w_j-1)} .
$$
This sequence converges to $H^i_\infty$, independent of the growth of $w$. Thus these positions and their limit are a compact family of color $i$.

After seeing the first replies use the legal challenge
$$
 w'_j=\min\big(w_j,u_j(0)+1\big).
$$
For **any** successful cut $m$, the first $m$ positions are checked and their delayed edges are visible since $j+1\le m$. They compel the indicated first digits. Hence $w'{\upharpoonright}m=w{\upharpoonright}m$. There is no claim about agreement beyond the cut.

### B. Every finite prefix can be challenged

For each finite word $s$ define $E^i_s$. The list for $i$ is constantly the one-edge tree labelled 0. On the other side, at input $a$, include the path $(l,0)$ for each $l\ge1$ such that $a{\upharpoonright}l$ is **not** a prefix of $s$, and no other nonempty nodes except their prefixes. This meets the timing rule. In particular $l=|s|+1$ always supplies a path.

These positions are forced to have color $i$. Otherwise take $E^i_s$ at the center and the already forced $H^{1-i}_{1,|s|+1}$ at the end. A successful final answer must have first digit $|s|+1<m$, forcing the middle test to see the two-edge path at that label. It cannot map to the one-edge tree. Arbitrary repetitions from the same family suffice at the initial positions.

For the correct side, if $E^i_s$ is the final position with input $a$, its 0 edge must map to some $l<m$ at which $a{\upharpoonright}l$ fails to be a prefix of $s$. In particular, if $s$ is a prefix of $a$, it forces $m>|s|$.

### C. The compact family that catches every false answer

Suppose $x$ has color $i$ but has no honest answer to a word $w$. Construct a tree $S$ of possible initial segments of the transmitted word $[R]$ for a middle reply at $x$.

On a string of length $l$, decode the available entries of the proposed word and map. Reject a defect when the source address and its image have sizes at most $l$, the required map entries and source-word prefix are present, the source contains the address, and the target at the intended word $w$ omits its image. All earlier defects remain visible. Thus the accepted strings form a tree. An infinite path would be an honest reply because every fixed defect eventually becomes visible. So $S$ is well-founded.

The family
$$
\{E^i_s:s\in S\}
$$
is countable and compact. To see this, view $s$ as the set of all its prefixes, an element of $2^{\omega^{<\omega}}$. The possible limits are nonempty downward closed chains of nodes of $S$. An infinite such chain would give a path. Thus each limit is the prefix set of another $s\in S$. The map from these prefix sets to $E^i_s$ is continuous.

Unite this family with the sequence and limit of A and the single point $x$. All have color $i$. Use the list in A, the prescribed center $x$ and the clipped challenge $w'$. After seeing the middle reply $R$ take the **longest** prefix $s$ of $[R]$ in $S$. It exists since $S$ is well-founded. Choose $E^i_s$ as the final position. By B a success requires $m>|s|$.

But any successful $m$ gives $[R]{\upharpoonright}m\in S$. In fact the middle reply passed through $m$, and for every comparison made by the length-$m$ check the target address has size at most $m$. Its membership can therefore use only the first $m$ letters of $w'$, which equal those of $w$. This is why the check defining $S$ bounds the **image** address as well as the source, even though the game's map may send edges to arbitrarily large labels. This contradiction proves the theorem.

Only very simple positions were used outside the arbitrary center. Their trees have height at most two. Their first letters, their delayed edges, and compact sets of finite paths are sufficient.

## 6. A universal public board and a sharp distinction

The proof in §5 can be implemented on a single computable public board. This point matters because a coloring of **plays** is free to color different presentations of one position differently.

Reserve three public bits to select one of five cases, namely the two signs of $H$, the two signs of $E$, or the main case. Flatten bit pairs in chronological order.

* For $H$, store an activation bit for each $j\ge1$ and bits for $(j,n)$ with $n\ge0$. The path $(j,0)$ on the indicated side is present just when $j$ is activated and the bit at $(j,u_0)$ is zero. The opposite list has the fixed 0 edge. To display $H^i_{j,n}$ use just the one activation and one bit at $(j,n)$. As $j$ escapes, the **plays themselves** converge to the all-zero payload for this tag.
* For $E$ encode the letters of $s$ in order as blocks $1^{s_j}0$, followed by all ones. The test at length $l$ simply checks whether the first $l$ input blocks match. When comparing digits bounded by $b$ this needs at most $l(b+1)$ bits, even for a missing letter or an oversized one. The decoding convention on an arbitrary payload uses all completed blocks. The map from prefix sets in §5C to these public plays is continuous. A fixed number of initial bits can be found by looking for finitely many possible short extensions. Thus the countable compact test family really does lift to a countable compact family of plays.
* For $H$ order bits by the least stage where needed. Through stage $b$ it uses $b+b(b+1)$ payload bits. Including the tag, either display fits in $8b^2$ public bits.
* In the main case code two arbitrary trees on pairs of equal-length words in a binary stream, using a fixed recursive enumeration, ignoring the empty pair and enforcing downward closure. For a proposed node $s$ of length $d$, check all prefix pairs $(u{\upharpoonright}l,s{\upharpoonright}l)$, $1\le l\le d$, whose bit occurs among the first $d$ payload bits. Require all those bits to be 1. Every missing bit on an infinite path is eventually checked. This timing change preserves exactly which sections have infinite paths.

**No low-complexity payoff.** Let $U$ be a universal boldface $\Sigma^1_2$ subset of the product of two Cantor spaces. Use $z=(z_0,z_1)$ as a single real by interleaving. Put $A_i(z)\iff U(z_i,z)$. By the tree normal form for a projection of a coanalytic set, there is a continuous map $z\mapsto x(z)$ into the main display such that
$$
 A_i(z)\quad\Longleftrightarrow\quad
 \text{some tree in list }i\text{ at }x(z)\text{ is well-founded}.
$$
Indeed an existential real chooses a section, and its coanalytic test is the absence of an infinite path. The normal form uses trees on a real parameter, the choice word and the proposed path. Their bits at any given finite address depend on a finite parameter prefix. The scheduling of the main display does not change the absence of a path.

Where exactly one $A_i$ holds, that side alone is honest, since a tree with a branch cannot map into a well-founded tree. If a suitable coloring $c$ had both color classes $\Sigma^1_2$, choose $z_i$ coding the set of $z$ with $c(x(z))=1-i$. At this particular pair $z$, exactly one $A_i(z)$ holds and it is the side opposite to the assigned color. This contradicts §5. In particular there is no Borel solution. For the tree normal form see [Jech, §25](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/25-descriptive_set_theory.pdf).

### An infinite comparison with exact consistency strength

Let $P_{\rm color}$ say that for each arithmetically presented infinite board there is a coloring passing the compact tests at $k=2$ such that the game of playing for one's own color is determined. The upper bound follows in the collapse extension of §3. On all plays of the honest strategy choose its color, and elsewhere any honest color.

For the converse, take a lightface $\Delta^1_2$ game on bits. Its complementary payoff sets are both lightface $\Sigma^1_2$. Use their tree normal forms to supply the main display, now reading the bits of the given game as the real parameter. At a node of length $d$ one may simply use the recursive tree on the first $d$ parameter bits, choice digits and path digits. Reserve an initial finite public block for routing to the main game or the auxiliary displays. We must make sure a determined coloring cannot win by selecting an easier auxiliary display.

Each player chooses main or auxiliary with their first bit, Blue moving first. If both choose main, use the given game starting at the next complete bit pair. If just one deviates, award the other side its forced color using a bare root against a single 0 edge. If both deviate, allow all auxiliary displays using the subsequent bits. One pair of bits suffices for the main/deviation choices, leaving six bits at stage 1 for the auxiliary displays (one type bit, one sign bit, at most three payload bits). Both players can always insist on main. Any winning strategy must choose main against an opponent choosing main, since a unilateral deviation loses. Thus it restricts to a strategy in the original game. The forced-color argument of §5 applies since all the auxiliary plays are available in the coloring domain. Arbitrary integer moves can also be encoded by unary blocks with dummy opponent turns and a loss for failing to finish a move. The stall conditions are Borel with effective codes and preserve the lightface class.

It follows that $P_{\rm color}$ implies lightface $\Delta^1_2$ determinacy. [Koellner and Woodin, Theorem 6.1, p. 145](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=145) gives an inner model with a Woodin. Together with §3 this gives equiconsistency over ZFC with one Woodin, for this **infinite comparison**.

## 7. Falsification and the remaining gap

**Erase the two strict bounds on the last reply.** Work on the infinite board and set the inspection depth to $k$. Each side's success on one input at this depth is open in the play and input jointly, since only finitely many source addresses are checked and the finitely many image labels can be guessed. The sets of plays at which some input has no such success are disjoint analytic sets. Disjointness follows from honest coverage. Separate them by a Borel set and apply Borel determinacy. Every compatible play can now answer every input at depth $k$. Use these depth-$k$ answers for all three steps. The finite-subcover argument of §3 uses only finite passes, with no need for a true infinite answer. The bad-board argument gives a ZFC upper bound for this control. If the feeder successor cap is also removed by clipping the successor at $N$, and the two final caps are dropped, ordinary minimum finite height and backward induction really do suffice at every size.

**Why finite lists alone evade the obstruction.** For an arbitrary fixed finite list of predetermined inputs, successful consecutive prefixes have analytic definitions. The [earlier project proof](../../../woodin/linked-replies/TRIPLES.md) decomposes such failures into ternary clauses and gives a Borel assignment. In the present argument the sequence in §5A can demand an unbounded word, while the family in §5C contains a separate test for each surviving finite prefix. Choosing $y$ only after the proposed answer is essential to the longest-prefix proof. A fixed finite subfamily cannot make this particular argument when the attempt tree has unbounded finite heights.

**Why this is still short of a reversal.** An infinite strategy passing the tests on its own compact set of plays yields an open certificate and hence a finite winning restriction. Conversely such a restriction gives a strategy passing on its own plays. A single compact set need contain none of the positions that expose a false answer. The constant example in §2 already illustrates this. The compact sets in §5 combine positions chosen because they have the same color. They need not be compatible with any one public strategy. In the routing construction both players can avoid the displays used to enforce the coloring. No application of §6 currently bridges that gap.

A concrete next test is to seek a ZFC selection of a strategy directly, allowing its set of plays to omit the finite-prefix tests at which the proposed comparisons would fail. A first arithmetic target is a reduction of $\operatorname{Con}(\mathsf{ZFC})$ to $P$ over PA. Neither that reduction nor even independence from PA is proved here. Because one Woodin proves $P$, a PA reversal to consistency of that same one-Woodin theory is ruled out if the theory is consistent.

**Comparisons and project decision.** The closest project work is [the linked-reply game](../../../woodin/linked-replies/README.md). The earlier fold construction used idempotent maps on a chain to shrink a fixed succession of intervals. Here the ordered objects are trees, the maps need only preserve edges, and the question concerns how a strategy behaves on other possible plays. The finite task asks for no truth predicate, closure under set formation or embedding of a universe. There is no closed application operation on the answers or generator recursion resembling a Laver table. The one-Woodin upper bound is the substantive check against the upper benchmark.

The closest outside comparisons I found are [Taranovsky, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html), where the tests use an external adequacy notion, [Friedman, FOM 429](https://fomarchive.ugent.be/2010-June/014827.html), on downward relations and invariance of strategies, and [dichotomies for countably infinite dimensional analytic hypergraphs](https://glimmeffros.github.io/publications/infinitedimensional.pdf), on countable Borel colorability. The present statement has explicit finite tests and asks only for the outcomes of a single strategy. I found no priority result for this combination. The search does not establish novelty.

**Computation.** Run **python3 check-woodin-diagonal.py** with assertions enabled. Both colors pass the constant example. I compared a direct search of the choice order against a reduction using only first digits on 72 small cases. For $2\le k\le5$ and $k<N\le12$, the program checked 346 forbidden subsets and 964 selections of one member from each forbidden Blue set across 34 boards. It also checked 4,960 instances of the finite-prefix comparison and 24,576 digit and delay cases for clipping. The checks cover the examples and lemmas. They do not exhaust arbitrary public games.

**Decision — simplify and try to refute.** Keep the compact-family obstruction. The finite statement has enough moving parts to warrant simplification. The first task is to understand whether one compatible strategy can systematically avoid the compact families of tests. The finite and infinite arguments are proof drafts and have not been formally verified.
