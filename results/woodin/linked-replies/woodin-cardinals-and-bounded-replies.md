> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/woodin-cardinals-and-bounded-replies.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# One Woodin cardinal and a game of bounded replies

> **Reading note.** First draft. Here $F$ is the old single-tree question with several cuts. The [current definition](README.md) uses a list of linked plays. See also the [exact infinite calibration](LITERATURE.md#the-infinite-game-is-equivalent-to-lightface-determinacy).

Research note · 26 December 2026 · [Project agenda, Woodin](../../program/questions-by-cardinal/README.md#woodin)

**Result.** There is a short game with two hidden binary sequences and a final contest on a tree. At every completed public play somebody can defend. The assertion that a player can secure a defense in advance, for every parameter-free recursive rule, is equiconsistent over ZFC with **one Woodin cardinal**. The rule needs no outside promise that two tests are complementary or that a chosen family of samples is adequate.

**What happened on passing to finite games.** I let a defense reveal more of the tree when it uses large replies. This gives a standalone numerical question, an exact two-pass answer, and a negative result for the main goal. Even with unboundedly many passes the numerical assertion follows over PA from uniform arithmetic $\Sigma^0_1$ reflection for **PA itself**. The finite public game can be eliminated. The part that survives is an interaction between two attempts to defeat a defense.

I give proofs and finite checks below, without a priority claim. The distinction between the two results matters. The first uses infinite games. The second does not yield a Woodin consistency lower bound.

## 1. Benchmarks and choice of target

Write $W$ for ZFC plus the existence of one Woodin cardinal. The ideal finite target is a problem with a primitive recursive check that gives $\operatorname{Con}(W)$ or uniform arithmetic $\Sigma^0_1$ reflection for $W$ over PA. I found no verified example at that intersection in a targeted search of the determinacy, finite estimator, structural reflection, regressive Ramsey and concrete incompleteness literature. Here are the relevant positive results.

| Source | Actual result and limitation |
|---|---|
| [Bagaria and Lücke, *Patterns of Structural Reflection*, Theorem 1.28 and §7](https://arxiv.org/pdf/2210.07120) | Over ZFC, an uncountable $\delta$ is Woodin iff for every nonempty family $\mathcal C\subseteq V_\delta$ of structures of one type there is a cardinal $\kappa<\delta$ such that $\mathcal C\cap V_\kappa$ is nonempty and its product maps homomorphically to every member. The family has a common cutoff. These are infinite structures and products in general. |
| [Steel, *A stationary-tower-free proof of the derived model theorem*, Lemma 2.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf) | Given Woodin $\delta$, a family of fewer than $\delta$ many $\delta^+$-complete measures and $\gamma<\delta$, a prefix-preserving map to towers of $\gamma$-complete measures reverses well-foundedness, also in extensions by forcing of size below $\gamma$. This is a forward theorem. A useful supply of nonprincipal input measures is extra data. |
| [Taranovsky, *Finitistic Properties of High Complexity*, Definitions 6.3–6.4 and Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) | For sufficiently good estimators, each player tries to force a hit of their own color in every bag. Part (a) characterizes lightface projective determinacy. Part (b) treats real parameters. A given game is finite, but the quantifier over sufficiently good estimators uses infinite data. The proposed axiomatic equiconsistencies are conjectural. |
| [Neeman, *Determinacy in L(R)*, Corollary 6.10, Lemma 6.11 and Corollary 6.12](https://www.math.ucla.edu/~ineeman/detLR.pdf#page=55) and [Koellner and Woodin, *Large Cardinals from Determinacy*, Theorem 6.1](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=145) | The upper direction uses a collapse of one Woodin. The reverse direction gives a Woodin in $\mathrm{HOD}^{L[x]}$ for a cone of reals from lightface $\Delta^1_2$ determinacy in ZF + DC. These published arguments are the inputs to §3. |

**Why choose this game?** The [earlier permutation note, §5](../window-games/woodin-window-games.md) varies the number of levels to reach full projective determinacy. The new experiment fixes one quantifier pattern. It uses no measurable above the Woodin. In the familiar Martin–Steel bounds, $n$ Woodins with a measurable above give the corresponding $\Pi^1_{n+1}$ determinacy, and infinitely many Woodins suffice for projective determinacy. See [Martin, chapter 8, Theorems 8.2.9–10](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf). The proof below needs only the lightface result at one Woodin. Allowing arbitrary real parameters in the rules would change the upper-bound argument.

**Control for the other branch of the agenda.** The product characterization reflects a supplied predicate through one cutoff. In the forward proof a common $\kappa$ works for all target structures $B$, while the embedding $j$ can vary with $B$. The homomorphism sends $f$ to $j(f)(B)$. A literal finite replacement by an arbitrary list and a proper initial sublist fails even for directed cycles of distinct prime lengths. Every orbit in the product of the early cycles has length the product of their primes. A homomorphism into the next cycle would force its new prime to divide that length. Allowing the full list gives projections. The unrestricted finite version therefore does not distinguish strong from Woodin.

## 2. A public game followed by a private defense

Blue and Red alternate bits forever, Blue first. The resulting public sequence is $x$. Given $x$, there is a table of rooted trees $D(x,r,b)$, one for each pair of binary sequences $r,b$. A tree is a prefix-closed set of finite strings of positive integers containing the empty string. Its edges append the indicated integer. Membership is decided by one recursive rule, with access to the three sequences as oracles. Each decision halts and reads finitely many bits. There are no fixed real parameters.

In the tree contest Blue moves first. Players alternately follow one edge. A player unable to move loses. Infinite play is a draw. A **defense** is a strategy avoiding loss, including by drawing.

After the public play the proposed defender gets to see the opponent's entire sequence and then chooses their own sequence and a defense. Thus

- Red can defend $x$ if for every $b$ there is an $r$ for which Red can defend in $D(x,r,b)$.
- Blue can defend $x$ if for every $r$ there is a $b$ for which Blue can defend in $D(x,r,b)$.

The private choices can depend on the completed $x$. They are never revealed during public play.

**Question.** For every such rule, can one of the two players choose a public strategy guaranteeing they can defend afterward?

For a fixed $x,r,b$, at least one player can defend. Apply open determinacy to Blue's objective of making Red get stuck. Either Blue can do that, or Red can avoid it. Consequently for fixed $x$ at least one player can defend $x$. Indeed, a refutation for Red would give a single $b$ against every $r$, and a refutation for Blue would give a single $r$ against every $b$. The intersection cell is impossible. Both players may be able to defend.

The difficulty is whether a side can secure this before it knows $x$. In particular, the order of the two private choices is reversed when we switch the proposed defender. This makes pointwise coverage automatic.

## 3. Calibration of the infinite question

**Proposition.** Over ZFC the public game assertion is equivalent to the following statement about games with draws.

> For any disjoint lightface $\Sigma^1_2$ sets $P,Q$ of plays, Blue can force avoidance of $Q$ or Red can force avoidance of $P$.

Here $P$ consists of plays where Red loses and $Q$ of plays where Blue loses. Lightface means the definitions can have integer indices but no arbitrary real constants.

**Use the assertion about sets to solve the public game.** For a fixed tree, existence of a defense is analytic. Guess a strategy and check every finite play for failure. In the public game, Red's inability to defend says that for some $b$, for every $r$ and every proposed Red strategy there is a finite failure. This is lightface $\Sigma^1_2$. The same holds for Blue. The sets are disjoint by §2, so the displayed statement gives the desired public strategy.

**Use the public game to handle a disjoint pair.** By the recursive tree normal form, take trees $S(x,b)$ and $T(x,r)$ such that

$$
x\in P\ \Longleftrightarrow\ \exists b\ S(x,b)\text{ is well-founded},\qquad
x\in Q\ \Longleftrightarrow\ \exists r\ T(x,r)\text{ is well-founded}.
$$

This uses the $\Pi^1_1$ tree normal form after one existential real quantifier. See [Jech, Theorem 25.3](https://fa.ewi.tudelft.nl/~hart/set_theory/Jech/25-descriptive_set_theory.pdf#page=5). An integer sequence can be coded as blocks of zeros separated by ones, requiring infinitely many separators as part of the coanalytic test. Adjoin a root when needed.

Let Blue advance a path through $T(x,r)$ and Red a path through $S(x,b)$, independently. If $x\in P$, take a witnessing $b$. Red must eventually get stuck. Every $T(x,r)$ has an infinite path by disjointness, so Blue can continue for every $r$. If $x\notin P$, every $S(x,b)$ has an infinite path and Red can always defend. The symmetric argument handles $Q$. This even shows that restricting to contests on **two independent trees** suffices at the infinite level.

For these independent trees the information in a Red defense is particularly simple. It sends each node of $T$ to a node of $S$ at the same depth, taking each child to a child of the image of its parent. Different children may go to the same child. Blue's version first picks a child of the root of $T$, then sends $S$ into the subtree there. In finite trees with no bounds these questions compare just the maximum depths. A long enough single path receives the entire other tree. Finite exposure limits complicate this because the location of the path now matters.

The public binary game suffices for games on integers. Give the player currently coding an integer their successive bit turns until a separator appears. Ignore the other player's intervening bits. A permanent stall is a loss for its author. These changes preserve the pointclasses, and strategies transfer by fixing dummy moves and using the canonical codes.

**Theorem.** ZFC plus the public game assertion is equiconsistent with $W$.

*Lower direction.* Apply the proposition to complementary lightface $\Sigma^1_2$ sets. This gives lightface $\Delta^1_2$ determinacy. [Koellner–Woodin, Theorem 6.1](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=145) supplies the inner model of $W$.

*Upper direction.* The sets $P,Q$ can leave draws. Applying determinacy for complementary definitions directly would leave a gap. Work with a Woodin $\delta$, and let $g$ be generic for $\operatorname{Col}(\omega,\delta)$. In the ground universe build trees $U_0,U_1$ projecting to $P,Q$ in the extension. Use the recursive representations above, with a guessed witness and ordinal labels below the ground-model successor cardinal of $\delta$ decreasing down the corresponding tree. Every well-founded tree on integers in the extension admits such labels since the collapse preserves $\delta^+$ and makes it $\omega_1$. The codes for the defining formulas are in the ground universe.

Apply [Neeman, Corollary 6.10](https://www.math.ucla.edu/~ineeman/detLR.pdf#page=55) to $U_0$. In one case Red can avoid $p[U_0]$ in the extension. In the other case Blue has a ground-model strategy forcing $p[U_0]$ in the ground universe. That strategy avoids $p[U_1]$ even in the extension. Otherwise the ground-model tree of attempts to play against the strategy while witnessing membership in $p[U_1]$ would have a branch in the extension. Well-foundedness of a ground-model tree is absolute upward, so there would already have been a branch in the ground universe. The resulting witnesses to both projections would persist into the extension, contradicting disjointness there. This is the argument of Lemma 6.11 with only disjointness needed.

This works for all the lightface pairs in the same extension. It proves a relative consistency upper bound. It does not assert that an arbitrary strategy found after forcing was available beforehand. Neither direction here is an arithmetic reflection equivalence.

### How the defenses can be inspected using finite pieces

For fixed $x,b$, let a real code Red's chosen $r$ and the entire reply table. Form the tree of finite codes with no failure yet detected. At depth $d$ run the first $d$ checks for $d$ steps, deferring missing bits. Retain a prefix only if it and all its predecessors pass. Infinite branches are exactly the defenses with their chosen row, using a coding by integers that gives a total table on every infinite code.

A bar is any family of finite codes meeting every infinite code along its prefixes. There is a defense iff every bar contains some passing code. In one direction follow a defense. In the other, if no defense exists, the failing prefixes themselves form a bar. For a fixed bar, success is open in $(x,b)$. Compactness of the opponent's binary sequence space and of plays compatible with a fixed public strategy gives a finite subfamily covering them whenever the strategy succeeds. This explains why finite menus arise. The unrestricted quantifier over bars is still infinite.

Replacing the bars by any fixed countable list per rule, with success on each test open in $(x,b)$, loses this calibration. For each test, universal quantification over $b$ preserves openness by compactness. Thus passing the whole list is $G_\delta$ in $x$. If the tests accept all genuine defenses, the two resulting payoffs cover all plays. Ordinary Borel determinacy applied to one payoff suffices. See [Martin, *Borel determinacy*](https://doi.org/10.2307/1971035). This observation concerns the pointwise payoffs. It does not bound the strength of an additional numerical rate of convergence.

## 4. A finite question about replies

Fix positive $k,h$. How large must $N$ be for the following to hold on **every** finite game tree of depth at most $2N$, with edge labels in $\{1,\ldots,N-1\}$, distinct at each node?

Pick the defender, either first or second player. Pick a schedule

$$
k=s_0<s_1<\cdots<s_h=N.
$$

The other player attacks. The size of the attack so far is the maximum of the number of attacking moves and their labels, initially zero. Only attacks of size at most $s_{h-1}$ are allowed. When the size first fits under $s_i$ (least such $i$), the defender must reply along a legal edge labeled **strictly below** $s_{i+1}$. This includes the opening move when the first player defends. Every later move of the defender must obey the cap determined by the entire attack prefix. If the attacker has no permitted move, the defense succeeds. If a required reply is unavailable, it fails.

Can the chosen player defend against all permitted attacks with that schedule? Let $F$ say that **for all $k,h$ some $N$ works for every tree**, with the player and schedule chosen for the tree. Finite backward induction checks a witness. The assertion has form $\Pi^0_2$.

**Where the questions come from.** Equivalently, start with all attack strings of size at most $k$ and write one consistent reply table against them. Expand the tested size to at least one more than both the old size and the largest reply used. Extend the same table. Do this for $h$ passes with final reply bound $N$. Unreachable histories create no obligations. A schedule records the successive bounds. One may always take the least possible intermediate bound for a given successful table, since reducing the size tested on a pass can only reduce the replies needed there.

**Worked example.** Start at $k=1$, take two passes, and give the first mover a choice of edge 1 or 3. After 1 the only continuation is 3 and then the game ends. After 3 the continuation is 3 followed by 1. At $N=5$ a cut $m=s_1=3$ defeats both defenses. The first defender can open only with 1, after which the attacker plays 3 and wins. The second defender loses immediately to 1 because a reply of 3 is too large. Change the cut to 2. Now the first defender opens with 1 and no attack is allowed there. With cut 4 the first defender can open with 3 and finish with 1.

**Two controls.**

- With one pass, $N=k+1$ works. This is ordinary finite play with both sides able to use all the small labels until attack depth $k$. If two attackers could force failure, play them against each other. All moves would fit as replies, which is impossible.
- With two passes, replacing the strict reply cap by an inclusive one makes **every** common cut work for at least one side. Both attackers would use labels at most the cut, all of which the other could accept. Strictness is the point at which a large reply can create an extra demand.

### Why restoring the public game does not restore its strength

Take any finite public game of perfect information. Each outcome supplies a nonempty finite table of contests indexed by $r,b$, with the same $k,h,N$. Use the private quantifiers of §2, now permitting the defender to choose their schedule and their tree strategy after seeing the outcome and the opponent's index.

**For each fixed triple $k,h,N$, the resulting universal public assertion is equivalent over PA to the single-tree assertion.** If every cell admits a defense on at least one side, the intersecting-row argument of §2 covers every outcome. Apply backward induction to Blue's covered outcomes. If Blue cannot force them, Red can force their complement. Conversely use a constant public game with a one-cell table. Even the least universal $N$ is unchanged.

This includes arbitrary dependence of a tree on public play. It includes any method of generating more demands from replies that is wholly evaluated at one terminal outcome and one pair of indices, provided the local rule gives that same coverage. The public strategy cannot add strength there.

## 5. Exact solution for two passes

Define two sequences for the given $k$,

$$
u_0=0,\quad v_0=1,\qquad
u_{d+1}=1+v_d+(k-1)u_d,\quad v_{d+1}=1+ku_d .
$$

**Theorem.** The least universal bound is $N(k,2)=k+2+v_{2k}$. Moreover $1+v_{2k}$ is the least number of distinct candidate cuts in a fixed menu sufficient for every tree, with the final cap above all of them.

| Initial size $k$ | Most cuts that can all fail on one tree | First universal $N$ |
|---:|---:|---:|
| 1 | 3 | 6 |
| 2 | 21 | 25 |
| 3 | 547 | 552 |
| 4 | 34,953 | 34,959 |
| 5 | 4,069,011 | 4,069,018 |

**Proof.** Call moves in the first $k$ turns of their own player with labels at most $k$ small. Work down the tree of histories in which only small moves have occurred. Its depth is at most $2k$. At a node write $L$ for the set of cuts $m$ at which the mover can win as attacker and $R$ for those at which the other player can win as attacker. Attackers aim to force failure of the designated defender. A bad cut belongs to $L\cap R$. Each of these is a separate game, so both attackers can win at the same cut.

Let $t$ be the least cut at which the mover can win as attacker by starting with a non-small move. Use $+\infty$ if there is none. Then $R$ has no cut $n>t$. In fact, the mover's first non-small attack at $t$ has label at most $t<n$, and its subsequent replies from the opposing attacker are unrestricted below $N$. The attacker's own subsequent labels remain at most $t$. Playing the two winning attacks against each other would therefore be legal until one failed. The finite length precludes this. A move can be non-small because of its depth alone, which gives the same argument.

For each small child $i$ use $L_i,R_i$ at the child. We have

$$
L\subseteq [t,\infty)\cup\bigcup_i R_i,\qquad
R\subseteq (-\infty,t]\cap\bigcap_i L_i .
$$

In the second inclusion every small edge must be answered since it fits below every cut. Conversely, for constructions we can realize equality in both inclusions by adding just one extra edge of label $t$ leading to a leaf, for any desired admissible cut $t$.

Here are three capacity bounds for any nonempty set $S\subseteq L\cap R$ with at most $d$ small plies left. All extra cuts mentioned below are admissible.

1. In general $|S|\le w_d=\max(u_d,v_d)$.
2. If $L$ also contains a cut below $\min S$, then $|S|\le u_d$.
3. If $R$ also contains a cut below $\min S$, then $|S|\le v_d$.

At $d=0$ only $t$ can be bad and there is no smaller cut in $L$ when it is bad. For the induction, apart from the possible point $t$, assign each member of $S$ to a small child whose $R_i$ contains it. Every child has $S\subseteq L_i$. Observe that $u_d-v_d=(-1)^{d+1}$.

- For bound 3 every child has the extra lower cut in $L_i$, so the total is at most $1+k u_{d-1}=v_d$.
- For even $d>0$ the general bound is $1+k w_{d-1}=v_d$. For bound 2 one child must have the extra lower cut in $R_i$, hence the total is at most $1+v_{d-1}+(k-1)u_{d-1}=u_d$.
- For odd $d$ at most one child is assigned $\min S$. All others with assigned points have the extra lower cut $\min S$ in $L_i$. The total is at most $1+v_{d-1}+(k-1)u_{d-1}=u_d$, giving both bounds 1 and 2.

For sharpness construct two types of subtrees on any consecutive block of the ordered menu. Type U covers $u_d$ bad cuts with $L$ containing the entire menu and $R$ containing the block. Type V covers $v_d$ bad cuts with $L$ containing the block and all later cuts, and $R$ containing the block and all earlier cuts. At depth zero V is the single terminal edge at the specified cut. Omit empty U blocks.

Use the last cut of the block for the terminal edge $t$. Partition the preceding cuts in order. For V use $k$ children of type U. For U use first a child of type V and then $k-1$ children of type U. Label the child edges with distinct small labels. The displayed equalities give the two claimed properties by induction. In particular the first V child in U supplies $L$ at cuts earlier than the block. All small edges occur in the first $2k$ plies, where they are legal for either role.

At the root use V with $d=2k$. For a shorter menu, append formal larger cuts, perform the construction and delete the extra terminal edges with labels exceeding the original largest cut. This preserves both attack properties on the retained cuts because the removed edges were unavailable as attacks and as small-stage replies. Thus precisely $v_{2k}+1$ candidates are needed. There are $N-k-1$ possible cuts. This proves the formula. $\square$

## 6. Arbitrarily many passes still have a low upper bound

Write $\mathrm{KM}$ for the Kanamori–McAloon finite regressive Ramsey theorem. For each arity and target size there is a finite interval on which every coloring of increasing tuples by integers strictly below the first entry has a subset of the target size on which the color depends only on the first entry. One can start the interval arbitrarily late by asking for extra points and discarding an initial segment. See [Friedman, *Finite functions and the necessary use of large cardinals*, §1, Theorem I and Lemma 1.1](https://www.maths.tcd.ie/EMIS/journals/Annals/148_3/friedman.pdf#page=9) for the PA equivalence to 1-consistency of PA.

**Theorem.** $\mathrm{PA}\vdash\mathrm{KM}\to F$. For fixed $h$, PA proves the assertion for all $k$. I do not know whether PA proves $F$ with variable $h$.

### A finite coloring observation

We will need to stabilize whole tables. Suppose $r\ge1$ and for $x<y_1<\cdots<y_r$ an entry $f(x;\vec y)$ takes fewer than $2^{2^{x^5}}$ values, coded by integers starting at zero. For sufficiently large starting $x$, ordinary KM of arity $1+4r$ provides an arbitrarily long set on which the entry depends only on $x$.

To see this, for each $x$ group the next $4r$ arguments into four consecutive blocks of length $r$. Look at the four corresponding entries. Color first by the three consecutive comparison signs. If the entries are strictly monotone, let $d_1,d_2,d_3$ be the highest differing binary bit positions between successive entries. Record the two consecutive comparison signs of the $d$'s. If they too are strictly monotone, form the two successive highest differences $e_1,e_2$ of the $d$'s and record both their comparison sign and their highest differing bit position.

Successive highest differences in a strictly monotone triple of integers are distinct. At the highest differing bit the middle number would otherwise have to have two different bits. Thus all operations just specified are defined. The $d$'s are below $2^{x^5}$ and the $e$'s below $x^5$. The number of colors including the signs is $O(1+\log x)<x$ for sufficiently large $x$.

On a min-homogeneous set, take any five disjoint consecutive-in-order blocks after $x$, allowing gaps. The first four and last four have the same color. The signs force all five entries equal or strictly monotone. In the latter case the four $d$ values must be strictly monotone as well. The last sign forces the three $e$ values to be strictly monotone, yet their two successive highest differences agree. This contradicts the binary observation above. Two arbitrary blocks can now be compared with four common later blocks. Trim $4r$ points at the end. This proves the observation.

### Making two attempted refutations interact

Take $r=h-1>0$. If every defense fails on a tree, for every schedule and for each choice of attacker fix a winning attack by backward induction. The attacker moves in the same physical seat throughout its own game. Its goal is to force the other player to have no permitted reply. We will make one such attack from each seat play against the other, choosing their schedules as we go.

For a marker $x\ge \max(k,h)$, record the following finite table using an increasing $r$-tuple of later numbers.

- For each seat, take every possible initial segment of its $r$ internal cuts whose entries are at most $x$. Complete it using the needed number of entries from the beginning of the later tuple. The final bound is always $N$.
- For each such schedule and each history of length at most $2x+2$ with labels at most $x$, record the prescribed next attack move in the relevant seat. Use separate symbols for undefined and for an answer exceeding $x$. Extend strategies arbitrarily off their legal histories, using the undefined symbol where needed.

There are at most $2^x$ cut prefixes, at most $(x+1)^{2x+3}$ histories, two seats and $x+2$ entry values. The table fits the preceding observation for large $x$. Choose $N$ greater than a KM interval sufficient to leave at least $3r+2$ points after trimming, all above $k,h$ and the coding threshold. This choice precedes the tree. On the resulting set, with a fixed marker $x$ and assigned cuts at most $x$, the truncated prescriptions are independent of how one completes the remaining cuts from later points. Completions may always be padded to $r$ points.

Start with the least marker. Each seat has assigned just $s_0=k$. Maintain these properties.

1. For each seat the size of its own attacks so far is at most its last assigned cut. The next cut, or $N$ if there are none left, exceeds the current marker.
2. The history is consistent with both chosen attacks for all allowed later completions. Its labels are at most the marker.

At a turn consult the stable prescription for the seat about to attack. If its next attack size fits the last assigned cut, play it. The other seat can legally receive this as a reply because its next reply cap exceeds the marker.

If the next attack size would exceed the last assigned cut, assign the next unused marker as a new cut to the moving seat only. Advance the common marker to that point. Recompute the proposed move. The old table guarantees that every completed history is preserved. It also guarantees that the current proposal still crosses the **old** cut, even when its exact label was hidden by the overflow symbol. Repeat until the proposed attack fits. If all internal cuts have been assigned, a winning attacker must make a permitted attack, so the process stops.

Here is the detail that ensures the next reply cap is indeed unassigned. When a seat assigns a new cut, its pending move still crosses the preceding cut under every remaining completion. After that move, the least assigned cut covering the attack size is the last one assigned. The size never falls. Before any new cut is assigned the same fact holds with $s_0$. Thus neither seat ever has to absorb a response using a cap already consumed by this procedure.

At most $2r$ markers are added. There are enough later points for all completions. The history length fits the table since each seat's own move count is bounded by the marker. A winning attacker always has a legal continuation against legal replies. The procedure would therefore continue beyond the finite tree, a contradiction.

All choices after KM are finite searches and the estimates above use elementary arithmetic. This gives the stated PA reduction. For fixed $h$ the arity is fixed, so the fixed-arity part of the cited lemma suffices. For variable $h$ it follows that

$$
\mathrm{PA}\vdash
\mathrm{RFN}_{\Sigma^0_1}(\mathrm{PA})\longrightarrow F.
$$

In particular, if $W$ is consistent, PA cannot prove $F\to\operatorname{Con}(W)$. Otherwise $W$, which proves the displayed antecedent, could prove its own consistency. The same exclusion applies already with ZFC in place of $W$ under its consistency. The much weaker bound is a reason to stop pursuing a Woodin reversal for this rule.

## 7. What actually changes when replies set later tests?

Consider two remaining contests following different histories. In both, the first mover can play 1 or 3. The reply to 1 is 3 and ends play. After opening 3, the only reply is 3, followed by 1 in contest A and **no** further move in contest B. On the one-pass test with $k=1$ and final cap 5, the only possible attack by the first player is 1. For an attack by the second player, neither opening allows a reply by the attacker of size one. Thus exactly the same initial defense choices work, in both seats. On two passes with cut 4 the first player can defend A by opening 3 and then playing 1. In B both openings allow a terminal 3 by the second player. This distinguishes agreement on present tests from agreement on every continuation.

There is a stronger failure if we choose one common cut **before** the public game. Let $k=1$, $h=2$, $N\ge4$. Let Red alone select $b\in\{2,\ldots,N-1\}$ during public play. The legal complete paths of the resulting contest are

$$
(1,b),\qquad (b,b,1).
$$

Blue moves first. In unrestricted play Blue always wins by opening $b$. At cut $m$, Red can never defend. If $b\ge m$, Blue attacks with 1, which requires a reply below $m$. If $b<m$, Blue attacks along the second path. Blue can defend exactly when $b\ne m$. For $b<m$ open $b$ and finish with 1. For $b>m$ open 1 and Red cannot attack. For $b=m$ the only permitted opening is 1 and Red can end the game with $m$. Thus Red can refute every single preselected cut, and two distinct cuts always suffice in this example. This is a change in the information available to the defender even when the full game has the same winner on every play.

**The next question.** Look at the strategy's entire set of compatible plays. A test on one play can determine which other play must be tested next. A good experiment must retain the requirement that one strategy answer them both, while explaining why these tests are warranted by genuine infinite defenses. Merely giving each play every finite test in a fixed list runs into §3. Imposing one common scale runs into the explicit counterexample above. A first falsification test for a proposed rule is to replace the public game by the one-cell game of §4 and check whether the least bound changes.

## 8. Checks and scope

The companion Python script constructs the extremal examples for $k=1,2,3$ and checks both attackers by direct finite minimax at all 571 candidate cuts on the three last bad boards. It also enumerates 112 small spaces of possible pairs of attack sets up to coordinatewise inclusion, compares two finite solvers on 12,540 instances, checks the common-cut counterexample through $N=24$, and checks the coverage argument on 19,767 abstract tables of orders one through three. It tests the coloring observation on all 100,000 sequences of five table codes from 0 through 9. The profile enumeration uses the threshold reductions of §5. It is exhaustive for the specified reduced spaces, not for all labeled trees of an arbitrary size.

The script does not formalize the infinite argument, the PA reduction, or the general extremal proof. The use of determinacy, tree normal forms and min-homogeneity draws on the sources given above. The game formulation, transfer arguments and finite calculations are research drafts. The project question of a natural, self-contained finite statement calibrated to one Woodin remains open here.
