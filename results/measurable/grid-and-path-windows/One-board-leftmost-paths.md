> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/One-board-leftmost-paths.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for the bounds stated under “Result and qualifications”. Three claims are checked by a second reader (Claude, claude-opus-5-6), for each fixed d: over PA, L_(d+1)^+ implies R(T_d); over PA, R(T_d) implies L_d; and d measurable cardinals with a Ramsey cardinal above them, or d+1 measurable cardinals, prove L_d^+. They assume sections 3 to 7 and 9 of Grid-measurable-reflection.md, which is a draft, and the upper bounds also assume two published theorems of Martin. The version with a side chosen for each play (§2) and the reductions in §7 stay draft. Changes at import: 1 link remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-lp-measurable-bounds-summary.md](../../../reviews/2026-12-31-claude-lp-measurable-bounds-summary.md), for those claims only.

# One board, one strategy, and the first surviving path

28 December 2026 · Paper proof draft · No Lean verification

## Result and qualifications

There is a one-board version of the grid investigation with the following proposed bounds. Let $T_d$ be ZFC with at least $d$ measurable cardinals, $T_0=\mathrm{ZFC}$, and $R(T)$ uniform arithmetic $\Sigma^0_1$ reflection, expressed by soundness for claims of halting.

For each fixed ordinary integer $d\ge1$, write $L_d$ for the game of §1 with $d$ consecutive grids, and $L_d^+$ for the version with a final A entry. I get

$$
\mathrm{PA}\vdash L_{d+1}^+\ \Longrightarrow\ R(T_d)\ \Longrightarrow\ L_d .
$$

The left implication works even for $d=0$, giving $L_1^+\Rightarrow R(\mathrm{ZFC})$. For each $d$ the lower bound uses only the truncations of **one fixed computable board**. For the plus version with $d$ grids, $d$ measurables with a Ramsey above them suffice. In particular if $T_d$ is consistent then $T_d$ proves $L_d$ and cannot prove $L_{d+1}^+$. In the other direction the plus game with an additional grid always implies the plain game by leaving the extra entries empty. Empty live responses cannot survive even one further round, and in a last round an arbitrary empty response of the chosen side suffices. This leaves a gap in the grid count.

This is a modification of the earlier problem. There is one bit-strategy commitment and no later registration. Keeper must find the first surviving path for each submitted play. Comparisons can include the same side and the same entry. We also require enough marked positions to recover an actual sequence in a weak arithmetic cut. Section 7 proves a finite implication from this game to the literal one-board restriction of the grid game. The reverse remains open here. I have no proof of the measurable lower bound for that literal restriction.

The lower proof uses the hierarchies and arithmetic soundness argument from [Grid-measurable-reflection.md, §§3–7](Grid-measurable-reflection.md). I give the changes below. The proof is for each fixed $d$. No uniform claim about nonstandard numbers of measures is needed.

## 1. Finite question

Fix $N>k\ge1$. A bit play is $x_1,y_1,\ldots,x_N,y_N$, A writing $x$ and B writing $y$. An entry specifies a tree of possible paths on each play. A path is a strictly increasing list of positions in $[1,N]$. The empty list is always allowed. Initial segments of allowed lists must be allowed. Whether a nonempty list ending at $t$ is allowed depends only on $x,y$ through $t$.

A board has these entries in order.

1. There are $d$ consecutive square arrays. In each array the entries are $(i,j)$, $0\le i,j<N$, in lexicographic order. Even columns belong to A, odd to B. A path at $(i,j)$ may use only positions $t>\max(i,j)$.
2. In the plus version there is one further A entry with no delay.
3. Last comes a B default with the single designated path $[1,N]$ and its initial segments.

A candidate is an entry and a path there. Compare candidates first by entry. At the same entry compare by the first position where their sets of marks differ, preferring the path that marks it. A comparison at cut $p$ uses only marks through $p$ to break a tie in entry. Different entries are always comparable. Equivalently, among paths from a single entry choose the earlier next vertex after the common prefix whenever that difference is already visible.

**Commit once.** Challenger gives one board. Keeper chooses A or B and publishes one bit strategy for that side, valid on every subsequent play. Set $p_0=k$.

In each of $k$ rounds with old cut $p$ take one action.

* Challenger gives a complete play consistent with that strategy. Keeper names a candidate of the chosen side on that play. Record it as live.
* Alternatively, Challenger takes a previously recorded live candidate and submits a candidate on that same play which precedes it at cut $p$. Either side is allowed. Record the challenger’s candidate as quiet.

Keeper then chooses $p<q\le N$ as the new cut. On every record made in a **strictly earlier round**, require

$$
|P\cap[1,q]|>p\quad\text{for a live path }P,\qquad
Q\cap(p,q]=\varnothing\quad\text{for a quiet path }Q.
$$

All records and plays are fixed permanently. Keeper wins by surviving the $k$ rounds. The assertion is that every $k$ admits some $N>k$ for which Keeper wins, with the board chosen after $N$. It is $\Pi^0_2$ by finite search.

For instance within one entry $(2,5,9)$ precedes $(2,7,8)$ at cut 5. At cut 4 the two paths still tie. A successful challenge means the earlier path must eventually stop making progress. Its later behavior is checked directly. The number-of-marks requirement for live paths is discussed in §4.

## 2. Why the upper argument works

In an infinite play the entry succeeds if its tree has an infinite branch. This is analytic. Take the side owning the first successful entry. That entry also has a unique lexicographically first infinite branch, found by successively taking the smallest next vertex that admits infinite continuation. For the default take all positions.

Suppose the infinite alternating bit game on a limiting board is determined. If Challenger wins for a fixed $k$ at arbitrarily large finite horizons, pass to a subsequence where the boards converge on each finite coordinate. Commit to finite truncations of the winning strategy for the limiting board. At each round pass to a subsequence fixing the type of action. On a new play pass to a convergent subsequence of the bit plays. Choose the first infinite branch at the first successful entry of that limit play. Use finite initial segments that grow along the subsequence. Every fixed finite piece is legal eventually by the defining prefix condition. In the default case use the whole finite path.

For an attack fix the earlier record and pass to a subsequence where the attacking entry is constant or the grid indices escape every bound. In the latter case the delay rule makes its limiting set of marks empty. In the former case pass to a limit of the marks. If this limit is infinite it gives an infinite branch on the old limiting play. Precedence in a different fixed entry persists. A same-entry comparison is witnessed by the already fixed cut $p$ and persists as well. Either case contradicts the earlier choice. Thus every limiting quiet record has only finitely many marks.

Take a fixed new cut beyond all marks of quiet limits including the newest one and far enough to include more than $p$ marks of every older live limit. All required checks hold eventually. Iterating for the fixed $k$ contradicts the finite counterstrategies. The proof needs the cut restriction on the first difference. Such an attack can converge to equality.

For $L_d$, both polarities have difference-hierarchy representations of length $\omega^2 d+1$. For B, use the complementary coanalytic tests, with odd first failure winning, and a dummy even position before the odd default. For A shift each row one column by a dummy and force failure at the even endpoint. For $L_d^+$ the B payoff already uses the extra even position and the odd default. A can be represented by shifting each row and the extra test, then forcing the default at the following even position. Both lengths are below $\omega^2(d+1)$. Apply [Martin, Theorems 5.2.32 and 5.3.12](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=254). For the latter use the indiscernible construction in §9 of the earlier draft with constants for all $d$ measures. A Ramsey above the $d$ measurables suffices to stretch the indiscernibles. The more immediate bound of $d+1$ measurables follows from Theorem 5.2.32 by padding past a forced failure.

**Control experiment.** Remove the initial commitment and let Keeper choose the owner of the live path separately on each complete play. Challenger may submit any play. ZFC now proves the result for each $d$, with the same ranking, tie-breaker, and score. The argument above simply chooses the first surviving branch separately for each limiting play. No determinacy theorem is used. This isolates one source of strength from the ability to ask about complicated trees.

## 3. One board for the lower bound

We will realize one fixed infinite bit game $H$ with the given priorities, using computable trees. The board has two preliminary choices to ensure that either committed side can be tested. Once the board is specified it never changes.

* If $x_1=0$, use $x_2$ to select the clock or the tree test for side B. A supplies the inputs to that test.
* If $x_1=1,y_1=0$, use $y_2$ to select the clock or the tree test for side A. B supplies the inputs.
* If $x_1=y_1=1$, ignore the two second bits and play $H$ from the next bits. If $H$ calls for B to move first, ignore a further A bit.

The preliminary tests concern a side $S$. Its opponent supplies the input bits from time 3. Put the test tree at a fixed entry of $S$, say $(0,0)$ for A or $(0,1)$ for B in grid one. For side B's clock put an always available dense A path in entry $(0,2)$, consisting of all positions from 3 on and its prefixes. All unused entries allow only the empty path apart from the B default. For side B's tree test there is no A path of positive length. For side A's tree test there will be an always available path at the A entry. No nonempty test path uses a time before 3.

### The clock

The opponent of $S$ writes $1^m0$ and then $m$ bits encoding $i<2^m$. Take $m\ge1$ for chosen inputs and allow $m=0,i=0$ for the empty block. Use the first bit $b$ of $S$ at the time strictly after this message. Until that bit is received all times from 3 on are marked. At that time and later mark exactly the times satisfying
$$ b=[i\le t]. $$
Allow initial segments of this increasing list of marks. This definition is causal even when the announcement is never completed.

Strictly, the initial segments of a final marked list are recognizable at their last vertex because all earlier marks are already determined. The input for $i$ ends at time $2m+3$ and the bit $b$ is at $2m+4$.

**The wrong side cannot take this branch.** Suppose the committed side controls the input stream and has chosen the clock branch against $S$. Use two plays agreeing until the answer bit and with opposite answers by $S$. If the message never finishes in time, use two copies of the same play. The two $S$ paths together cover every position from 3 on. The other side's only possible sustained live paths lie in later entries, so both $S$ paths can be attacked against those records. More explicitly, submit the two plays and attack the respective $S$ paths in two further rounds. Any empty live path already fails an inspection. Once both attacks are old the next nonempty window cannot avoid their union. This refutes the commitment whenever there are enough rounds. It also covers a message which finishes exactly at the horizon.

In the tree test the wrong side is excluded even more simply. For B's test A has no nonempty path. For A's test a fixed A path marking every sufficiently late time defeats the B default. Thus in a long winning game an A commitment has $x_1=1$. A B commitment must play $y_1=1$ when $x_1=1$. Every winning commitment gives access both to $H$ and to the clock and tree test for its own side. The ignored bits can be fixed to zero on the opponent's turns.

**Growth.** At a cut $p\ge32$ with at least eight rounds left choose $m=\lfloor p/4\rfloor$. The message and answer fit by $p$. Against a commitment to $S$ use its clock. A live reply to a play here must be a path in the test tree. On side B the only apparent alternative is the B default, but attacking it by the dense A path in the next round defeats it at the following inspection. Empty paths are also impossible.

The answer $b$ is fixed by the initial strategy and each input $i$ with the unused bits fixed. It must be 1 for $i=0$, or no fresh mark is available after $p$. If $i>0$ is the first zero answer, submit plays for $i-1$ and $i$ consecutively. Two further windows would each have to contain $i-1$, since each must see a mark at least $i-1$ and a mark strictly below $i$. This is impossible. The same argument can be applied to the internally least zero answer, since these are all evaluations of the one internal strategy. Thus every answer is 1. Submitting the maximum input first forces the cut after two rounds to reach at least $2^{\lfloor p/4\rfloor}-1$. The extra slack covers the possible attack on a default used in either play.

### The tree test

The input stream codes an arbitrary tree $D$ of finite sequences of natural numbers by membership bits in a fixed primitive coding. Close downward by requiring all prefixes in the input when accepting a node. The test entry represents paths in $D$ with one fallback path placed to the right of every genuine one. Use the following precise encoding to ensure that the time bound and the lexicographic order agree.

Use the code $c(\varnothing)=1$, $c(u^\frown n)=2^{n+1}c(u)+1$ (binary concatenation of $n$ zeros and a one). The code increases along each branch and strictly increases in the new child number at fixed parent. For a nonempty node $u$ use time $4c(u)+8$ as its vertex. At depth one the times would be unbounded, so put a common first vertex 3 before all genuine nodes. The fallback is the path $4,5,6,\ldots$. The genuine paths are the initial segments of
$$
3,\ 4c(u_1)+8,\ 4c(u_2)+8,\ldots
$$
with $u_j$ of length $j$, extending one another and accepted by the input through the corresponding time. Read the bit of address $h$ at physical time $h+3$. The root vertex 3 alone can always be allowed. Finite prefixes need not extend to infinite branches. These rules are causal. They also give elementary bounds on the codes of all tuples of bounded length and bounded entries.

## 4. The cut gives the leftmost path principle

Suppose PA with the one-board assertion fails to prove a given arithmetic $\Pi^0_2$ consequence. As in the earlier grid argument take a countable nonstandard model with a counterexample $a$ and use nonstandard $k>a$. Only a win on the single board of §3 truncated to its supplied horizon is needed. Run externally standardly many rounds, dovetailing every internal opponent bit word and every internal potential attack on every live record, and interleave clock jumps. Repeat each potential attack arbitrarily late so any comparison eventually visible is tried. Use filler plays for illegal attacks. Let $I$ be the numbers below some cut, and take as sets all restrictions of internal words.

The clock bound, iterated a fixed number of times for sufficiently large arguments, makes $I$ exponentially closed. It has no last point and contains $a$. Bounded computation on representatives gives bounded comprehension, and minimization below any counterexample gives induction for coded sets and bounded formulas. The committed bit strategy restricts by elementary addressing. All compatible plays in the cut arise by simulation against internal representatives of opponent words.

For each such play we have a live path of the chosen side. Its restriction has arbitrarily long finite enumerations in the cut, since each later inspection has more marks than the preceding cut. Thus its increasing enumeration is a total sequence there. The graph of that enumeration is obtained from bounded counting of bits through the proposed vertex. The indices of its entry lie in $I$ by the delay condition. These details explain the stronger score in §1. Mere unboundedness of a set of marks would leave an induction issue at this point.

No earlier candidate on this play can have a coded infinite path in the cut. Take its internal representative as a set of marks, and truncate before the first violation of legality in the internal play. Every prefix ending in the cut was legal, so this preserves the restriction. The entry or a fixed first difference witnesses precedence at all sufficiently late cuts. A fair attack would force its marks to be bounded. This is impossible. The same reasoning applies to the default.

Consequently in the tree test, whenever $D$ has a coded branch, a genuine branch is returned and it is the lexicographically least one. A genuine branch beats the fallback, and both beat the default when available. Coding and decoding use the increasing vertex codes. Before arithmetic comprehension is available, use this assertion only for competing branches whose initial segments of each length in $I$ have codes in $I$. For such a branch the set of its vertices is given by bounded comprehension, testing each decoded tuple against the branch graph. It is unbounded since every initial segment has a code in the cut. This provision avoids assuming that an arbitrary total function in a weak cut is bounded on each bounded interval. To decode a returned branch without yet assuming arithmetic comprehension, one can use the original internal list of marks as a table of successive vertices and read off the last labels. Its restriction is total on indices in $I$ by the live score. For any bounded tuple length the needed finite sequences are internally bounded by the corresponding last vertex in $I$.

Here are details for the base theory. The standard leftmost path principle is equivalent to $\Pi^1_1$ comprehension over $\mathrm{RCA}_0$ (see [Towsner](https://imsarchives.nus.edu.sg/oldwww2/events/2019/recur/files/towsner.pdf#page=33)). Rather than assume full $\mathrm{RCA}_0$ at this point, use the following direct steps.

* To obtain the range of an oracle-computable enumeration, consider the tree of tentative answers. Coordinate $n$ is either 0, claiming membership, or 1, declining to claim it. Immediately after a 0 supply a witness stage for enumeration of $n$, and after a 1 supply a dummy 0. Verify each pair by bounded computation, with a fixed two slots per index. All ones with dummy witnesses give a branch. The least branch claims every true membership, since any missed one could be corrected at its first bit, followed by its witness and a default tail. A finite initial segment through that bit is available by the preceding enumeration bound. The competing branches used here have the required coded initial segments since each is a fixed finite prefix followed by a default tail. This gives relative jumps and arithmetic comprehension by finite iteration, hence $\mathrm{ACA}_0$.
* For a sequence of trees $D_n$, interleave choices 0 or 1 for the indices and, for each 0, successive digits of a branch through $D_n$. At stage $s$ first choose for $s$, then write one digit for every $i\le s$ in order, with dummy digits for 1. Check the finite prefixes in each tree. This is a tree with a default branch. If the least branch skips an ill-founded tree $D_s$, preserve all its choices and witness streams for smaller indices, insert the given branch for $s$ and default on larger indices. This produces an earlier branch by arithmetic comprehension, a contradiction. The zero choices therefore give precisely the ill-founded indices. This yields $\Pi^1_1$ comprehension.

The main play hence has an actual winning bit strategy for $H$ in this cut. An infinite path in an entry means success, and the live entry is the first successful one. The conclusion is for this one game only. No determinacy scheme for arbitrary real parameters was obtained.

## 5. One fixed main game for several measures

The main change to the earlier lower bound is to put the sequences in consecutive blocks of rows and let B choose, at the very beginning, which failure to seek. This avoids passing a sequence as a real parameter to a newly registered game.

Work in the cut with $\Pi^1_1$ comprehension. Use $d+1$ grids and the extra A entry. B is player I and A player II. I first chooses a type $h\in\{0,\ldots,d\}$ and a bit $b$ using finitely many of I's bits, ignoring any interleaved II bits for the rules. Use a total decoding onto the available choices. Both players then code orders on subsets of the natural numbers in fixed recursive tracks, one order per player for each block, row and pair of columns. Use the even column to test whether I's order is malformed or ill-founded, the following odd column to test II's order. The first player to fail in this priority order loses the play, with ties lost by I.

On good orders take the supremum of all order types on both sides in each row. The row suprema in the first $d$ grids are sequences $s^i=(\rho^i_n)_{n<\omega}$ with limits $\kappa_i$ for $i<d$. Those in the final grid are $t=(\beta_m)_{m<\omega}$ with limit $\lambda$. Require strictly increasing sequences of limit ordinals, the first above $\omega$, and each new block starting above the previous limit plus $\omega$. If any requirement fails II wins.

For each $i<d$ use the external predicate on the coded hierarchy
$$
U_i(x)\ \longleftrightarrow\ x\subseteq\kappa_i\ \land\
(\exists r)(\forall n\ge r)\ \rho^i_n\in x .
$$
Build $M=M_\lambda$ by taking unions at limits and all definable subsets at successors using membership, the $d$ predicates $U_i$, and the canonical well-order by birth and least definition. Use the finite names of §5 of the earlier draft. Each name has a numerical shape and a finite list of ordinal labels below its stage. There is no predicate enumerating any of the sequences in the language of $M$.

A bad map for a sequence $u$ of limit $\nu$ is a total $f:\nu\to\nu$ with $f(u_n)<u_n$ eventually and $f(u_n)$ not eventually constant.

* If $h=i<d$, select the canonical first bad map for $s^i$ whose graph belongs to $M$. Test its actual ordered pairs, without assuming $M$ already satisfies set theory.
* If $h=d$, select the first bad map for $t$ definable with parameters in the auxiliary structure from §6 of the earlier draft. Its sorts include the coded ordinals below $\lambda$, natural numbers, members of $M$ and finite tuples. Include names, levels, the original predicates and their satisfaction relations, and the quantifier $D\gamma\,\varphi$ for eventual truth of $\varphi(\beta_m)$. Exclude all presentation addresses and the enumerations of the sequences. Order definitions by numerical code including the parameter shapes, then lexicographically by the finite list of ordinal parameters.

If no map is selected II wins. Otherwise, for the selected map $f$ and its corresponding sequence $u$, I wins exactly if
$$
(\forall n)\ f(u_n)<u_n
\qquad\text{and}\qquad
\bigl(f(u_1)>f(u_0)\ \longleftrightarrow\ b=1\bigr).
$$

**Legality of the final test.** On correct well-order inputs the remaining II-win condition is analytic. Use the calculation certificates of §§4–6 of the earlier draft. A real supplies comparisons of the orders, covered initial-segment representations of all suprema, the level calculations and coded satisfaction tables, and the result of the search. Local checks are arithmetic. All constructions are unique up to isomorphism by arithmetic transfinite recursion, first along the orders and then along the depths of the auxiliary formulas. There are only finitely many additional predicates. No truth predicate for the auxiliary language enters that same language. The computation is unchanged by finite prefix changes in any one sequence with a common tail and fixed limit. In particular the entire model is unchanged when the first terms of the block under attack are varied.

For precision about effectiveness, translate each fixed existential-real arithmetic test to a recursive tree by adjoining number-witness functions for its existential number quantifiers, and checking the universal number tuples by bounded dovetailing. A finite node only checks computations that have finished using available bits. An infinite branch gives all the checks, and arithmetic comprehension supplies Skolem functions in the reverse direction. Represent a tree witness of natural numbers by marks with gaps one larger than its digits, after the square's initial delay and the finite branch-selection prefix. At each mark check the tree node for the decoded digits and the corresponding play prefix. This is a legal finite rule using bounded simulations. Delay the first available mark until both the physical branch-selection bits and the square indices are known. The time of mark number $j$ is at least $j$ plus this initial delay, so the needed prefix of the underlying play is available. With the tests in §3 this gives a single fixed computable truncation scheme. The finite game as stated in §1 mentions none of these order or hierarchy calculations.

### Why I cannot win

Use the effective boundedness construction in §3 of the earlier draft with the coordinate index extended by the finite block number. For a fixed winning strategy and coded order $X$, outputs where all the relevant earlier opponent orders embed into $X$ form an analytic family of well-orders. For a II strategy include the current opponent order as well. The combined tree of membership witnesses and descents has a well-founded Kleene–Brouwer order giving a uniform strict bound. This works across all blocks at once. Iterating the operation of appending such a bound in blocks of length $\omega$ gives good endpoints, at which outputs have order type below the endpoint whenever the required inputs have a common bound strictly below it.

The fixed-point part of that construction, starting above any coded bound, supplies a good point $\theta$ with an increasing coded sequence of good points of type $\theta$ below it, then at least $\omega$ further good points. Run the construction successively $d+1$ times above the preceding block's supremum plus $\omega$. Every prescribed sequence of the indicated good points within the separated blocks is realized against the strategy by playing cofinal lists of smaller orders in the corresponding rows. Earlier blocks have a common bound strictly below the current point, earlier rows in the same block are bounded by the preceding point and there are only finitely many earlier current-row orders. This proves that the earlier argument still applies with the extra block index.

Suppose I wins. Fix II's dummy opening bits. This fixes the type $h$ and comparison bit $b$ before the order tracks. In the chosen block start with $\theta$ and continue through the next $\omega$ good points. Keep the other blocks fixed. A bad map must be selected. Removing finitely many initial terms or inserting good points below $\theta$ in that block leaves exactly the same selected map. If $b=0$, start instead at an adjacent increase, which exists since a nonincreasing sequence of ordinals stabilizes. If $b=1$, use any two increasing points from the long segment through $\theta$ as the first two terms and keep the tail above $\theta$. Winning forces $f$ strictly increasing and regressive on a set of order type $\theta+1$ ending in $\theta$. The first $\theta$ values would all be below $f(\theta)<\theta$. Both cases are impossible.

### What a II strategy supplies

Use a single common choice of separated good sequences against II. All types and bits for I are free. If there is a bad map of any type, choose that type, remove an initial segment of its sequence to have regression everywhere and choose the comparison bit accordingly. The other blocks can be preserved and the selected map is unchanged. This would beat II.

Hence simultaneously there is no bad map of any of the $d+1$ types. The final-block case is precisely the stabilization property needed in the earlier proof of ZFC. For the lower blocks we need normality only for graphs in the single final height $M_\lambda$. This is why no auxiliary height track or second registration is needed.

## 6. Reflection

Here are the remaining checks from the earlier argument, with the finite list of predicates.

1. Every auxiliary property stabilizes along $t$ by applying final-block normality to its indicator. Every auxiliary choice at $\beta$ coded by a natural tag and a tuple of labels below $\beta$ stabilizes as well. Fix the tag, including tuple length, then the coordinates by arithmetic induction. If cofinally often $M_\beta$ fails the Tarski–Vaught test for $M$, its least failure formula and parameter names eventually stabilize. A fixed witness is in a bounded level, a contradiction. Thus eventually $M_\beta$ is elementary for the full original language. Separation and Replacement follow by reflecting to such a level and defining the required subset or range at its successor.
2. If subsets of some $a\in M$ appear unboundedly late, take the least $b_\beta\subseteq a$ in $M$ outside $M_\beta$. Each membership bit stabilizes. Let $b_*$ be their auxiliary $D$-limit. Eventually $b_\beta\ne b_*$, since any occurrence of $b_*$ puts it in a bounded level. The first discrepancy in $a$ has a bounded name, so it stabilizes, contradicting stabilization of that bit. This gives Power Set. Canonical least choices give Choice, and the remaining axioms follow from the transitive hierarchy as in the earlier proof.
3. For each $i<d$, separation on the internal power set of $\kappa_i$ gives the set $\mu_i$ of subsets satisfying $U_i$. Their characteristic functions stabilize on $s^i$. Hence $\mu_i$ is an ultrafilter omitting bounded sets. For a sequence of members of length $\eta<\kappa_i$ in $M$, if the intersection fails to be large, map each missed point to the first failed index. Eventually regressive, this map would be eventually constant, contradicting membership of that one set. This proves completeness and hence cardinality of $\kappa_i$ by considering complements of singletons. The same stabilization gives normality. The $d$ cardinals are distinct by separation of the blocks.
4. The level construction gives satisfaction for the internal formula codes. The uniform arguments for the axiom schemes, induction on proof codes and agreement on the fixed arithmetic halting predicate give $R(T_d)$ in the cut. A counterexample to this fixed arithmetic $\Pi^0_2$ assertion survives from the ambient model by initiality and elementary coding. This contradicts the choice of $a$ in §4.

The chief remaining audit items are the common effective good-point construction and the uniformity of the hierarchy certificates for internal formula codes. This proof uses the corresponding arguments in the earlier draft and inherits their review status.

## 7. Relation to the original rules

Let $S_d$ denote the literal one-board restriction of the original grid game, with $d$ consecutive grids. Keep the earlier dispute-or-beat rule, ordinary window tests, and a single side and bit strategy. The following holds in PA with matching choice about the extra entry:
$$ L_d(2k,N)\ \Longrightarrow\ S_d(k,N). $$

For each grid table and play let a list of marks be allowed if a single witness word makes the table flash at every indicated time. This is a tree, and legality through the last mark needs only prefixes because every witness prefix can be completed. The grid delay is preserved. The permanent B entry uses the default.

Use the published commitment. For each original challenge, use one round to obtain a live candidate for the play. If its entry is earlier, take a common witness for all its marks and beat the opposing bid. For the default one could use any witness, though it is never earlier. Spend the second round on a filler play. If the live entry is later, attack it in the second round with the full set of opposing flashes and dispute. Entries have different sides and so cannot be equal. Use the cut after each pair of rounds. From the next pair on, the live score implies a fresh flash and a quiet attack stays dark. The initial gap is harmless because there is no first-round inspection of new records. If the requested opposed entry is the permanent B default, the live entry must be earlier. This proves the implication.

This direction transfers upper bounds to $S_d$. It does **not** transfer the lower bound from $L_d$ to $S_d$. In particular a reply that is earlier than one opposing bid need not be the first surviving path among all candidates on the play.

### What one ordinary grid board can pack without changing its scoring rule

Here is a separate finite reduction with no new path requirement. Give Challenger a batch of $m\ge1$ boards, each with just one A table and the permanent B default. Reveal all boards before Keeper must commit to a side and strategy for each. There are then $k$ ordinary challenges, each on any board, with the original common cuts. Put $h=\max(1,\lceil\log_2 m\rceil)$ and $D=h+1$. A win for $S_1(K,N)$ with $K\ge\max(4,k+D)$ suffices for this batch at horizon $M=N-D$.

Make a single board. B selects an index by its first $h$ bits using a fixed surjection. A chooses the role by $x_D$. For role 0 read original A and B at $x_{D+t},y_{D+t}$. For role 1 read original A and B at $y_{D+t-1},x_{D+t}$. Thus in role 1 virtual B supplies the original first bit immediately after seeing the role. Write $T$ for the selected original table, evaluated on the resulting play and the first $M$ bits of the bid word.

At physical time $D+t$ put the three outputs below. All three are dark through $D$. All other optional entries stay dark.

| Role | $(0,0)$ A | $(0,1)$ B | $(0,2)$ A |
|---|---|---|---|
| 0 | $T_t$ | 0 | 0 |
| 1 | 0 | $T_t$ | 1 |

The delay rule holds since $D+t\ge3$. Keeper must commit to virtual A. Indeed, given a virtual B commitment, fix the same initial A filler bits through $h$ and try the two roles. The index is the same. In role 0 the commitment gives a B strategy in the original bit game. In role 1 it gives an A strategy there. Play these against one another to obtain the same original play in both copies. In role 1 challenge the always-flashing third entry. The virtual B reply must be live at the middle entry, since disputing is impossible. In role 0 challenge the first entry with exactly the returned witness word. It must be disputed. The outputs coincide after $D$, contradicting the next common inspection.

With virtual A chosen, for each board choose its canonical index announcement and otherwise zero filler bits. The role and projected strategy are now fixed for that board. In role 0 challenge the permanent B default to force the live first entry. In role 1 challenge the middle B entry with the original opposing word to force a dispute, since the only earlier A entry is dark. Uninspected last-round choices may be supplied arbitrarily. Project cuts by subtracting $D$. The first projected cut exceeds $k$ and later windows match exactly.

Thus even the unchanged one-board grid can accommodate many independent simultaneous commitments at lower complexity. The bound is for a list size fixed before choosing the horizon. It says nothing about adding boards in response to newly revealed data.

### Why precommitting to every board at once fails

For a fixed horizon $N$ take the $N+1$ one-table boards $T_i(t)=[t\ge i]$, for $1\le i\le N+1$. With at least four rounds, simultaneous commitments have to give A to the first and B to the last. Somewhere $i-1$ got A and $i$ got B. In the first two rounds challenge the permanent B on the former and the A entry on the latter. Their two compulsory results are live beginning at $i-1$ and quiet beginning at $i$. Each of the next two disjoint intervals would have to contain $i-1$. This is impossible. This example also explains why allowing a fixed batch before choosing $N$ and demanding a simultaneous answer for the entire horizon-dependent library are different.

**Small checks.** I checked the tuple encoding for injectivity at the 19,531 nodes of depth at most six with digits from 0 through 4, and for child ordering at each such node. I also checked that $2^{\lfloor p/4\rfloor}-1>4p+4$ at each cut from 32 through 9,999 and the incompatible adjacent switches through horizon 15. These checks concern the elementary encodings and inequalities only.

## 8. Assessment

The new finite witness commits to one ordinary bit strategy, selects paths and compares earlier alternatives. There are no subsequent bit-strategy registrations. The literal single-board question remains open in this investigation. The additional demand of leftmost selection is substantial. Even a fixed tree test can take an arbitrary real from the play and recover a comprehension set. The control in §2 shows that this mechanism by itself, without a common winning side and strategy, is provable in ZFC.

The change from the earlier proof is also substantive. We use an extra block of priorities instead of a second determinacy assertion with a new real parameter. The result with two grids gives a measurable lower bound and the result with one plain grid gives a measurable upper bound. They do not establish strictness for deleting just the final A entry from this one-board variant. A clean next question is whether the leftmost requirement can be reduced to the original opposing-bid test.

The fixed board used in the proof was designed to witness hardness. Its final tree contains the calculations from the set-theoretic argument. It would be misleading to present that particular board as an independently motivated finite object. The general question in §1 is the candidate for assessment. Prior art includes the leftmost path principle, [Martin’s difference hierarchy and Exercise 5.3.4](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=271), and the earlier Replay Windows and grid proposals. No priority claim is made.
