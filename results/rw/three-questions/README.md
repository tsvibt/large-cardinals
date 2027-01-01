> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 8 links remapped; working-process remarks restated or cut. Not peer reviewed.

# Replay Windows with three colors

> **Start with [Three Questions and Irrelevant Arguments](STATEMENTS.md)** for the two complete statements, their shared rules and a worked example of each. [Finite reductions](QUESTIONS.md) gives the equivalences to Replay Windows and a linear algebra formulation. [Even symmetric questions suffice](SYMMETRY.md) answers the row-permutation question left open in the matrix checkpoint. [Precision and hidden strategies](PRECISION.md) gives algebraic alternatives and a remaining gap. [Checks](questions-check.mjs) cover the local constructions.

> **[How Three Questions comes from Woodin cardinals](WOODINS.md)** explains the changing referee, the connection between infinite row games and projective determinacy, and the direct compactness argument for the finite game.

> **Matrix checkpoint.** [One column](MATRIX.md) uses a four-coloring of binary matrices. You only choose rows to append. At the end one column must work for all the complete matrices taken by the opponent. It includes the reductions and the elementary three-color control.

> **Intermediate formulation.** [Three colors, three levels](UNIFORM.md) uses one fixed coloring and one parity for all plays. Each move offers a maximal homogeneous set in the binary prefix graph. The note gives the two finite reductions, two sharp elementary special cases and a formulation without players. The earlier version below allows different parities and adaptive colorings, so two levels suffice here.

27 December 2026 · [Current RW reference][rw] · [Project criteria](../../../method/criteria.md) · [Small checks](check.mjs)

**Can you keep two common levels at which the number of possible colors has the parity you chose?**

I get an equivalence to the single diagonal Replay Windows sentence by finite strategy transformations. This is a paper proof. The new reductions have not been checked in Lean. The main simplification removes the online clock, the labeled output streams and the prefix condition on the opponent's tables. One parity does all three jobs of choosing moves, pruning the tree and scoring.

## The finite question

Fix $k,N\ge 2$ and put $X=\{0,1\}^N$. For a three-coloring $c$ of $X^k$ and $x\in X^k$, let

$$
P_t(c,x)=\{c(y): y_i\upharpoonright t=x_i\upharpoonright t\text{ for every }i\}.
$$

A three-coloring may use fewer than three colors. The set $P_t(c,x)$ consists of the colors still possible if one reads just the first $t$ bits of every word. Always use the **whole** colored product in this definition.

Play $k$ rounds. All positions start at 1.

1. Your opponent gives a three-coloring of $X^k$. Choose **odd** or **even** for this coloring. In the binary tree of first words, keep just one child of your choice at each split whose next bit has your parity, and both at the other splits. Mark the surviving words as one-term tuples.
2. Your opponent picks any marked incomplete tuple on any coloring. Complete it in order. You choose the words in positions of your parity for that coloring. Your opponent chooses the others. Mark every nonempty prefix of the completed tuple.

All choices are public. Each coloring has its own marks, even on a repeat. Old marks stay.

**Three colors.** For every $k\ge2$, is there an $N$ for which you can guarantee **two distinct levels** $t\in\{1,\ldots,N\}$ such that, at each of them, $|P_t(c,x)|$ has the chosen parity for **every** marked complete tuple $x$ on **every** coloring $c$?

The same two levels work across the whole play. They may depend on the play. The first word is pruned once per coloring. All later words are chosen whole. Only marked full tuples are scored.

**Small example.** Take $k=2$, $N=4$. Write the first word as $w$ and the second as $z$. Color a pair red if $w_2=0$, blue if $w_2=1$ and $z_4=0$, and green otherwise. Choose Even and retain $w_2=1$ everywhere. The four palette sizes on every resulting tuple are $3,2,2,1$. Red is still possible at depth 1 in the ambient product. If the next board is constant, choose Odd. Levels 2 and 3 work whether the second completion uses the old board or the new one.

## What changes the answer?

| Rule | Result |
|---|---|
| Ask for one common level | $N=2$ suffices at every $k$, with any number of colors. |
| Use only two colors | $N=2^k+1$ suffices, even for two adjacent levels. |
| Three colors and two common levels | Equivalent to RW. |
| Require $k$ consecutive levels with every tested palette unchanged on the entire block | Still equivalent to RW. |
| Permit any prescribed finite number of colors $a(k)\ge3$ | Same result for a PA-provably total bound, with the same stronger block conclusion. |

For one level, fix it beforehand. On each coloring use backward induction in the finite game where Odd and Even alternate bits of the first word, then Even chooses word 2, Odd word 3, and so forth. The winner is the parity of the palette size at the fixed level. Take the winning side, prune by its strategy, and use that same strategy for every continuation. Any marked prefix on this coloring remains compatible with it.

For two colors, keep an interval of feasible levels, initially $[1,N]$. On each new coloring solve that same finite game at a median of the interval. A win for Odd means one color remains, so retain the upper half including the median. A win for Even means both remain, so retain the lower half including the median. In each case every outcome consistent with that strategy works on the retained half. The interval has at least two levels left after $k$ decisions. Both proofs are elementary.

**The first new phenomenon at three colors** is $3\to2\to1$. Even can win on a bounded interval. Odd can require either side of that interval. A median win no longer provides a half to keep. The reversal below uses exactly this phenomenon.

## Reference game and size bounds

Use the [registration version $Q$][num] of RW. Write $q(d,k,n)$ for its finite win. In each of $k$ rounds the opponent submits a table $R(x,y,z_1,\ldots,z_d)$ taking $n$-bit words to one $n$-bit word. Bit $i$ uses only input prefixes through $i$. Keeper picks A or B and publicly commits to a strategy for that side of $x_1,y_1,\ldots,x_n,y_n$. The opponent may start any registered table on any compatible bit play, or resume any past play just before a whole-word move, retaining its prefix. The $z$'s are chosen whole in order, A first, alternating. Keeper plays the designated side. All prefixes stay available. A choice beyond the retained prefix may be made afresh.

Starting at $p_0=k$, Keeper chooses increasing cuts $p_j\le n$ after each play. In $(p_{j-1},p_j]$ **every strictly older** A result must have a hit (a 1) and every strictly older B result must have none. Call them live and quiet. The single sentence $Q$ asks for $q(k,k,n)$ at some $n>k$ for each $k\ge1$.

Let $C(k,N)$ denote the three-color test. The main finite implications are

$$
\begin{aligned}
 q(K,K,N)&\ \Longrightarrow\ C(k,N)
 &&(K=k+2(2k+1),\ k\ge2),\\
 C(L,N)&\ \Longrightarrow\ q(k,k,\lfloor N/2\rfloor)
 &&(L=k(k+7),\ k\ge1).
\end{aligned}
$$

The second bound is deliberately loose. Both arguments are finite inductions with bounded tables and histories. In particular they give the equivalence over PA for the direct finite minimax codings. The [existing simulations][sim] between $Q$ and RW are the link to the original question. The repository separately distinguishes mathematical equivalences checked over the naturals, internal derivations for specific proof codes, and external inputs to the Woodin comparison. No new internal Lean derivation is claimed here.

### From Q to three colors

On each of the first $k$ rounds, submit as the row of a $Q$ table

$$
r_t=[\,|P_t(c,w)|\text{ is odd}\,].
$$

Here $w_1$ interleaves $x_1,y_1,x_2,y_2,\ldots$ up to length $N$, and $w_i=z_i$ for $2\le i\le k$. Ignore $z_1$ and the rest. The resulting table is causal. Given the coloring, the first $t$ bits of the inputs determine every prefix needed to calculate the palette. A plays the odd positions, B the even ones. Prune according to the public bit strategy.

To complete from a marked first word, extend the interleaved bits compatibly to a full bit play. Simulate the ignored first word and continue. To resume a longer marked tuple use a stored play realizing it, immediately before the next required move. Complete ignored moves arbitrarily on the opponent's side. The simulated Keeper supplies its own moves. Every new marked prefix now has a representative. An ignored move can be kept as part of that representative. If there are multiple representatives, any one suffices.

Play $2(2k+1)$ more dummy rounds, grouped in adjacent pairs. All $k$ real results are inspected throughout. On each completed tuple the palettes decrease by inclusion and change at most twice. Across all tuples there are at most $2k$ changes. Hence some pair of consecutive inspection intervals has **no** change for any tuple within their union. This union has at least two consecutive levels. Every live row hits it and every quiet row misses it. Constancy makes every level of the union good.

For $a$ colors and a block of $b$ consecutive levels, use $k+b((a-1)k+1)$ rounds. This proves the stronger versions in the table. Restrict to three of the colors for the reverse implication.

### Realizing a prescribed number of colors

Consider the tree obtained by reading a column of all $L$ bits at a time on $X^L$. Each node has $2^L\ge4$ children. Assign a number in $\{1,2,3\}$ to each node, nonincreasing down the tree and 1 at every leaf. **There is a leaf coloring realizing exactly these numbers as palette sizes.**

Give the root the requested number of colors. At a node with $s$ colors, give child $j$ its requested number of consecutive colors in cyclic order, starting at $j\bmod s$, numbering children from zero. Each child receives a subset and the children cover the parent's palette. Continue to the leaves and read off their unique colors. Induction back up proves the claim.

In particular, the opponent can make the even levels on a branch start when a marker appears and stop at the next event. The construction only needs the requested sizes to be determined by the prefix at the node.

### From three colors to Q

Fix $k\ge1$. Use the winning strategy for $C(L,N)$ with the **even** number $L=k(k+7)$. Write $n=\lfloor N/2\rfloor$. After any partial play there are still at least two levels correct on all completions so far, since the winning strategy can finish the play. Let $S$ be the set of all such currently correct levels **strictly below $N$**. Thus $S$ is nonempty and only shrinks. We never need level $N$ in this set. The argument excluding Even on the auxiliary coloring uses the original two levels from $1,\ldots,N$.

**Advancing the lower bound.** On an auxiliary coloring let $b$ be the first 1 in the last word, or $N$ if absent. Request size 3 before $b$, 2 at $b$, 1 after $b$, always overriding the size at level $N$ to 1. Use 3 at the root. These requests are prefix determined. Even is impossible on the first completion, since at most one level is even. Thus Keeper must choose Odd and we control the last word. By completing with $b=j$ we exclude level $j$. Retain the prefix just before that word for further uses. We can therefore advance a known lower bound $j$ for $S$ to $j+1$ in one round. The invariant that $S$ is nonempty rules out running out of space.

Use $2k-1$ rounds of this kind, with $b=1,\ldots,2k-1$, beginning with the first completion. Unused registrations get arbitrary filler colorings. Now every $t\in S$ satisfies $2k\le t$. This initializes the invariant $2p\le t$ for the simulated cut $p=k$.

**Encoding one table.** For each incoming $Q$ table, submit a coloring on $L$ words. The odd and even bits of word 1 through position $2n$ are $x,y$. Ignore word 2. The first $n$ bits of words $3,\ldots,k+2$ are $z_1,\ldots,z_k$. Use the last word for $b$ as above. Ignore other coordinates. Let $r$ be the output of the submitted table on these inputs. At physical levels $t<N$ request

$$
h_t=
\begin{cases}
3 & t<b,\\
2 & b\le t\ \text{and there is no }i\text{ with }b<2i\le t,\ r_i=1,\\
1 & \text{otherwise}.
\end{cases}
$$

Again use size 3 at the root and 1 at level $N$. A hit at physical position $2i$ is known there, by causality of $r$. Thus this prescription gives a genuine coloring by the realization lemma. The even levels are one interval, possibly empty.

Translate Odd to A and Even to B. The pruning on word 1 up to $2n$ gives the required permanent bit strategy. Extend compatible bit plays by a surviving last bit if $N$ is odd. The word indices have the correct parity starting at word 3. Pad opponent moves with zeros, trim Keeper moves, and handle ignored coordinates inside the simulation. On a replay select the marked prefix just before the desired coordinate in the old completion. Each round of $Q$ needs one such completion, and may use any earlier registration. If the actual result is live, choose any marker on this first visit. Keep the prefix before the last word.

**The next cut.** Suppose the previous cut is $p$. In addition to the completion above do the following, registering fillers as needed.

* Use the auxiliary coloring at $2p$ and $2p+1$. Every surviving $t$ satisfies $t\ge2(p+1)$.
* For every older live result, resume its tuple immediately before the last word. Choose $b=2p$. Odd must hold for every surviving $t$. Since $t\ge b$, size 3 is impossible. Hence the first hit $i>p$ exists and $2i\le t$ for every surviving $t$. Record this $i$.
* If the newborn result is quiet, Keeper chose $b$ on its own last move. Size 2 implies $b\le t$ and no hit at any $i$ with $b<2i\le t$. Record $\lfloor b/2\rfloor$.

Take $p'$ to be the maximum of $p+1$ and all recorded numbers in this round. It is known **now** and $2p'\le t$ for every surviving $t$. All older live rows hit $(p,p']$. For each older quiet row, its birth cut was at least $\lfloor b/2\rfloor$. Its original tuple is still tested, so $b<2i\le 2p'\le t$ excludes a hit throughout $(p,p']$. A newborn live row receives its first challenge next round. This gives exactly the birth exception and maintains the invariant. At no point did we choose one future good level or assume it would stay good.

The total number of color rounds used is at most

$$
(2k-1)+k+2k+\binom{k}{2}\ \le\ L.
$$

All completions beyond the main $k$ use dummy registrations. Strict progress also proves $n>k$. This proves the second finite implication.

## Two other formulations

### A game of growing sets

There is a version with one local choice per turn. Keep the palette score. On each of $k$ turns the opponent does **one** of the following.

* Supply a three-coloring of $X^m$ for any $2\le m\le k$. Choose a parity and mark the first words by the same pruning rule.
* Point to any marked incomplete tuple. Append **one** word and mark the extension. You choose that word if its index has your parity for that coloring. Otherwise the opponent chooses it.

Every mark stays. Points are scored only at full length. This form never requires a round that completes a play. Many partially explored tuples can coexist.

Write $D(k,N)$ for this test. Then $C(k,N)\Rightarrow D(k,N)$ and $D(k^2,N)\Rightarrow C(k,N)$. In the first direction pad a short coloring by ignoring trailing coordinates. On an introduction, simulate a color round with an arbitrary completion, keeping the extra marks private. On an extension, register a filler and simulate a completion from the requested prefix, using the prescribed next word if the opponent owns it. Reveal just the next word. Every visible mark has a representative in the simulation. A full visible tuple has the same palettes as its representative, since trailing coordinates are ignored. In the other direction spend one introduction and $k-1$ or fewer extensions per color round. Finish any surplus turns arbitrarily. This proves the equivalence, including for the simultaneous strengthening to longer constant blocks by the main proof.

Moreover one can require that repeated requests for your next word at exactly the same marked prefix on the same board always get the same answer. On a repeated request just return the stored answer and omit the simulated turn. The required child remains marked. From a winning strategy with a larger budget one may stop early, since any extension can only remove good levels.

The pruning itself has a metric description. Split a word into its odd and even subsequences $u,v$. In the usual prefix metric, choosing Even amounts to retaining the graph $v=f(u)$ of a nonexpansive map. Choosing Odd retains $u=g(v)$ for a strict contraction, with the first output bit fixed and bit $i$ depending only on the first $i-1$ input bits. This follows immediately by reading along a branch. The score still uses the full ambient balls. Computing it only inside the retained graph would change the problem.

### Two final inspections, with only one change per output

Here is a short alternative for readers already familiar with $Q$. Leave registration, bit play, the whole words and replay as they are. Require **each output on each input to change bit at most once**, in either direction. Remove all cuts. At the end find $0\le l<u<v\le N$ so every A output hits both $(l,u]$ and $(u,v]$, and every B output misses both. This includes the very last output.

The diagonal version is equivalent to $Q$. In fact even dropping the one-change restriction leaves the same diagonal strength.

* **From $Q$.** Simulate the requested rounds, then take two extra inspections with dummy plays. All real outputs are older by then. Pad unused tail moves and rounds. This works even on arbitrary causal rows.
* **Back to $Q$.** After the original moves add a B move choosing $b$ from $0$ to $N$, then an A move choosing one of the following two rows. Insert an ignored move first if necessary to put B on turn. Use the first bit of A's word to choose the test.

$$
E_t=[t\le b],\qquad H_t=[\,\exists i\ (b<i\le t\ \land\ r_i=1)\,].
$$

Here $r$ is the original output. Encode $b$ by the number of leading zeros in B's word. Both tests are causal and each changes at most once. Pad later moves by ignoring them.

Maintain $p\le u$ for every still feasible triple of endpoints.

* For a live row at any stored prefix just before the new B move, choose $b=p$. The early test $E$ cannot hit the second interval. Thus Keeper chooses $H$ and the first interval forces a hit of $r$ in $(p,u]$.
* For a quiet row, preserve Keeper's chosen $b$ and challenge both ways, replaying immediately before the A move. Silence of $E$ forces $b\le l$. Silence of $H$ forces no hit of $r$ in $(b,v]$. Include $b$ in the birth cut.
* To increase $p$ on demand, use the same construction on a constant-one table. It must be live, since the two tests with a fixed $b$ are complementary. If Keeper designates it quiet, try both at that prefix, contradicting a win. Start at zero and use $k$ live probes to reach $p=k$. Use another such probe each round for strict progress.

On a first visit to a newly played live result, take any $b$ and keep the prefix for later probes. Each simulated round takes the maximum of $p+1$, the older live rows' first hits above $p$, and a new quiet bound if present. The same cut argument works as in the color proof. Register fillers whenever the extra probes need them. For example diagonal budget $k(k+7)$ suffices for the depth, initial probes, plays, quiet replays, progress and at most $\binom{k}{2}$ older live probes. This reverse argument uses only the one-change restriction. A **single** final inspection would be elementary by solving each finite game for one fixed interval.

The color formulation saves the last A test. With three colors the entire quiet interval, including both its ends, is visible in a single count.

## Why this particular interaction matters

In the infinite-game motivation, the first word is an ordinary alternating game. The later words give alternating choices of reals. Projective determinacy supplies the strategy for one side of the first word. A retained prefix allows the opponent to vary a later challenge without releasing the earlier witness. A new coloring can depend on choices exposed on earlier boards. Finally, the two common levels give a nonempty set of possible times below the endpoint. The singleton coloring and bounded even intervals turn this into a schedule. Each part has a job in the finite proof.

The two-color and one-level arguments are direct attempts to solve the problem by elementary means. A different control comes from the project's [one-game analysis][one] and [extension to a fixed menu][menu]. For a list of colorings fixed before any play, bounded in number independently of $N$, the map to $Q$ gives a predetermined list of games. The project's ZFC argument applies there. In contrast, in the three-color game the entire next coloring may respond to the previous pruning. The model-fragment concern about arbitrary online requests therefore survives this simplification. The finite task itself asks about the sizes of projections of color classes and uses no truth predicate or closure witnesses. A proof that one can realize arbitrary nonincreasing counts is also a reason to be cautious about interpreting three colors as a strong restriction on what can be asked.

**Strength and scope.** The reductions transfer the existing RW bounds to this numerical sentence. The [Replay Windows notes][rw] report a Lean upper theorem from infinitely many Woodin cardinals in Mathlib's set universe and a [one-Woodin consistency implication][woodin] over PA conditional on the Koellner–Woodin coded-model input. The new proof neither removes that input nor settles the internal upper derivation. The [project's comparison with LT][audit] uses the uniform upper argument and Hu's reflection result, with the reverse nonimplication conditional on consistency. The present reductions preserve that comparison. No claim about an exact Woodin calibration or equivalence at the same fixed depth follows just from the diagonal reductions.

**Prior work.** The nearest finite determinacy comparison I found is [Taranovsky, §6, especially Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html). His estimator adequacy condition differs from the numerical two-level game. [Friedman, FOM 433](https://fomarchive.ugent.be/2010-June/014848.html) uses order-invariant games and shifts. The [Halpern–Läuchli literature](https://doi.org/10.1017/jsl.2017.55) is a nearby tree-coloring comparison. Here the colorings are on leaves, the thinning is on alternate bits of just the first word, and the target is parity of the number of ambient colors at shared levels. There is no demand for a monochromatic level product. The [earlier RW audit][audit] also discusses branching recurrence and the other project attempts. The search did not locate this exact question. Priority remains open.

**Checks.** Run `node check.mjs`. The script checks the leaf construction on all $2^{14}$ one-track causal Boolean tables of height 3 with a separate marker track (1,048,576 leaves), 438,244 small combinations of level sets, rows and markers, 12,100 pairs of decreasing count profiles with labels, and 885,728 cases of the one-change tests. These are local checks of the proofs. They do not exhaust the strategy spaces.

**Decision. Continue with the three-color statement.** The first further restriction I would try is to require invariance under permuting the whole-word coordinates $2,\ldots,k$ of each coloring. Does the resulting assertion still imply RW, or admit a ZFC proof? This cuts directly against the reversal's use of a distinguished final marker coordinate. The two-color proof makes the role of the third color concrete enough to recommend the unrestricted version already.

[rw]: ../replay-windows/README.md
[num]: ../replay-windows/numerical-finitization.md
[sim]: ../../../lean/replay-windows/Replay/Simulation.lean
[woodin]: ../../../lean/replay-windows/ONE-WOODIN.md
[audit]: ../replay-windows/replay-windows-audit.md
[one]: ../replay-windows/one-game-investigation.md
[menu]: ../replay-windows/section-count-boundary.md
