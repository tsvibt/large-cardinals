> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/originals/woodin-window-games.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Woodin flipping and finite permutation games

Research note · December 24, 2026

**Main finding.** A very small finite operation sits inside an exact reformulation of analytic determinacy. A game builds a permutation. Split time into windows and ask whether one decreasing subsequence meets them all. The test is computed by composing monotone maps. The hard part is deciding which *collections* of these tests a single strategy must handle. I can characterize that condition using infinite paths. Theorem 1 gives the sharp finite size bound. Theorem 3 shows that bounded insertion near the ends reduces the infinite problem to a color game, while arbitrarily slow unbounded freedom restores all analytic payoffs.

This leaves the main goal open. No autonomous finite assertion here has been shown to imply consistency or arithmetic soundness for a Woodin theory. The mathematical arguments below are research deductions, with no priority claim.

## 1. A finite operation

Red plays a bit, then Blue plays a bit. A public rule uses the history so far to insert the round number somewhere in the current linear order. Earlier comparisons cannot change. After N rounds write the final ranks in order of arrival, as a permutation p(1),…,p(N).

A **schedule** is a strictly increasing finite list of positive endpoints. It cuts the time up to its last endpoint into consecutive nonempty windows, starting at round 1. A schedule **passes** when one can select one rank from each window, strictly decreasing from window to window.

For a window I let f_I(u) be the largest rank in I strictly below u, with 0 for failure. Ranks start at 1. Start at N+1 and apply the maps in temporal order. The schedule passes exactly when the result is positive. Each greedy choice leaves at least as much room for the next choice as any other legal choice. Later insertions only relabel the ranks.

For example, using distinct values before replacing them by ranks, take the three windows (4,8), (6,2), (5,1). Greedy selection gives 8,6,5. Choosing 4 at the start would leave only 2,1. Both work. In (4,8), (6,2), (5,3) only the larger first choice works.

Two operations arise immediately. Merging adjacent windows takes the pointwise maximum of their maps. Requiring both windows composes their maps. Composition distributes over pointwise maximum on both sides because the maps are monotone on a chain. This gives a small algebra for *a completed play*. In a game, optimizing separately against different continuations may give incompatible moves.

## 2. The elementary finite boundary

Fix a,b ≥ 2 and a menu size m ≥ 1. All schedules in this section end at N. Ask whether at least one of the following holds.

- **Red.** Before play, choose at most m schedules of a windows each. Use one strategy ensuring that after each play at least one listed schedule passes. The successful schedule and subsequence may depend on the play.
- **Blue.** Before play, choose one schedule of b windows. Use one strategy ensuring that every window contains an ascent, meaning an adjacent pair of increasing ranks inside the window.

These are independent opportunities to force an outcome. A Blue strategy for this second objective has to work against all Red plays, even if Red has no winning menu.

**Theorem 1.** The assertion that every insertion rule lets at least one player succeed holds if and only if

> m ≥ b and N ≥ ab.

**Upper bound.** Fix b Blue windows of lengths at least a. For each, make one Red schedule with its a−1 internal cuts strictly inside that particular Blue window. Each of its a windows then meets that Blue window. Backward induction for the disjunction of the listed Red tests either gives Red a winning strategy or gives Blue a strategy defeating every test. In the latter case no Blue window can be entirely decreasing. Such a window would supply a decreasing selection for its associated Red schedule. This proves the upper bound.

**Too few schedules.** Let Blue split the play into at most b decreasing runs. Inside a run, insert the next rank below the others of that run. Every later run lies entirely above every earlier run. Blue can start a new run on any round after the first, up to b−1 times. This is a legal insertion rule.

Against any menu of size less than b, choose one internal cut from each listed schedule and start new runs exactly at the resulting boundaries. Every decreasing subsequence is confined to one run. It cannot cross the selected cut of any listed schedule. Red fails. Meanwhile every play has at most b−1 ascents, so no b-window schedule can give Blue an ascent inside every window. Blue fails too.

**Too few rounds.** Give Red control of when to begin a single decreasing run of length at most a−1, initiated by the first 1 and truncated at N. All other runs are singletons, with later runs above earlier ones. No decreasing subsequence has length a. Yet each proposed b-window schedule has a window of length less than a, which Red can cover by starting the run there. If b exceeds N there is no Blue schedule at all. These examples prove necessity.

**Smallest obstruction.** With two windows each and just one Red cut, there is no sufficient N. Blue can put the only ascent exactly at Red's cut. For example, a cut after round 3 can be defeated by 3,2,1 | 6,5,4. Neither player can guarantee their objective. Allowing Red two cuts to choose between after play, both specified in advance, gives the exact threshold N = 4.

There is an infinite warning as well. In the game with at most one switch, every infinite play eventually stays in a decreasing run. Red wins the infinite descending-subsequence game without making any choices, yet cannot commit to even a single successful two-window schedule.

### The same bound for a shared hidden witness

The more general version has a color at each round for each auxiliary bit string z. Color at t can depend on the play and z only through round t. Red needs one z and one listed schedule with a red hit in every window, chosen after play. Blue needs a fixed schedule for which every z has a blue hit in every window. The same upper bound works verbatim by replacing “entirely decreasing” with “entirely red for some z.”

The permutation games are a subclass. Use z to mark a subsequence. Color a marked time red if the marked prefix is strictly decreasing, and color all other times blue. Red times form a decreasing subsequence, and any decreasing subsequence can be realized this way. A window can be entirely red exactly when it is decreasing. Thus the lower bounds carry over. For two windows even two witness names suffice. Color exactly the first name red up to Blue's switch and exactly the second name red thereafter.

## 3. The exact infinite version for permutations

Here is a way to isolate what a size bound would have to replace. The only game computations in the statement are finite. The families and paths in it can be infinite.

Allow an arbitrary rule for inserting successive round numbers forever. An infinite schedule is any strictly increasing infinite list of positive integers. A **bar** is a set of finite nonempty schedules containing some prefix of each infinite schedule. A **menu** is a finite nonempty set of finite schedules, possibly with different final endpoints. It passes if any of its schedules passes.

**Theorem 2.** Over ZFC, analytic determinacy is equivalent to the following principle for every such insertion rule. One of the two conditions holds.

- **Red.** There is a family of menus such that every bar contains a whole menu from the family, and for every finite subfamily Red can force all of those menus to pass simultaneously.
- **Blue.** There is a bar such that for every finite subset of that bar Blue can force all schedules in the subset to fail simultaneously.

For each finite challenge stop at its last endpoint. The family in Red's condition and the bar in Blue's condition are chosen once. The finite strategies may vary from challenge to challenge. The two conditions are incompatible, by playing the strategies for one menu contained in Blue's bar against each other.

**Proof for a fixed play.** An infinite decreasing subsequence exists exactly when some infinite schedule has all prefixes passing. One direction uses the positions of the subsequence as endpoints. Conversely, choices from fixed finite windows form a finitely branching tree. If every prefix passes, König's lemma gives an infinite compatible selection. Equivalently, every bar contains a passing schedule. Indeed, if no infinite schedule works, the set of all failing schedules is itself a bar.

**Proof for strategies.** If Red wins the infinite game, fix a winning strategy. Against any bar, every compatible play passes some schedule in that bar. Passing a particular schedule depends only on a finite prefix. Compactness of compatible plays gives a finite menu inside the bar which the strategy forces. Take the family of all menus it forces. Conversely, for a family as stated, the conditions on Red strategies to force each menu are clopen in the compact space of strategies. Finite satisfiability gives one strategy meeting them all. Every play under it passes some schedule in every bar, as desired.

If Blue wins the infinite game, fix that strategy. Take all schedules that fail against every compatible play. They form a bar. Otherwise there is a single infinite schedule each of whose prefixes passes on some compatible play. The sets of such plays are nested, closed and nonempty. Compactness would give one compatible play passing every prefix, a contradiction. Conversely, finite satisfiability again gives one Blue strategy forcing every schedule of the stated bar to fail.

**Why this reaches every analytic payoff.** Existence of an infinite decreasing subsequence is analytic. In the other direction write an arbitrary analytic set of plays as the projection of a tree on finite play histories and finite sequences of natural numbers of matching length. Enumerate the finite number sequences so that the one processed at round t has length at most t, for example in increasing order of length plus sum of entries with ties resolved in advance. Membership of that node in the tree section for the current play is then known. Order the present nodes by Kleene–Brouwer order, with extensions below their prefixes and otherwise by the first differing coordinate. Put absent nodes above all present nodes in order of arrival. This is a causal insertion rule.

The Kleene–Brouwer order of a tree on the naturals is ill-founded exactly when the tree has a branch. A branch descends. For the converse, a well-founded tree has well-ordered subtrees by induction, since a subtree is the ordered sum of its child subtrees in natural-number order followed by its root. An infinite descending chain in the resulting order has a subsequence with strictly increasing arrival times. Thus the insertion rule realizes the original payoff. The usual reduction of integer games to bit games lets the active player encode each successive integer in unary while the other player's bits are ignored. An infinite stall loses for its author. This preserves analyticity, and ignored moves can be fixed when decoding a strategy.

This proves Theorem 2. The proof uses standard compactness and the classical reduction to ill-founded orders. The statement about selecting menus is a useful way of packaging the quantifiers for this project.

**A specific trap.** Requiring only that for each bar Red can force some finite menu in it would make the dichotomy trivial. Its negation gives a bar on which every finite menu can be defeated by backward induction, precisely Blue's alternative. The substantive demand is simultaneous play across different menus. Theorem 1 varies the number of alternatives *within* a menu. That parameter misses this distinction.

Even giving Red any finite list of bars at once and then choosing the menus is too weak. The schedules with a prefix in each of the listed bars form another bar. Winning one menu from it supplies menus for each original bar by taking the relevant prefixes. The issue is whether the choices can be fixed in advance so that they continue to work together for every later finite challenge.

## 4. A sharp boundary for insertion rules

There is an exact distinction between bounded and unbounded freedom to insert. It gives a control for deciding which permutation experiments are worth pursuing.

Fix any sequence of positive integers h(t) in advance. At round t an entry must be inserted among either the lowest h(t) or the highest h(t) entries of the resulting order. The rule chooses its rank from the play so far.

**Theorem 3.** If h is bounded, the infinite descending-subsequence objective reduces to infinitely many low insertions. If h is unbounded, even if the high option is restricted to inserting a new maximum, the possible objectives are exactly all analytic sets of plays. Consequently determinacy for all such rules at any one fixed unbounded h is equivalent to analytic determinacy.

**Bounded case.** Let K bound h. In a decreasing subsequence, every selected entry after the first K already has at least K greater predecessors. So it cannot have arrived among the highest h(t) entries. It must have arrived among the lowest h(t).

Conversely, consider all low arrivals. Color each by the length of a longest increasing subsequence of low arrivals ending at that moment. This length is at most K, since the new element has fewer than K smaller predecessors. Within each color the ranks decrease with time, since an increase would extend the earlier subsequence. Infinitely many low arrivals therefore supply an infinite decreasing subsequence. In fact L low arrivals already give a decreasing subsequence of length at least the ceiling of L/K. The infinite objective is a countable intersection of open conditions and ZFC proves determinacy here.

**Unbounded case.** Choose increasing times tⱼ with h(tⱼ) ≥ j. At time tⱼ process the j-th candidate node in the tree construction of Theorem 2. If present, insert it in Kleene–Brouwer order among the present nodes, below every filler. Its insertion rank from the bottom is at most j, so this is legal. At every other round, including a missing node, insert a filler as a new maximum. Fillers increase in arrival order and cannot contribute an infinite decreasing subsequence. The active nodes realize precisely the desired payoff. The test is causal because tⱼ ≥ j. This handles sparse spikes as well as monotone growth.

**Consequence for the program.** Comparing slow and fast unbounded h cannot distinguish the infinite strength here. An arbitrary rule can wait out any imposed rate. A useful finite statistic should be tested for the same padding problem. This theorem concerns the possible payoffs of arbitrary causal rules. It places no comparable universality claim on a particular computable insertion algorithm.

## 5. Iterating the finite operation to projective determinacy

The following gives a second description of the strength and the remaining obstacle. It adapts the estimator idea in Taranovsky §6. Here arbitrary real parameters enter through the public rule. This version starts at single round numbers and uses an explicit filter. It is not a claim about the strength of a formal system of estimator axioms.

### Which tests count as large?

Write E₀ for the positive integers. Form each next level by taking all nonempty finite subsets of the preceding level. Call these finite sets bags. The deadline of a number is itself, and that of a bag is the latest deadline of its members. Every level is countable.

At level zero a set is **large** if it is cofinite. Recursively, a family A of bags is large at the next level when there is a large lower-level set B such that

> For every large D contained in B there is a nonempty finite s contained in D such that every finite t with s ⊆ t ⊆ B belongs to A.

These rules define proper filters. For intersections, intersect the two supports B, find both finite seeds inside the same D, and take their union. Upward closure and exclusion of the empty family follow directly. Two special cases will be useful.

- An upward closed family of bags is large exactly when every large D contains some bag in the family. For the forward implication intersect D with the support. For the reverse use the entire lower level as support.
- A downward closed family is large exactly when it contains every nonempty finite subset of some large B. To see necessity, get a seed inside B, adjoin any desired finite subset of B, and use downward closure.

A set is **positive** when it meets every large set. At level zero this just means infinite. Positivity is weaker than largeness.

**The permutation example revisited.** At level two, color a finite collection of finite position sets red if one decreasing subsequence meets them all. This is a finite test on the current order. If the order has an infinite decreasing subsequence, the family of bags meeting this subsequence is large at level one, by the upward criterion. All finite collections from it are red. Thus red is large at level two.

Conversely, if red is large, there is a large level-one family all of whose finite subcollections admit a common decreasing subsequence. This family contains a bag arbitrarily far out, by applying the seed property to the intersection of the support with any tail. Choose successive disjoint bags in it. Compactness gives an infinite decreasing subsequence through them. If no infinite descending subsequence exists, the same reasoning gives a blue finite subcollection inside every large level-one family. Blue is upward closed and hence large.

Thus one can tell well-foundedness by the large color of this specific finite test. With one level of bags it is impossible for a causal test to do this on all orders. Level-one largeness is Borel, since only countably many cofinite supports, cofinite subsets and finite seeds occur. Well-orders on the naturals are not Borel. The second level introduces quantification over arbitrary families of bags.

### Winning finite tests

Fix k ≥ 0. A public table colors each e at level k red or blue from the moves through its deadline. The table can be arbitrary. A challenge at level k+2 is a finite collection of bags of level-k tests. To win it a player must force at least one hit of their color in **each** bag, using one strategy. Stop at the deadline of the challenge. Write W_R and W_B for the sets of challenges the respective players can win.

**Theorem 4.** Over ZFC the following is equivalent to boldface projective determinacy (PD).

> For every k and every causal table, W_R is large or W_B is large at level k+2.

**Strategy lemma.** W_c is large exactly when there is one infinite strategy under which the set of tests colored c is positive on every compatible play.

Indeed, W_c is downward closed. If large, it contains every finite challenge drawn from one large family of bags. Compactness of strategies gives a single strategy hitting every bag in that family. For each large set D of tests, the family contains a bag inside D. Hence the hits are positive on every play. Conversely, fix a strategy guaranteeing positivity. For any large D, hits in D cover its compatible plays by open sets. Compactness supplies a finite bag inside D hit on every play. The family of all bags hit by this strategy is upward closed and large. Each finite subcollection is won, proving the lemma.

This is one partial elimination of the external condition. A given strategy generates its own bags. Checking that those bags suffice still uses all large D.

**PD implies the principle.** At each fixed level, largeness and positivity are projective predicates on codes, by recursion using finitely many quantifiers over subsets of countable sets. Play for the objective that the red tests are positive. If Red wins, apply the lemma. If Blue wins, on every compatible play the red tests miss an entire large set, so the blue tests are large and therefore positive. Apply the lemma again.

**Converse.** Represent a payoff by a causal table for which the correct color is large on every play. Red corresponds to membership. The opposite color then cannot be positive.

1. For a countable intersection of open conditions, mark a round when the length of the initial segment of conditions verified so far increases. At time t consider at most the first t conditions and use only the current prefix as evidence. Infinitely many marks occur exactly for membership. Color a level-one bag red if it contains a mark. Infinitely many marks make red large by the upward criterion. Finitely many make blue large by taking a tail as support.
2. Complementation exchanges the colors.
3. For projection over an auxiliary infinite binary string z, color the next-level bag red when **one** z makes all its members red. Checking the prefix through the bag's deadline suffices. If a witness exists for membership, every finite bag from its large red family passes, so red is large. Otherwise for each z the blue tests are large. Given any large D at the old level, each z has a blue test in D. Compactness of the space of z gives a finite bag in D catching every z. This makes the upward closed blue family large.

Together these generate all projective sets. A Baire-space witness can be coded by a binary string having infinitely many separators, a countable intersection of open conditions. A closed relation relative to that domain is the restriction of a closed relation in the ambient space. This gives the analytic starting class and the analogous domain restriction works at subsequent projections. Alternatively, use the permutation test just proved for the entire analytic starting class, then complement and project over Cantor space. The projective classes are closed under Borel restrictions at each needed stage.

Now apply the principle to the representing table. By the strategy lemma the winning player forces a positive set of their color and hence the correct outcome. This proves PD.

**What this says about Woodins.** Infinitely many Woodin cardinals imply PD by Martin–Steel. That gives an upper bound for Theorem 4. The displayed principle still quantifies over arbitrary infinite tables and large sets. Neither the equivalence nor the upper bound gives a reversal over PA for any autonomous numerical assertion.

## 6. A smaller finite experiment with no common witness

For comparison, have the public rule output just one color at the end of each round. A player secures r windows if they can fix a partition into r consecutive nonempty windows before play and force their own color somewhere in each. Each player gets one partition, with no requirement that the two players choose the same one.

**Theorem 5.** If Red has d ≥ 1 possible opening moves and Blue at least two responses, with finite move sets throughout, the least N guaranteeing that somebody can secure two windows is 2d+2. For bits it is six.

**Upper bound.** A cut t means a split after round t, with 1 ≤ t < N. Fix the opening pair of moves. If the first color is red let p be the largest t from 0 through N−1 for which Red can force red strictly after t. Zero is always available. Red gets cuts 1 through p. When p < N−1, failure at p+1 means Blue can force every round from p+2 through N blue, by finite determinacy. Blue therefore gets cuts p+2 through N−1. For a blue opening define q symmetrically. Blue gets cuts 1 through q and Red gets cuts q+2 through N−1. Empty ranges make no promise.

Fix a Red opening move, a row of possible Blue responses. Unless Red has a cut common to the whole row, Blue can realize all but at most two cuts by choosing an appropriate response.

- If every first color is red, the least p is zero, so Blue gets cuts 2 through N−1.
- If every first color is blue, the greatest q is at least N−2, since otherwise Red has cut N−1 throughout the row.
- In a mixed row take p minimal among red openings and q maximal among blue openings. Then p ≤ q+1, since otherwise q+2 is common for Red. Blue gets 1 through q and p+2 through N−1. At most two are missing.

If Red has no winning row, at most 2d cuts are excluded in total across the rows. With N−1 > 2d there is a surviving cut, and Blue sees the opening move before choosing the response.

**Sharpness.** At N = 2d+1 number the rows i from 0 to d−1. Blue selects either a string with 2i+2 reds followed by blues, or a string with 2i+1 blues followed by reds. Later moves do nothing. The two strings have no common Red cut, and the Blue cuts missing from the row are exactly 2i+1 and 2i+2. The binary case is

| Red opens | Blue chooses 0 | Blue chooses 1 |
|---|---|---|
| 0 | RRBBB | BRRRR |
| 1 | RRRRB | BBBRR |

Truncating a bad game preserves failure since a winning cut would extend by lengthening the last window.

**Arbitrarily many windows.** For each r a uniform finite N exists in ZFC. In an infinite game play for infinitely many red hits. Borel determinacy gives Red that objective or gives Blue eventual permanent blue. In either case the winner forces infinitely many hits. For each fixed starting time compactness of compatible plays gives a uniform finite bound for the next hit. Repeating r times gives a finite partition for this rule. If no uniform N existed, the finitely branching tree of bad finite rules closed under restriction would give an infinite rule contradicting this conclusion. This argument does not calibrate the exact arithmetic strength of the general bound.

## 7. Checks, sources and next experiment

**Checks.** The companion Python script enumerates all attainable pairs of winning-cut sets for binary games by recursion on histories. When a player chooses the next move take the union of that player's available partitions and the intersection of the opponent's. Allow either output color independently after each pair of moves. The numbers of distinct pairs for N = 2 through 6 are 3, 7, 36, 144 and 544. The pair of empty sets first disappears at six. Keeping only inclusion-minimal pairs also finds failures at 12 rounds for window counts (2,3), (3,2) and (3,3). These are lower bounds. The script separately checks the menu constructions at small sizes and compares greedy composition with direct subsequence search on every permutation through length seven for up to four windows. The infinite proofs have not been machine formalized.

**How the starting points fit.** In [J. R. Steel, Lemma 2.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf), a map reads prefixes of measure towers and reverses well-foundedness, with changed support and completeness. Its construction uses information about entire bad continuations and produces a new homogeneous representation. A finite prefix restriction alone does not make that computation finite. The order game takes the well-foundedness question from this side of the project. The passage to a new kind of test, with a single witness shared across many earlier tests, comes from [Dmytro Taranovsky, §6, especially Definitions 6.2–6.4 and Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html). Theorems 2 and 4 above give direct arguments for the versions used here. No finite construction of Steel's measure flip is claimed.

For the classical tree-to-order reduction see [Srivastava, A Course on Borel Sets, Proposition 1.10.10](https://eclass.uoa.gr/modules/document/file.php/MATH305/%CE%92%CE%BF%CE%B7%CE%B8%CE%B7%CF%84%CE%B9%CE%BA%CF%8C%20%CF%85%CE%BB%CE%B9%CE%BA%CF%8C/SynolaBorel.pdf#page=44) and [these notes on analytic completeness](https://homepages.math.uic.edu/~cdean8/docs/DST%20HW6.pdf). For the large-cardinal upper bound see [Woodin's slides on projective determinacy](https://cpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/Woodin_talk.pdf).

### A second control on simultaneous tests

Even large *minimal* conflicts between schedules are easy to manufacture. Fix k ≥ 2. Let Red name an index i in 1,…,k with a short initial sequence of bits, using a fixed surjection. Blue then chooses whether to veto i. All these opening entries form an increasing prefix. Append k pairs, each pair entirely above all preceding entries. Make each pair decreasing except for a vetoed pair, which is increasing.

Test j is the two-window schedule cut in the middle of pair j and ending at the end of the game. It passes exactly when pair j decreases, since the only possible inversion across that cut is the pair itself. Every proper subset of the tests can be forced together by naming an omitted index. Blue can prevent Red forcing them all, although all pass on a play with no veto. This uses only a new maximum or the second-highest position. The tests are all coarsenings of the same partition into singletons.

Thus neither incompatibility size, feasibility on a single play, nor a common underlying partition by itself identifies the phenomenon in Theorem 2. Even the bounded case of Theorem 3 already exhibits all three features.

**Next experiment.** Take a specific rule generating insertions and new schedules from the previous permutation, and ask whether the rule itself forces repeated use of the interior. A sensible first check is to delete entries which are never used in any successful selection for the generated tests and see if the claimed growth survives. The two cheap explanations to rule out are arbitrary waiting and independently controlled pairs. The remaining target is an intrinsic finite law with a substantial lower bound.
