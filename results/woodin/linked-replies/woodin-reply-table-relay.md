> **Provenance.** Imported 2026-12-31. Source: branch cardinals/woodin-replies, commit ec684dfba33f, path jobs/2026-12-26-cardinals-woodin/woodin-reply-table-relay.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Can a defense survive becoming the next question?

> **Reading note.** Historical second draft. The [later proof for all finite lengths](TRIPLES.md) gives ZFC for both transfer rules and resolves the upper-bound question left open here. The earlier large-cardinal proof, examples and numerical lower bounds are retained for comparison. See the [current summary](README.md).

Woodin cardinals · 26 December 2026 · [Research agenda](../../program/questions-by-cardinal/README.md#woodin)

## 1. Recommended finite question

I would investigate **passing one sequence of replies**. This removes most of the bookkeeping of the earlier construction while keeping the strongest obstruction I found to a low upper bound.

Fix $2\le k<N$. Use labels in $[N]=\{1,\ldots,N\}$.

1. Blue and Red play $N$ rounds of bits, Blue first. A completed public play and two private words in $[N]^N$, one per player, specify a tree game. In it they alternate labels, Blue first, for up to $N$ rounds. A player with no legal move loses. Legality through round $j$ may use only the first $j$ bit pairs and the first $j$ letters of each word. The rule giving the trees is fixed in advance.
2. Pick a side and a public strategy. For **every list of $k$ compatible completed plays** (repetitions allowed) and **every starting word** in $[k]^N$, the chosen side must be able to do the following.
3. Choose **one cut** $k<m\le N$ for the whole list. On each play, take the current word as the opponent's private word. Choose your own word and a strategy that makes $m$ legal moves unless the opponent gets stuck first. The opponent may attack with any labels through $m$. While the opponent has made at most $k$ moves, all with labels at most $k$, your own moves must be strictly below $m$. This includes a Blue opening. Later moves can use all of $[N]$.
4. **The next word is your sequence of replies if the opponent keeps playing 1.** Letter $i$ is the reply after the $i$th attack. A Blue opening is skipped. Fill untested letters arbitrarily. The same defense must handle every permitted attack, including this one. All private choices may use the whole list and starting word.

**$F_{\mathrm{word}}$. For every $k$ does some $N$ work for every such rule?**

The motivation is the quantifier order in the infinite game. A winning public strategy can handle every opposing word by choosing a private response. Thus it can handle a word supplied by its own earlier defense. The finite game asks whether the same cut works on all those defenses. A later game can require an early, verifiable description of something wrong with a purported earlier defense.

### What I can show

- **Upper bound.** ZFC plus one Woodin cardinal proves this $\Pi^0_2$ statement and a stronger version $F$ that passes the whole reply table and the private choice. The infinite game used in the proof has exactly one Woodin's consistency strength. No measurable above it is assumed.
- **A definability obstruction.** For one computable rule, three plays from the all-ones word suffice to encode a $\Pi^1_2$-complete test. More precisely, any collection of Blue plays that includes every honestly defensible play and whose triples pass must be $\Pi^1_2$-hard. The third play is a demand to find an error in the second. This rules out a particular proof by simplifying the two players' payoffs. With every bounded initial word allowed, even pairs suffice for this obstruction. With just the all-ones input and pairs, one measurable cardinal suffices for the finite theorem.
- **A sharp change in that proof method.** Fix in advance any finite number of entries to pass, however rapidly it grows with $k$. That version is provable in ZFC. Give each play its own cut and PA suffices.
- **A numerical lower bound.** For $k=3$ one tree needs size 551 in the worst case. With three linked uses of one rule, even one transmitted number can force size at least 4,926. Section 8 gives a general formula.

**What is open.** I have no arithmetic independence lower bound for either finite question. The payoff obstruction comes with an inclusion requirement that the numerical assertion does not impose. Even a ZFC proof remains possible. Since $W=\mathrm{ZFC}+$ “there exists a Woodin cardinal” proves both statements, neither can imply $\operatorname{Con}(W)$ over PA if $W$ is consistent, by Gödel's second incompleteness theorem. A worthwhile first lower target is $\operatorname{Con}(\mathrm{ZFC})$.

These are research drafts. The upper bound uses known theorems. I have not formally verified the new arguments or established priority.

## 2. The stronger version with whole tables

Use positive integers as moves. Fix $2\le k<N$. Put $[N]=\{1,\ldots,N\}$ and let $S_j$ be the strings of length at most $j$ with entries in $[j]$, including the empty string. A **row** writes a number from $[N]$ beside every string in $S_{N+1}$. Its visible part at round $j$ consists of its entries on $S_{j+1}$. The extra position allows a prefix indicating which table the data came from. The values are read in full, even if they exceed $j$.

Blue and Red play $N$ rounds of bits, Blue first in each round. A completed play $x$ and two rows determine a second game on a finite tree. Its moves are in $[N]$, alternating, Blue first. A player with no legal move loses. The tree has at most $N$ rounds. Its only restriction is this timing rule.

> To decide whether a particular string of moves ending in round $j$ is legal, use at most the first $j$ public bit pairs and the visible parts of both rows at round $j$.

The entire rule is fixed before play. It can give a different tree on each pair of rows. Legal strings are closed under prefixes.

### A defense at cut $m$

Choose a side as defender, with $k<m\le N$. The other side attacks using labels at most $m$. The defender must be able to make $m$ moves unless the attacker gets stuck first.

A reply table $f$ is another row. After the attacker's string $s$ of moves, use $f(s)$. For Blue's opening use $f(\varnothing)$. The one extra condition is

$$
s\in S_k\quad\Longrightarrow\quad f(s)<m
$$

whenever this reply is needed in a legal test. Later replies may use any label in $[N]$. The attacker sees the past replies. Since the defender is deterministic, the attacker's string determines the whole history. Fill unused cells arbitrarily.

### How to link the plays

Choose one side and a public strategy for that side. Consider **any ordered list of $k$ public plays compatible with it**, allowing repetitions, and any starting row with values at most $k$. Find one cut $m$ that works throughout the list.

On each play let the current row be the attacker's row. The defender chooses their own row $u$ and a reply table $f$ passing the test above. Form the next current row $w$ by

$$
w(1s)=u(s),\qquad w(2s)=f(s).
$$

Here $1s$ and $2s$ mean prefixing one symbol to $s$. Apply the rule whenever the prefixed string is in $S_{N+1}$. Set all other entries to 1. Thus the next game has access to the earlier choices and replies by reading the corresponding prefixed entries. The public strategy is fixed first. The cut and the private witnesses may be chosen with knowledge of the whole list and the starting row.

**The question $F$.** For every $k\ge2$, is there an $N>k$ for which every rule admits such a side and public strategy?

Equivalently, write $F=\forall k\ge2\,\exists N>k\,D(k,N)$, where $D$ is checked by finite search over the trees, strategies, lists, rows and cuts above. All the bounds in this check are primitive recursive. The construction supplies neither ordinal labels nor a separate notion of adequate samples.

**Reduction to the word question.** Read letter $i$ of each word from the entry at $(2,1^i)$, where $1^i$ is a string of $i$ ones. It is visible by round $i$. Make the trees ignore every other entry and enforce the word timing rule. Every bounded word is represented by a bounded starting row. On transfer the new letter $i$ is exactly $f(1^i)$. This proves $F\Rightarrow F_{\mathrm{word}}$ at the same $k,N$. The proof also works for any other fixed attack label in $[k]$ in place of 1.

## 3. An example where a second game catches a false defense

This example uses the whole table of §2, including the opening. Section 5 adapts the idea to the shorter word of §1.

Take $k=2$. Blue is the proposed defender. Red plays only 1 throughout both games.

**First game.** Blue opens with a positive number $i$, then can play just $i+1$ further moves, all 1s. The longest Blue path with this opening has length $i+2$.

At any cut $m>2$ Blue can pass. Opening $m-1$ works. No infinite Blue path exists.

**Second game.** Read the earlier Blue replies against repeated attacks of 1. Blue must open with $d$. At Blue's move $d+1$, further play is allowed only if the first $d$ earlier replies already contain an illegal move in the first game. Apart from that check, all later Blue moves are 1s. The first $d$ tested entries have keys $2,21,211,\ldots,21^{d-1}$, so the timing rule is respected. Here the superscript on 1 denotes string repetition.

On any infinite input row Blue can defend the second game forever. The purported first-game path eventually fails. Name any $d$ by which it has failed. On a linked pair of finite tests this is impossible. The opening requires $d<m$, so the first game has already certified all of those moves as legal, and the second game reaches its check by move $m$.

For instance at $m=5$, the first game can use $4,1,1,1,1$. The second game must claim an error among at most four moves. Each possible claim is false. On independent inputs the second game could have received the all-ones row, in which the fourth move already fails.

This example concerns a specified side on two specified plays. It is not a counterexample to $F$. The other side and the public strategy are part of that assertion.

## 4. Why a single Woodin proves the finite assertion

### The infinite input

Allow all positive integer moves and infinitely many rounds. Rows are now functions on all finite strings of positive integers with positive integer values. Keep the same timing rule. Say a side can defend a completed public play when

$$
\text{for every opposing row }a\text{ there are a private row }u
\text{ and a reply table }f\text{ avoiding loss forever}.
$$

Infinite play counts as avoiding loss. At a fixed pair of rows, open determinacy gives a defense for at least one player. Indeed, either Blue can force Red to get stuck or Red can prevent that. If both sides failed the displayed condition on one public play, intersect their two adverse rows. At that cell neither could defend, a contradiction.

We need the following fact about the public strategy. In an appropriate collapse extension of a universe with one Woodin, **for every arithmetically specified rule** one player has a public strategy under which they can defend every resulting public play. The rule may have integer parameters. It need not be computable.

For clarity, here is the argument. For such a rule the two sets $P,Q$ of public plays where Red, respectively Blue, cannot defend are disjoint lightface $\Sigma^1_2$ sets. A loss says that some opposing row defeats every pair consisting of a choice and a table, with a finite failure in each case. The definability assertion is unchanged if the rule is computable in the halting set.

Collapse a Woodin $\delta$ with $\operatorname{Col}(\omega,\delta)$. There are ground-model trees $U,V$ projecting to $P,Q$ in the extension. Use a recursive tree representation of the coanalytic predicate after the existential row, and guess a decreasing ordinal ranking of that tree below the ground-model successor of $\delta$. The latter becomes $\omega_1$ in the extension. See [Jech, Theorem 25.3](https://fa.ewi.tudelft.nl/~hart/set_theory/Jech/25-descriptive_set_theory.pdf#page=5) for the normal form.

Apply [Neeman, Corollary 6.10](https://www.math.ucla.edu/~ineeman/detLR.pdf#page=55) to $U$. Either Red can avoid its projection in the extension, or Blue has a ground-model strategy forcing its projection in the ground universe. In the latter case Blue's strategy avoids the projection of $V$ in the extension. A branch through the ground-model tree of attempts to play against that strategy with a witness in $V$ would otherwise exist already in the ground universe, since well-foundedness of trees is upward absolute. The resulting two witnesses would remain in the extension, contradicting disjointness. This uses the argument of Neeman's Lemma 6.11. Draws are allowed here, so the two projections need only be disjoint.

This infinite calibration is sharp in consistency strength. For complementary lightface $\Sigma^1_2$ payoffs use separate trees for the two players. For $x\in P$ let some Blue-supplied row select a well-founded tree for Red to move in. For $x\in Q$ let some Red-supplied row select a well-founded tree for Blue. These conditions are exactly the recursive normal form, reading a witness sequence from the entries at strings $1^j$. A tree may test the first $j$ pairs of public bits and first $j$ witness entries at depth $j$. Delay finite checks if necessary. When one side has a well-founded tree for the opponent, every tree that the opponent can choose for that side has a path. Each side advances its own path independently. Consequently public success gives lightface $\Delta^1_2$ determinacy. Unary coding with dummy turns and a loss for a permanent stall handles integer public moves. [Koellner and Woodin, *Large Cardinals from Determinacy*, Theorem 6.1](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=145) gives the inner-model lower direction. This paragraph concerns the infinite statement.

### From that fact to a numerical theorem

**Step 1. A bad board at every size would give an arithmetically specified infinite bad board.** Fix $k$. Restrict an $(N+1)$-board to $N$ by keeping only histories, labels and visible entries with the smaller bounds. If the restriction were good, the same side and public strategy could be used on the larger board. Play the extra bit arbitrarily. Use the old witnesses on the restricted list, extending the rows arbitrarily off the old coordinates. Attacks have size at most the old $m$. On each subsequent play the prefixed entries used through that cut still have their old values. Indeed a transferred entry with address in $S_{m+1}$ comes from the earlier tables on $S_{m+1}$ or is the default value 1. For an address the symbol bound can still be $m+1$, even after the prefix is removed. Thus badness is closed under restriction. Timing is essential here.

The bad boards form a computable finitely branching tree under restriction. If it has arbitrarily high levels, choose at each step the first child with extensions to every height. This test is decidable in the halting set because each level is finite with computable bounds. Taking the union gives an infinite rule arithmetical in the sense above. Every finite entry stabilizes once all the finitely many values it reads have appeared. This step avoids assuming a determinacy result for arbitrary real parameters.

**Step 2. A winning infinite strategy supplies finite witnesses on each given list.** Work in the collapse extension and fix the public strategy just obtained. Take $k$ compatible infinite plays and a starting row with values at most $k$. Choose an honest private defense for the first. Feed its actual choice and reply table to the next game. Repeat $k$ times. The opposing rows can now have extremely large values. The infinite assertion covers them all.

Choose $m>k$ larger than all the values of these finitely many reply tables on $S_k$. Each defense works for $m$ moves against attacks from $[m]$. Only finitely many entries are needed to check all these claims. Reading the rows on $S_{m+1}$ suffices, including any earlier entries needed to produce the transmitted rows there. In particular later games can read the actual integers supplied by earlier tables. The resulting success persists on an open neighborhood of the original list and starting row.

**Step 3. Uniformize only the board size.** The space of compatible public plays is compact, and the space of starting rows with entries in $[k]$ is compact. A finite subcover of their product for $k$ plays bounds every cut and every entry of every private witness required through the respective cuts. Take $N$ above those bounds. The public strategy restricted to $N$ rounds works. Every finite compatible play extends to an infinite one, and the same holds for starting rows. The witnesses from a covering neighborhood restrict to the entries needed for the finite tests. Entries elsewhere can be filled with 1, respecting the transfer rule. The larger intermediate rows were never assumed to live in a compact space.

This contradicts badness at level $N$. The conclusion concerns only natural numbers, so it holds already in the ground universe. Thus with $W=\mathrm{ZFC}+$ “there exists a Woodin cardinal,”

$$
W\vdash F.
$$

The same Woodin suffices for all $k$. A consistency equivalence of the infinite game alone would not have established this uniform arithmetic upper bound. The explicit forcing argument matters.

## 5. An exact test of the transfer

Here is the main structural result. Fix a side and a completed play. Call its table of games $X$. At this point we are working with arbitrary infinite boards, with no effectivity restriction. The finite cut test on such a board allows unrestricted positive integers as late replies. Call a table **defensible** if for every opposing row there is a choice and a defense forever.

**Theorem.** The following are equivalent for $X$.

1. $X$ is defensible.
2. For every starting row $a$ and every defensible second table $Y$, there is a common finite cut at which the two linked tests $X,Y$ can be passed from $a$.

In 2 we can fix $k=2$ as the size of the early test. Alternatively, for each starting row $a$, the equivalence holds between having an honest defense against that particular row in 1 and passing 2 from that row.

**Proof.** For $1\Rightarrow 2$ use the two genuine defenses and choose the cut above their early replies.

For the converse take a row $a$ that defeats $X$. From an incoming row $w$ the second table reads $u(s)=w(1s)$ and $f(s)=w(2s)$. Define a finite test $E_j$ for whether the proposed defense $u,f$ in $X$ against $a$ fails by the defender's $j$th move on some legal attack with labels at most $j$. In this test there is **no** upper bound on the defender's replies. A malformed defense is caught by a missing legal reply. If the attacker gets stuck first, the attack did not expose a failure. Because there is no honest defense, every incoming $w$ satisfies some $E_j$.

Construct $Y$ as follows. Its attack moves are forced to be 1. The defender must name a positive integer $j$ on their first move. Later moves are forced to be 1. At the defender's move $j+1$ continue only if $E_j$ holds. The defender's own private choice has no effect. If the defender moves second, the attacker opens with the forced 1. The rule is legal. Simulating $j$ rounds in $X$ only reads $u,f$ on $S_{j+1}$, which are supplied in $w$ on $S_{j+2}$. All the other data, including $a$ and $X$, are fixed when defining $Y$. In particular the simulation can use a large exact reply to decide the next position in $X$.

For each input to $Y$ there is a true $j$, hence $Y$ is defensible. In any linked success at cut $m$ the first reply in $Y$ must name $j<m$, so the check occurs by move $m$. Success on $X$ through $m$ implies that $E_j$ is false. This is impossible. $\square$

**Why this rules out one broad shortcut.** Suppose a collection of individual tables includes every defensible one and guarantees successful two-table tests for every pair in the collection from every starting row. It must be exactly the class of defensible tables. The obstruction already works for a *fixed*, all-ones starting row at the first table whenever that row is the one defeating it. The full characterization uses all starting rows.

The class of defensible tables is $\Pi^1_2$-complete under continuous reductions. Membership has the form “for every opposing row, some choice and strategy pass all finite checks.” For hardness write any $\Pi^1_2$ condition on a parameter $z$ in the form

$$
\forall a\in\mathbb N^{\mathbb N}\quad [T_{z,a}]\ne\varnothing ,
$$

where $T_{z,a}$ is the section of a tree on triples and brackets denote infinite paths. This is the analytic tree representation under a universal real quantifier. Have the attacker play only 1, and require the defender to follow a path in $T_{z,a}$, ignoring the private choice. Read $a$ from the opponent's row along $1,11,\ldots$. The assignment of tables is continuous. For either side the resulting table is defensible exactly when the displayed condition holds. Even the subclass with no row dependence contains the analytic-complete problem of a tree having a path.

Thus that particular method cannot replace genuine defenses by a Borel condition on individual tables. This applies even to a relaxation designed to deal only with pairs. The proof has a further useful feature. On the path examples, $Y$ consults only the replies against repeated attacks of 1, and it never uses the private choice. Passing that one sequence already blocks a Borel relaxation of this kind.

### A single rule, three plays and one fixed starting row

Here is a stronger version addressing the input and public-play restrictions. **There is one computable public rule** for which any set $B$ of public plays with the following two properties is $\Pi^1_2$-hard under continuous reductions.

- Include every play where Blue can defend honestly against every input.
- Every ordered triple in $B$ passes the linked test for Blue at some common cut, just for $k=3$ and the all-ones starting row.

In particular $B$ cannot be coanalytic. The rule uses only Red's public bits. All the types and parameters used below can be generated against **any one** Blue strategy. If $B$ is defined only on the compatible plays of a fixed Blue strategy with the two properties restricted accordingly, the conclusion holds there too. The rule still works if the only information passed is the sequence $f(\varnothing),f((1)),f((1,1)),\ldots$ in its usual positions.

**Proof.** Let $T$ be a tree on pairs of finite strings of equal length, one binary and one on positive integers. Write $T_a$ for its section at an infinite binary sequence $a$. The set of trees satisfying
$$
\forall a\in 2^{\mathbb N}\qquad [T_a]\ne\varnothing
$$
is $\Pi^1_2$-complete. For example, in the preceding tree normal form one can code a sequence of integers by a binary real, accepting invalid codes automatically. The resulting predicate under the universal quantifier is still analytic, and taking a section of the representing tree at the original parameter is continuous.

Fix a computable enumeration of all possible nodes of trees of this type. Red's first two public bits select one of three games, with the fourth code duplicating the first. For $n\ge1$ Red's bits at rounds $2n+1$ and $2n+2$ give, respectively, membership of node $n$ in $T$ and the bit $a_n$. Arbitrary membership patterns are allowed. A path is required to pass every prefix check. In all three games Red's tree moves are forced to be 1 and Blue's first tree move is 1. Only Blue's replies against repeated 1s will matter. The games ignore Blue's private row.

1. **Write $a$.** At move $2n+2$ Blue must play $1+a_n$. At other moves Blue must play 1. This game is honestly defensible.
2. **Follow $T$.** Read the bits from the previous replies at positions $2n+2$, taking the value 2 to mean bit 1 and everything else to mean 0. Call this binary sequence $a'$. Blue's moves after the dummy opening are arbitrary positive integers, intended as a path $b$. At move $j$ check every prefix of $(a',b)$ whose entries and membership bit have become available by round $j$. For a prefix of length $\ell>0$ wait at least until $2\ell+2$, even if the incoming row is already visible. Reject the move if any check fails. This game ignores the public bits for $a$. It is honestly defensible exactly when the displayed universal condition holds.
3. **Find an error for $(T,a)$.** Blue names a positive $d$ at move 2 and otherwise plays 1. At move $d+1$, including when this is move 2 itself, require that the first $d$ incoming replies would have failed the preceding game by move $d$ on the specified $a$. Use just the checks due by $d$, with the dummy opening included. If $T_a$ has no path this game is honestly defensible against every input.

These rules respect the timing constraint. In the third game the needed membership and input bits have been publicly given by move $d$, and the first $d$ transferred replies are visible by then.

Fix $T$. Use the second play with arbitrary fixed dummy bits for $a$. If the displayed condition holds, this play belongs to $B$. Otherwise choose an $a$ with $[T_a]=\varnothing$. The first and third plays with that $a$ belong to $B$. The three cannot pass together in the indicated order. At any successful cut $m$, the proposed $d$ in the third game is strictly below $m$ because the preceding attack string is $(1)$. Thus its check is due by move $m$. All the bits used in the simulation were correctly written by the first game and all the simulated replies were certified by the second. There can be no error. Consequently the second play is excluded from $B$. Its public code varies continuously with $T$, even if Blue's public bits are filled in by a fixed strategy. This proves the reduction. $\square$

**What remains of the obstacle.** Here the checking games are available on a single board, on compatible plays, with a fixed starting row. The remaining assumption is that $B$ must admit every honestly defensible play. The numerical assertion only asks for **one side and one strategy**. On this particular board Red can simply choose the writing game and answer with 1 throughout as defender. The proof rules out enlarging the honest Blue payoff to a simpler pointwise payoff that suffices for triples. It does not rule out choosing sides and strategies by a different argument.

**Translation to §1.** The transmitted word there omits Blue's dummy opening. Decode the previous reply at move $t\ge 2$ from letter $t-1$ and put back the forced 1 at move 1. The writer and the error check use no other entries. Thus the entire three-play argument applies to $F_{\mathrm{word}}$.

### How many plays does the obstruction need?

**Two suffice when the initial input can vary.** Take $k=2$ and just the second and third games in that rule. When $[T_a]=\varnothing$, choose the starting row to encode $a$ exactly as the writer would. All entries are 1 or 2. In §1 use the word with the dummy opening removed. Every successful defense in the error game still has to name $d<m$ since it names $d$ after one attack. Thus the same $\Pi^1_2$ hardness holds for pairs when testing all bounded initial inputs.

**For a fixed starting input, two plays always admit a simpler classification.** The following variant of the finite question is provable from **one measurable cardinal**. Let $k$ vary as usual but use lists of length two and only the all-ones starting input. This holds for both forms of transfer.

To prove it, fix any infinite board. On each side let $A$ be the set of plays with an honest defense from the fixed input. This is analytic. Let $O(x,y)$ mean that the linked pair succeeds from that input at some finite cut. This is open. Use the payoff
$$
B=\{y\in A:\ \forall x\in A\ O(x,y)\}.
$$

Every universally defensible $y$ is in $B$. Follow any honest defense on $x$, then use universal defensibility on its output, and take the cut above both early bounds. Also $B^2\subseteq O$, since the first member belongs to $A$ and the second is tested against every member of $A$.

The excluded set $\{y:\exists x\in A\ \neg O(x,y)\}$ is analytic. Thus $B$ is the difference of two analytic sets, equivalently a difference of two coanalytic sets. In particular this $B$ cannot be $\Pi^1_2$-hard. This proves that three plays are necessary for the stated hardness with a fixed input.

**This difference bound is sharp for the classification.** Here is a single rule forcing any such $B$ to be hard for differences of analytic sets. Use two trees $S,T$ on positive integers. The test is
$$
[S]\ne\varnothing\quad\text{and}\quad [T]=\varnothing.
$$
It is complete for differences of analytic sets by the same tree representation, applied to each of two analytic predicates.

As above, Red's first two public bits select a game. Use the remaining odd and even positions to enumerate membership bits for $S$ and $T$, respectively. Red's tree moves are forced to 1. Blue opens with 1. A path test uses Blue's moves from move 3 on. Check each prefix as soon as the path digits and the relevant tree bit have arrived. An error claim names $d$ on move 2 and, at move $d+1$, requires that the incoming path digits would already have failed the indicated path test by move $d$. It uses exactly the same disclosure times as the original test. Thus claims about missing future digits are never accepted. Incoming path digits are read from move 3 on, ignoring earlier moves.

Give Red three choices of game.

1. Blue must follow $T$, playing 1 on move 2.
2. Blue must simultaneously follow $S$ and claim an error in the incoming $T$ path.
3. Blue must claim an error in the incoming $S$ path and play 1 after move 2.

In the middle game Blue still has to give the path digit due on the turn of the error check if that turn is at least 3. If the displayed test holds, the middle play is honestly defensible on every input. If $[T]\ne\varnothing$, the first play is honest and the ordered pair first, middle fails. If $[S]=\varnothing$, the last play is honest and the ordered pair middle, last fails. In each failing pair the error claim requires $d<m$, and the preceding defense has passed every check through $m$. These pairs already fail from all ones. The middle play is therefore in $B$ exactly on the indicated difference, as desired. This works for both the word and the whole-table questions.

**Consequence for the finite upper bound.** Use the difference-of-analytic payoff constructed above on each side of an arbitrary board. Together these payoffs cover the plays by §4. Apply [Martin, *Determinacy of Infinitely Long Games*, Theorem 5.2.31](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=252) to Blue's payoff. A measurable cardinal suffices for determinacy of these finite Boolean combinations of coanalytic sets on the binary game tree. If Red forces the complement of Blue's payoff, that complement lies in Red's payoff. Finish by the compactness argument in §4, using just pairs and the fixed input.

| What has to pass | Upper bound available here | Complexity of a sufficient individual payoff containing all honest plays |
|---|---|---|
| Pairs from all ones | One measurable | A difference of two analytic sets suffices and can be required |
| Triples from all ones | One Woodin | Can require $\Pi^1_2$-hardness |
| Pairs from every bounded input | One Woodin | Can require $\Pi^1_2$-hardness |

The last two upper bounds use §4 with the indicated list lengths for each $k$. The hardness examples need just $k=3$ and $k=2$, respectively. The table separates **proof methods**. It supplies no strict separation of the three arithmetic statements.

## 6. Which changes bring the upper bound down?

### Give each link a fresh opposing row

Keep arbitrary lists and a common cut. Allow a separately supplied opposing row with values in $[k]$ at each play. Require one public strategy to handle all such lists. This variant is provable in ZFC. A general reason applies to many suggested ways of tying the cutoffs together.

For a fixed infinite board and a fixed side let $A$ consist of pairs $(x,a)$ where there exists a private choice and an honest defense. This is analytic. Let $O$ be the open set of $k$-tuples of such input pairs on which there are private witnesses for a common finite cut, without transfer. We have $A^k\subseteq O$. Against each component use its honest defense, then take the maximum of the finitely many early bounds.

There is a Borel $B\supseteq A$ with $B^k\subseteq O$. To see it, enlarge the factors one at a time. The bad candidates for the current coordinate are the projection of the closed complement of $O$ restricted in the other coordinates to the previously chosen Borel sets or the remaining copies of $A$. That projection is analytic and disjoint from $A$. Use the Lusin separation theorem (Kechris, *Classical Descriptive Set Theory*, 14.7). At the end intersect the enlarged factors.

For each side declare a play acceptable if $(x,a)\in B$ for every allowed opposing row $a$. These play sets are coanalytic and cover the public plays. Indeed the actual infinite defenses already cover them cell by cell as in §4. The two failure sets are disjoint analytic sets. Separate once more and use [Martin's Borel determinacy theorem](https://annals.math.princeton.edu/1975/102-2/p06). The resulting strategy works on every tuple. The compactness argument of §4 finishes the finite theorem inside ZFC.

The same proof works with any open joint test containing the Cartesian power of the genuinely good input pairs. For the relay, the input to the second test is chosen by the certificate for the first. For example, suppose Blue must always play 1 in the first game, and in the second can open only if the incoming entry at $(2)$ is 2. Red always plays 1. Each game admits an honest Blue defense on a separately supplied row with a 2 there. The linked second game instead receives the first opening, a 1. In the word version the same example works with the first letter, since Blue's first reply is also 1.

### Pass arbitrarily many entries fixed in advance

There is a stronger deletion result. For each $k$ fix **any finite set of addresses** to retain in $w$ and fill the remaining cells with 1. The number retained can grow as fast as desired with $k$. Take board sizes large enough to contain all the addresses. The finite existence assertion is again provable in ZFC. This includes passing the one number that will drive the large examples in §8.

**Proof.** Fix $k$ and the addresses. In the infinite version there are countably many possible transmitted rows $C$, since each contains only a finite tuple of unrestricted integers. Use the discrete topology on $C$. Let $D$ consist of all allowed initial rows and all rows in $C$. We can use a disjoint union with tags for the two kinds of rows. The map forgetting the tag and viewing the row as an ordinary infinite input is continuous.

For either side consider the relation
$$
A(x,a,c)\quad\Longleftrightarrow\quad
\text{there is an honest defense on }x\text{ from }a\text{ transmitting }c,
\qquad a\in D,\ c\in C.
$$
It is analytic. A $k$-tuple of triples is linked if each output equals the next input, using the discrete transmitted-row component of $D$ for every input after the first. This condition is clopen. On linked tuples require a common finite cut and defenses producing the specified outputs. This is open, because fixing each output fixes only finitely many coordinates. Declare every unlinked tuple acceptable too. The resulting open set contains $A^k$. Enlarge $A$ to a Borel relation $B$ as in the preceding argument.

Now accept the public play $x$ when
$$
\forall a\in D\ \exists c\in C\quad B(x,a,c).
$$
Since $C$ is countable the existential quantifier preserves Borelness. The whole condition is coanalytic. As before the two sides' accepted sets cover all plays. Analytic separation and Borel determinacy supply the public strategy. On an arbitrary list choose the successive outputs in $B$ and then apply the open condition to the resulting linked tuple. Compactness and restriction give the numerical assertion. During restriction all retained addresses are present, even when the chosen cut is small. The finite output values and the entries needed to produce them are included in the bound obtained from the finite subcover. $\square$

**Why this matters for the full problem.** There each individual successful test still reads only finitely many entries. The proof just given needs the entries fixed before the cut and the defense are found. With the entire row as output, equality of that output to a prescribed infinite row need not be open, and existential projection of a Borel relation over it need not be Borel. Increasing a fixed finite allowance rapidly as a function of $k$ cannot get around this theorem. It says nothing about an allowance growing with $N$.

### Give each link its own cut

Keep the transfer. If each link can use an independent cut, choose a side and public strategy that works at each single play against **every** incoming row, with a cut allowed to vary. Then work through the list successively. Such a strategy already follows over PA from the one-cell bound in §7. At each fixed public play at least one side can handle every opposing row. Otherwise intersect the two refuting rows, contradicting the one-cell bound. Backward induction chooses a public strategy. The bound is sharp by taking a constant rule and ignoring the rows.

These changes isolate two issues. A common cut can have a finite cost even if no replies are passed. Passing replies becomes much more restrictive when an earlier defense must still work at the very cut the later game uses to inspect it.

## 7. Size of the first finite interaction

Ignore rows initially. Consider a single tree. Next allow Red's first public bit to choose between two trees. All other public bits do nothing. A choice of the Blue side must cover both trees at a common cut, since the tester can list both plays. Red need only choose one tree on which Red can defend.

Use the recurrences
$$
u_0=0,\qquad v_0=1,\qquad
u_{d+1}=1+v_d+(k-1)u_d,\qquad v_{d+1}=1+ku_d.
$$

The exact first universal sizes in these two classes are

$$
N_{\mathrm{one}}=k+v_{2k}+1,\qquad
N_{\mathrm{two}}=k+v_{2k}+u_{2k}+1 .
$$

In particular $N_{\mathrm{two}}$ is a lower bound on the full problem. The cutoff convention here allows the last cut $m=N$, with late replies up to and including $N$. This accounts for a difference of one from the earlier single-game note, which used an exclusive final cap.

| $k$ | One tree | Two trees selected by Red |
|---:|---:|---:|
| 2 | 24 | 44 |
| 3 | 551 | 1,097 |
| 4 | 34,958 | 69,910 |
| 5 | 4,069,017 | 8,138,027 |
| 6 | 746,325,380 | 1,492,650,752 |

**Proof.** Call a move small if it is among its player's first $k$ moves and has label at most $k$. At a history of small moves let $L$ be the cuts at which the mover can win as attacker and $R$ those at which the other player can win as attacker. The two attack games are different. A cut in both sets defeats both possible defenders.

Let $t$ be the least cut allowing a winning attack by the mover starting with a non-small move, or infinity. No cut $n>t$ belongs to $R$. Play the two attacks against each other. All moves of the first attacker have label at most $t<n$ and are valid as replies. As soon as the first attack goes beyond the small part, replies to it may be arbitrarily large up to $N$. The larger-cut attacker cannot exhaust its required play before the smaller attack must force a missed reply. Thus one of the purported winning attacks fails.

Writing $L_i,R_i$ for the small children gives

$$
L\subseteq [t,\infty)\cup\bigcup_i R_i,\qquad
R\subseteq (-\infty,t]\cap\bigcap_i L_i .
$$

For the constructions, equality holds if the only extra edge is a terminal one labeled $t$ in the range of allowed cuts. Even on the last small level the ensuing reply is due by move $k+1$. With $d$ possible small plies remaining, every nonempty $S\subseteq L\cap R$ has size at most $w_d=\max(u_d,v_d)$. If $L$ contains an extra cut below $\min S$, the bound is $u_d$. If $R$ does, it is $v_d$.

At depth zero only $t$ can be bad and no smaller cut can be in $L$ when $t$ is bad. In the induction assign each member of $S$ except possibly $t$ to a child with that point in $R_i$. Every child has $S\subseteq L_i$. If $R$ has a lower cut, every child has that lower cut in $L_i$, giving $1+ku_{d-1}$. At even $d>0$ the general bound is $1+kw_{d-1}=v_d$. A lower cut in $L$ puts a lower cut in some $R_i$, giving $1+v_{d-1}+(k-1)u_{d-1}$. At odd $d$ at most one child is assigned the minimum. All other assigned children have that minimum as a lower cut in $L_i$. This gives $u_d$ even without an extra condition. Here $u_d-v_d=(-1)^{d+1}$.

For sharpness build two types on consecutive blocks of the ordered cuts. Type U, of length $u_d$, puts the entire menu in $L$ and the block in $R$. Type V, of length $v_d$, puts the block and everything later in $L$, and the block and everything earlier in $R$. V at depth zero is the single terminal edge. Omit empty U blocks. Use the last cut of a block as the terminal edge. Partition the preceding cuts into $k$ U children for V. For U use a V child first, then $k-1$ U children. The children have depth parameter $d-1$ and distinct small edge labels. The equalities above check the induction.

At the root $d=2k$. V realizes the claimed single-tree obstruction. For two trees, if Red cannot defend on either tree then $L$ is the full menu on both. Partition the menu of bad cuts between their two $R$ sets, assigning the minimum to just one. That tree can cover at most $v_{2k}$ assigned cuts and the other at most $u_{2k}$, since its $L$ contains the earlier minimum. These capacities are attained by V on the initial block and U on the remaining block. For smaller menus delete terminal edges above the last actual cut. They could not be used as attacks or as replies in the small part. This proves both formulas. The argument is finitary and formalizable in PA.

## 8. One transmitted reply can force a long sequence of choices

Write $M(k)$ for the first universal size in §2 and set $u=u_{2k}$ and $v=v_{2k}=u+1$.

**Theorem.** Even if the rule ignores the public play and reads just **one number** from Red's row, we get

$$
M(k)\ \ge\ k+k^{k-1}v .
$$

The same construction works for a list of any length $2\le h\le k$, giving $k+k^{h-1}v$ with that list length. This is a bound on board size. The function on the right is elementary, so it gives no independence result.

| $k$ | First size for one tree | First size for two public outcomes in §7 | Lower bound using one reply |
|---:|---:|---:|---:|
| 2 | 24 | 44 | 44 |
| 3 | 551 | 1,097 | 4,926 |
| 4 | 34,958 | 69,910 | 2,236,996 |
| 5 | 4,069,017 | 8,138,027 | 2,543,131,880 |
| 6 | 746,325,380 | 1,492,650,752 | 5,803,426,100,454 |

**Idea.** A successful Blue defense must say which subinterval contains the cut. Red can ask for that information by attacking with 2. The next tree is selected by the answer. After $k-1$ such questions the cut has been located in a block short enough for one tree to defeat the defense there. The answer has to be truthful because a different Red attack checks the lower endpoint and a third checks the upper endpoint.

**Construction.** Set $N=k+k^{k-1}v-1$. Build a rooted tree of intervals, starting with all cuts $[k+1,N]$. There are $k$ levels including the root. The bottom intervals have length $u$. Each other interval consists of $k$ child intervals of equal length, with one intervening integer between each two children. An interval $d$ steps above the leaves has length $k^d(u+1)-1$, as required.

Give each node a distinct positive number strictly below the first cut of its interval. Number the leftmost path $1,\ldots,k$ in order, then the remaining nodes consecutively. This works because every other interval starts at least $v$ later, and $v$ exceeds the total number $1+k+\cdots+k^{k-1}$ of nodes. Indeed $\min(u_{d+1},v_{d+1})\ge 1+k\min(u_d,v_d)$. Unused numbers refer to the root.

The number in Red's row at the string $(2,2)$ selects the current node. It is visible in round 1. For Blue defending, after the first play this number is precisely the previous $f((2))$, the reply to the single attack 2. For Red defending, Red is free to pick any node. The following rule defeats Red even with that freedom.

At a leaf use the type U game of §7 on its interval. At an internal node $[a,b]$ write $[a_i,b_i]$ for the children from left to right, $c_i$ for their numbers, and put $L_i=a_i-1$ and $H_i=b_i+1$. In the associated game Blue first chooses $i\in[k]$. Red has the following options.

| Red's move | Rest of the game |
|---|---|
| $H_i$, available only for $i<k$ | Ends immediately. |
| $1$ | Blue may play $L_i$ and end, or play 1 and allow a final Red move $a$. |
| $2$ | Blue may play $c_i$ and end, or play 1 and allow a final Red move $a$. |

Every move listed is in $[N]$. We have $2\le c_i\le L_i$ and $L_i\ge k$. There are no other legal moves. In particular there is no $H_k$ edge, even when $b<N$.

**Why Blue fails.** Start with the all-ones row and repeat the same compatible public play. Assume $m\in[a,b]$. The fallback 1 loses to $a\le m$. The responses to attacks 1 and 2 have to be strictly below $m$, so Blue needs $L_i<m$. Also $m<H_i$ is necessary for $i<k$, and is automatic for $i=k$ within this node. These requirements hold exactly on child $i$. In that case Blue has a defense but it must answer 2 with $c_i$. At a gap there is no defense. Otherwise the process continues at the unique child containing $m$. If the process reaches a leaf, the type U game prevents a defense there. This uses at most $k$ plays.

**Why Red fails.** The leaf games defeat Red at every cut. At an internal node, for $m\ge a$ Blue attacks with an $i$ for which $L_i\le m$ and either $i=k$ or $m\le H_i$. These intervals cover all such cuts, including those above $b$. A terminal answer $H_i$ is unavailable or too large as a reply. After 1 or 2 Blue attacks with $L_i$ or $c_i$, respectively, and ends the game. If $m<a$, Blue attacks with $k$ and then 1. The required Red reply $a$ is too large, since the two attacks still form a string in $S_k$. Thus Red cannot defend even on the first play. By the restriction argument of §4 this proves the lower bound. Using only $h$ levels proves the stated variant.

**A control on exactly the same board.** Pass just the private choice under the prefix 1 and fill the other entries with 1. Blue can now use $m=N$ throughout. The first node is on the leftmost path because the initial entries are at most $k$. Every internal node there allows the last child, since $L_k<N$ and there is no upper edge. At the leftmost leaf the cut exceeds its block, where the terminal edge used in §7 lets Blue win. Every subsequent node is the root. The very same argument works with independent bounded rows at every play. The earlier response is doing work even though the rule ignores the public bits.

At $k=2$ the root covers cuts 3 through 43. The first child covers 3 through 22 and the second 24 through 43. Cut 23 fails immediately. In the two other cases a successful reply to 2 must be 2 or 3, respectively, selecting just the leaf that defeats Blue at that cut.

**For the word problem.** Interchange Red's options 1 and 2 at the internal nodes, with their respective continuations. Read the first letter of Red's word. It now transmits $c_i$ as the reply to attack 1. In the argument for $m<a$, Blue still uses the fallback 1 after either Red choice. Thus the entire lower bound applies to §1, without needing a whole reply table.

## 9. Why trying to force the honest classification directly runs into another problem

Here is a second limit on the reversal, independent of descriptive set theory beyond compactness. Fix an infinite board and $k$. Call a $k$-tuple **bad for Blue** if some starting input with values at most $k$ has no common finite cut and linked witnesses. Define bad for Red in the same way.

Each family of bad tuples is closed. Indeed success on a tuple and input is open. Projecting its closed complement over the compact space of bounded starting inputs preserves closedness.

Consider all assignments of a color Blue or Red to every public play such that no bad tuple for a color is entirely that color. Such assignments exist. Assign each play any honestly defensible side. For a tuple in one color use the honest defenses successively and choose a sufficiently large common cut.

**Proposition.** The set of plays that *every* such assignment must color Blue is $F_\sigma$, a countable union of closed sets. The same holds for Red.

**Proof.** Each bad tuple gives one Boolean clause on the colors of its entries. If additionally requiring Red at $x$ is inconsistent, compactness of propositional logic gives a finite family of clauses already proving this. There are only countably many abstract patterns of finite refutations, with one distinguished variable for $x$. For each pattern the set of ways to assign public plays to its variables respecting the required bad tuples is closed in a finite product of compact spaces. The projection to $x$ is compact. Distinct variables may be assigned the same play because identification preserves inconsistency. Union over all patterns. $\square$

This explains a real obstruction to turning §5 into an arithmetic lower bound. Even by adding auxiliary public plays and arbitrarily many closed constraints of this kind, one cannot force a pointwise $\Pi^1_2$-complete answer at designated plays varying continuously with the input, if one uses only the requirement that both colors respect their tuples. Something about **strategies** would have to do additional work.

A useful reformulation is to ask whether one of the two players can choose a strategy whose compatible plays contain no tuple bad for that player. This is exactly the infinite-board finite-cut question used in §4. A determined coloring respecting all clauses would suffice. The requirement in the question is weaker, since the successful strategy need only avoid bad tuples within its own compatible plays. The outstanding issue is the special form of the closed constraints produced by passing replies.

## 10. Next question and checks

**My priority is to try to prove $F_{\mathrm{word}}$ in ZFC.** A concrete approach is to seek a determined coloring respecting the two families of bad tuples in §9, allowing the coloring to discard honestly defensible plays. The first falsification test is §5. Any proposed construction that automatically keeps every honest play on each side and uses coanalytic acceptance sets fails there. A second approach is to refute a particular strategy by producing a tuple of compatible plays, then study how a refutation for the other player can interact with it. Encoding a complicated property at a single play is no longer the target.

**Prior work.** The relevant nearby mechanisms are [Taranovsky's finite estimators, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html), [Steel's tower flipping lemma, Lemma 2.1](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf), and [the earlier project work on integrating strategies, §6](../integrating-strategies/integrating-strategies.md). Taranovsky's games can be checked after the estimator is supplied. Adequacy of the estimator involves infinite data. Steel's lemma uses highly complete input measures and gives a new representation. Here there are no measures or adequacy tests in the finite problem. I did not find the relay rule or a calibration of it in the targeted search. The argument uses a consequence of one Woodin. I have no construction of a finite measure flip.

**Finite checks.** The companion script, `check-woodin-relay.py`, uses minimax to check the extremal one-tree and two-tree constructions at $k=2,3$, including every smaller board size for the two-tree example at $k=2$. It checks the false-defense example for cuts 3 through 10 and 21,632 combinations of a finite tree, a word and a cut for the error detector. It also checks 40,800 possible error claims for the word timing in §5, using a seeded sample of membership schedules and path digits at cuts 4 through 15. Of these, 8,308 identify actual failures. For §8 it checks both $k=2$ and $k=3$. It tests every node against every cut for Red, enumerates the possible transmitted answers on each internal interval, and follows the forced sequence for every cut from the root. The script does not decide $F$, independently verify optimality for arbitrary games, or formalize the set-theoretic proofs.
