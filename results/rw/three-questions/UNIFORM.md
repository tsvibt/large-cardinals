> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rw-three-colors, commit 640fcc1b1ecb, path jobs/2026-12-27-rw-three-colors/UNIFORM.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The two reductions in "From registration to uniform offers" and "From one coloring back to feedback", as steps in the proof that Three Questions, Extremal Trees and Finite Pile are each equivalent to RW over PA, are checked by a second reader (Claude, claude-opus-5-6). Changes at import: 7 links remapped; working-process remarks restated or cut. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-rw-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md), for that claim only.

# Three colors, three levels

27 December 2026 · [Earlier three-color game](README.md) · [Replay Windows][rw] · [Small checks](uniform-check.mjs) · [Project criteria](../../../method/criteria.md)

**One coloring. One parity. The same move at every coordinate.** I recommend this version over the earlier three-color game. The proof below gives finite reductions in both directions. This is a paper proof, with local computational checks.

## The question

Let $X$ be the binary words of length $N$. A **$p$-set** is a maximal subset of $X$ in which every two distinct words have a longest common prefix of parity $p$.

Given any three-coloring of $X^k$, choose one parity $p$ for the entire game. Build $k$ points of $X^k$, one at a time. At each coordinate you offer a $p$-set and your opponent picks a word from it. **The same initial tuple must always get the same offer.**

At level $t$ a point sees all colors possible when only the first $t$ bits of each word are fixed.

> For every $k\ge1$, is there an $N$ for which you can guarantee **three distinct levels** in $\{1,\ldots,N\}$ at which every point you built sees a number of colors of parity $p$?

The three levels are common to all points and may be chosen at the end. The coloring is fixed and public. The first offer at a tuple may depend on the history. The empty tuple counts, so the first offer is common to all plays. Here and below a coloring may omit colors. Maximality is by inclusion, and the prefix parity refers to the length, including length zero. Color counts use the entire ambient product.

**Example.** Let $N=4$. The words $0000,0001,0100,0101$ form an Odd-set. Color a tuple by the third bit of its first word, with a third color used if that word starts with 1. Always offering this set gives color counts $2,2,1,1$ at levels $1,2,3,4$. It meets the Odd target at only two levels. If instead the color within the first-bit-0 half depends on the **second** bit, the counts become $2,1,1,1$ and the offer succeeds at levels 2 through 4. This illustrates why color counts include points outside the offers.

### An even more symmetric version

Use $k$ colors, build $k$ points of $X^k$, and ask for $k$ consecutive levels. One may even require that each point see **the very same set of colors** throughout that block, with its cardinality of the chosen parity. Different points can see different sets. This has the same strength.

## Two sharp boundaries

A $p$-set is exactly a binary tree of possible words where, numbering bits from 1, **you fix each bit of parity $p$ as a function of earlier bits, and leave the other bits free**. Indeed, a split at bit $i$ gives common prefix length $i-1$. Thus the chosen parity forbids splitting at your own bits. Maximality forces both children at every other split, since one can add a word through a missing child there. Conversely an excluded word first leaves the tree at a forbidden split. In particular for $N=2n$ every offer has size $2^n$.

This gives an elementary strategy for a **fixed** test level. Solve the finite alternating-bit game on the $k$ successive words by backward induction, restarting each word with Odd. The winner at the end of the tuple is the parity of its color count at the test level. Choose that winning side and make the offers given by its strategy, publishing all its bit decisions for each next word at once. This works for arbitrarily many repetitions.

* **Two colors.** With only two colors the count decreases from 2 to 1 at most once. Solve at level 3 with $N=5$. Odd then wins throughout levels 3 through 5, and Even throughout levels 1 through 3.
* **Two levels.** With any number of colors take $N=3$. If some point has an odd count at level 1, choose Odd and fix the first bit of every word as in that point. Levels 1 and 3 work. Otherwise all level-1 counts are even. Solve at level 2. If Even wins use levels 1 and 2, and if Odd wins use levels 2 and 3.

Thus the corner **three colors and three levels** is the first one that could have the proposed strength. This differs from the [earlier game](README.md), where many adaptive colorings and separate parities made two levels sufficient.

## Proof outline and quantitative statement

Write $U_a(d,r,b,N)$ for the game with $a$ colors, arity $d$, $r$ paths and $b$ common levels. Write $U_a^+$ for the stronger constant block version above. All parameters are positive. The main test is $U_3(k,k,3,N)$.

Use two versions of [Replay Windows][rw]. In the registration game $q(d,k,M)$, at each of $k$ rounds the opponent supplies a table

$$
R(x,y,z_1,\ldots,z_d)\in\{0,1\}^M
$$

on $M$-bit words. Output bit $i$ uses only input prefixes through $i$. Keeper declares A or B and a permanent public strategy for that side of the play $x_1,y_1,\ldots,x_M,y_M$. The opponent may select any registration and compatible bit play. The $z_i$ are then chosen whole in order, alternating from A, with Keeper playing the declared side. Alternatively the opponent may resume any earlier play immediately before any whole-word move, retaining all preceding choices. Every prefix stays available.

A completed row is live for A and quiet for B. From $p_0=k$, Keeper chooses strictly increasing cuts through $M$. On $(p_{j-1},p_j]$ every strictly older live result must hit (have a 1) and every strictly older quiet result must miss. In the original feedback game $R(d,k,M)$ there is one fixed causal table $F(s,x,y,z_1,\ldots,z_d)$ with an extra start word. Instead of registering tables, Keeper initially designates the section at $0^M$ and independently designates the section of each output on birth, before the cut. Every such occurrence is playable.

The diagonal sentences for registration and feedback are equivalent by the [existing finite simulations][sim]. Here are the two new arrows, allowing direct entry through registration and direct exit through feedback.

1. $q(K,K,M)$ implies $U_a^+(d,r,b,\lfloor\log_2(M+1)\rfloor)$ for $K=10(a+b+d+r+1)^2$.
2. $U_3(L,L,3,N)$ implies $R(k,k,\lfloor N/2\rfloor-1)$ for $L=10(k+1)^2$. The argument also works with the strengthened $k$-color form at size $L$, by using only three colors and retaining three of the levels.

All size bounds are deliberately loose. Each step uses finite bounded tables, finite histories, and induction on explicit natural-number budgets. This proves equivalence over PA with the direct finite minimax encodings. The arguments below do not invoke determinacy, nonstandard models or compactness. They have not been formalized in Lean.

## From registration to uniform offers

The key fact is that **a fresh game beginning at a reached prefix must get the same side as its parent**. This lets one publish a whole new set of bit decisions at each coordinate, even though $Q$ itself only publishes the decisions for its first word.

### Producing the registrations

Let $\lambda(j)=\lfloor\log_2(j+1)\rfloor$ and $N=\lambda(M)$. When a tuple prefix $u$ of length $i<d$ is first visited, register a table with the following rule.

* Treat $u$ as fixed data. The next word interleaves $x_1,y_1,x_2,y_2,\ldots$ truncated at $N$.
* Each of the remaining $d-i-1$ words is obtained from **two** tail moves. A supplies a table of decisions for the odd bits and B supplies the free even bits. To choose bit $h$ odd after history $v$ of length $h-1$, read A's code at address $2^{h-1}+\operatorname{val}(v)$, counting from 1. Even bit $2l$ is B's bit $l$. Ignore all unused tail moves.
* At physical time $j$, return 1 just when the resulting tuple sees an odd number of colors at level $\lambda(j)$.

This is causal. Up to logical bit $h$ the strategy addresses are at most $2^h-1$. Also, to find a color set at a level, only prefixes through that level are needed. A's public policy yields an Odd-set, B's an Even-set. The unseen portion of the public play beyond the required bits can always be completed compatibly. For a fresh registration use an arbitrary completion if needed, since the registration will remain available. Cache the offer for each tuple prefix.

### Why the side cannot change

Suppose the registration at $uw$ has the opposite side from the registration at $u$, where $w$ belongs to the offer at $u$. Start the parent on its compatible word $w$. We match its first pair of tail moves to the child's public word.

* **Parent A, child B.** Obtain the parent's A code. With this fixed odd-bit strategy and the child's public even-bit strategy, compute their joint word by alternating the bits. Supply its even bits on the parent, resuming just before B if needed, and use the same word for the child.
* **Parent B, child A.** Submit the child's public odd-bit strategy as the parent's A code. Fill entries on unreachable histories arbitrarily. The parent's B move gives a word compatible with the child's policy, so use it on the child.

After these moves the remaining meaningful whole-word moves are aligned. The two registrations have opposite sides. Complete both plays provisionally. At the first mismatch, take the word selected by Keeper on one play and supply it on the other, resuming the latter immediately before that move. This strictly increases the common prefix of relevant moves. After at most $2d$ such repairs the two output rows are identical and carry opposite designations. One more inspection is impossible.

With enough spare rounds this contradiction excludes a disagreement already at designation time. It is a hypothetical continuation, so successful play pays no cost for it. Starting with the empty prefix, all the offers consequently have one common parity. This is also why a single registration with no further calls would be insufficient for the proof.

### Obtaining the common levels

Whenever a point is completed, play the registration for its last coordinate at the selected word. Its output is exactly that point's color-count parity at $\lambda(j)$. Thus at most $rd+r$ rounds suffice to record all the required rows. All subsequent registrations and plays can be auxiliary ones.

We use the [four-round jump][num] from the registration argument. Here is a proof for convenience. At physical cut $m$ with four rounds left, submit the table zero through $m$ and thereafter equal to

$$
[x_{m+1}=[i\le j]],\qquad i=\operatorname{val}(y_1\cdots y_m).
$$

The brackets denote a bit. If B is declared, play twice with A inputs agreeing up to $m$ and differing at $m+1$. They give complementary rows after $m$, impossible for two quiet rows at inspection three. If A is declared, its answer $h(i)$ is fixed by the first $m$ free bits. An answer zero at 0 loses immediately on inspection. At the first zero $i>0$ play $i-1$ and $i$. Any interval hitting both results must contain $i-1$. The third and fourth inspections cannot both do so. Therefore every answer is one. Playing the largest input forces the cut after two rounds to be at least $2^m-1$. Each of the extra plays can use a filler registration.

Apply the jump $r(a-1)+1$ times in successive two-round blocks. Each block reaches at least $b$ distinct consecutive logical levels, since its initial physical cut $m\ge K$ gives $\lambda(m+1)\le m-b+1$ and the ending logical level is at least $m$. The function $\lambda$ skips no integer. On each of the $r$ points the set of possible colors shrinks by inclusion, with at most $a-1$ strict changes. Hence some block contains no internal change for any point. Its rows are all inspected, so every level it covers has the chosen parity for every point. The stated $K$ covers the regular rounds, two spare rounds for the last jump and more than the $2d+4$ rounds needed for any hypothetical disagreement.

## From one coloring back to feedback

Assume the three-level game is won at $L=10(k+1)^2$ and length $N$. We use only that there are at least three good levels. Necessarily $N\ge3$. Set $n=\lfloor N/2\rfloor$, $m=n-1$. The coloring can be defined for small lengths by using an arbitrary constant table if $m\le k$. The forcing argument itself will rule out those lengths.

### Specifying the coloring by its counts

The tree reading the $L$ words one column at a time has branching $2^L$. Prescribe a size in $\{1,2,3\}$ at each node, nonincreasing down branches and 1 at the leaves. Every such prescription is realized by a three-coloring. Give a node of size $s$ its $s$ colors in cyclic order. To child $i$ give the requested number of consecutive colors starting at $i\bmod s$. The children cover the parent since there are at least $s$ of them. The singleton leaf sets give the coloring, as is verified by induction upwards.

Use size 3 at the root and level 1, and size 1 at level $N$. On the interior levels $2\le t<N$ use scale $j=\lfloor t/2\rfloor$. Each scale has at most two levels. At scale $j$ we can read the first $j$ odd bits and first $j$ even bits of every coordinate. We call these the two tracks. Our counts on the interior depend only on these tracks up to $j$.

In what follows the symbol **Odd** or **Even** denotes the one global parity chosen by the player offering sets. A and B denote the two sides of a simulated RW game. Each play of length $L$ is a tuple of $L$ words. All unused coordinates and bits are ignored. Whenever we want to revisit a tuple prefix, we select its previous words again. The repeated-offer rule guarantees that we can.

### The first coordinate and the test for space

The first even bit of word 1 selects one of two cases. In the auxiliary case, let $b$ be the position of the first 1 in the even track of word 2, with default $n+1$. The sizes on interior scales are 3 before $b$, 2 at $b$, 1 afterwards. In the ordinary case use the following construction.

### Encoding the feedback table

Fix any causal RW board $F$ on $m$-bit words, with $k$ whole-word moves. The ordinary case of the coloring represents a play of that board and two further choices.

| Coordinate | Information read |
|---|---|
| 1 | After the case bit, the next $m$ even bits are the start $s$. |
| 2 | The first odd bit announces a claim A or B. |
| 3 | Under claim A, read $x_i,y_i$ at bits $2i-1,2i$. Under claim B, use $2i,2i+1$. |
| $4,\ldots,k+3$ | Read the $k$ whole words $z_1,\ldots,z_k$, alternating ownership from A. |
| $k+4$ | B supplies a number $b$ by the number of leading zeros on its track, from 0 to $n$. |
| $k+5$ | A selects an early or late test with the first bit of its track. |

From coordinate 4 on, use the odd track for the claimed side and the even track for the other side. A whole word uses the first $m$ bits of the indicated track.

Let $r=F(s,x,y,z_1,\ldots,z_k)$. On interior scale $j$ the two tests are

$$
E_j=[j\le b],\qquad H_j=[\,\exists i\ (b<i+1\le j\ \land\ r_i=1)\,].
$$

They are known at scale $j$. In particular a hit at $i$ is used only from scale $i+1$, allowing for the tag on $s$ and the shifted bit play. For $H_j$ one can test $b<i+1$ by checking for a 1 through position $i+1$. Assign sizes as follows.

| Claim | Early selected | Late selected |
|---|---|---|
| A | $2+E_j$ | $2-H_j$ |
| B | $1+E_j$ | $3-H_j$ |

All four entries are nonincreasing in $j$. The selected test and claim are known already at scale 1. Thus the prescribed sizes are realized by **one** coloring. Its crucial property is that the size is odd exactly when the selected test agrees with the claim, interpreting A as true and B as false.

### Why the global choice must be Odd

Suppose the strategy chooses Even. The opponent then controls the odd bits. Choose a word 1 from its offer. If the auxiliary case results, Even succeeds at no more than two physical levels, already a loss. Otherwise retain this very word 1 on two paths and make opposite claims at word 2. This is possible because its first bit is free.

We can make the decoded input and both final choices identical on the two paths.

1. Visit both prefixes through word 2 to learn the two word-3 offers. Under the A claim the offer fixes the B responses. Under the B claim fix the initial unused odd bit arbitrarily. This offer then fixes the A responses. Play these two bit strategies against each other. Their common $(x,y)$ can be selected in both offers, with the indicated offset. Any unused suffix can be completed legally.
2. For each later meaningful coordinate the specified track is even on one path and odd on the other. On the path where it is even, select any offered word and observe the track. On the other path copy that track as the free odd bits. The two words themselves need not coincide. Retain each path's actual words for future visits.

Provisional completions never hurt the argument, since the win must cover all of them. Two scouting plays and at most two plays per further coordinate, with two extra if desired for the public word, suffice. This costs at most $2k+8$ plays. The resulting opposite claims see opposite parities on every interior level. Both endpoint sizes are odd. This refutes Even.

### Simulating feedback online

We now have global Odd. Hence the opponent controls the even bits, including the case, the start, and the auxiliary marker. At any partial history let $S$ be the set of scales $j$ represented by an **interior** level at which every completed tuple has odd count. It is nonempty since any completion of the history needs three levels and there are only two endpoints. It can only shrink. By the auxiliary case we can remove any specified scale $j$ in one play, simply by choosing $b=j$.

Start by excluding scales $1,\ldots,k+1$. If fewer than $k+2$ scales exist, removing all of them already contradicts a winning strategy. Since all scales are at most $n$, we have $m=n-1>k$. Henceforth for the current RW cut $p$, initially $k$, maintain

$$
                          p+1\le j \quad(j\in S).
$$

**New start.** Realize its tag and bits on word 1 on an ordinary play. Fix any unused free bits consistently. The claim forced in word 2 is its designation. Choose a representative word 2 and read the public offer at word 3. In the A case it determines the required $x$ strategy. In the B case the offer fixes the unused first bit of word 3. With this bit retained, the response at bit $2i+1$ depends only on the free $x$ bits through $i$, giving the required $y$ strategy. Finish this scouting play arbitrarily. Remember the representatives. This can be done for the seed, and immediately when a new row is issued before the RW cut. Repeated starts may share their representatives.

**New play or replay.** Return to the designated prefix. The supplied compatible bit play can be selected in word 3, or the earlier decoded history can be retained through any requested boundary. On the whole words the claimed side is read from the track controlled by the offer. Choose irrelevant free bits there canonically, and let the offer supply its moves. On the other moves specify the desired free bits and ignore the response track. Store the actual tuple prefixes as well as the decoded history. Thus the result $r$ is fixed before the marker and test. The offer on a later visit may constrain us to repeat a decision, which is always legal in RW.

**New quiet result.** Under claim B the offer supplies $b$. Keep its actual word and select the early and late tests on separate visits to that same prefix. They must both be false throughout $S$. Hence $b<j$ and there are no hits with $b<i+1\le j$ for any $j\in S$. Record $b$ for the birth cut. For a new live result make any legal choices of marker and test and keep the prefix before the marker.

**Advance the cut.** Use an auxiliary play to exclude scale $p+1$, so every surviving $j$ is at least $p+2$. For every strictly older live result, return just before its marker and set $b=p+1$ using the free bits. The early test is false on all surviving scales. Odd under claim A therefore forces the late test. The first hit $i>p$ exists and satisfies $i+1\le j$ throughout the remaining $S$. Record that $i$.

Set $p'$ to the maximum of $p+1$, these recorded hits and any newborn quiet bound. Then $p'+1\le j$ throughout $S$, so $p'\le m$. Every older live row hits $(p,p']$. For an older quiet row its own birth cut was at least its recorded $b$. For every $p<i\le p'$ we have $b<i+1\le j$, so there is no hit. This proves the RW inspection rule, including the exception for newborns.

All this uses only the current play history. The set $S$ certifies the inequalities. No final level is guessed. The total cost is at most

$$
(k+1)+(k+1)+k+k+k+\binom{k}{2}\le L
$$

for initial exclusions, start designations, main plays, extra quiet tests, strict advances, and older live probes. The counterfactual Even argument is a separate branch. This proves the lower simulation.

## A version without players

Here is a second way to describe the commitment condition. It uses ordinary partial strict contractions and one-point extensions.

Fix $p$, let $\mathcal H_p$ be the set of all $p$-sets, and let $D=\{1,\ldots,s\}$ where $s$ is their common size. Regard each $H\in\mathcal H_p$ as its increasing enumeration $H:D\to X$ in lexicographic order. Use the usual prefix metric on tuples over either alphabet, with distance $2^{-h}$ for distinct tuples having exactly $h$ common initial entries.

Start with all partial strict contractions

$$
             f:D^k\rightharpoonup\mathcal H_p^k
$$

for which three common levels have color counts of parity $p$ at every point

$$
       (f(u)_1(u_1),\ldots,f(u)_k(u_k)),\qquad u\in\operatorname{dom}f.
$$

One deletion step simultaneously removes every map $f$ for which **some** $u\notin\operatorname{dom}f$ admits no extension of $f$ to $\operatorname{dom}f\cup\{u\}$ still in the current family.

> For every $k$ does some $N$ guarantee that for every three-coloring of $X^k$, the empty map survives $k$ deletion steps for at least one parity?

**Proof of equivalence.** Strict contraction says that inputs agreeing on $i-1$ coordinates get the same first $i$ offers. Thus one can treat a tuple of ranks $u$ as instructions for picking one member of each successive offer.

A winning game strategy for $r$ paths gives survival for $r$ deletions. On a request for a new input $u$, follow the strategy once, picking according to the ranks in $u$. Enter the resulting $k$ offers as $f(u)$. Earlier common ranks produce identical words and hence identical subsequent offers. All current points can still share three levels because the history extends to a win. Induct on the remaining number of requests.

Conversely, $r(d+1)$ surviving steps for dimension $d$ suffice for $r$ paths. Whenever the next offer is needed, extend the current input ranks by arbitrary ranks to a full input, and use one surviving extension if it has not already been entered. Strict contraction makes the next offer independent of that arbitrary suffix in every subsequent extension. The opponent's selected word determines its rank. At the last move the input so completed might still be absent from the domain. In that case one more request is needed to certify its color counts. This accounts for the extra step per path. Identical initial **words** yield identical ranks inductively, so the game respects repeated offers.

To use the diagonal deletion assertion at a larger budget, pad a $d$-coordinate coloring to dimension $K\ge r(d+1)$ by ignoring the final coordinates. Use rank 1 for the padding at certification. This has no effect on the color sets. Taking $d=r=k$ gives the desired reverse implication. Conversely $k$ paths directly suffice for $k$ deletions. This comparison concerns the single universally quantified numerical assertions.

## Interpretation and prior art

The finite interaction comes from determinacy of a succession of bit games. A single path has the pattern of a game of length $\omega\cdot k$ with its words truncated. Theorem 2.1 in [Aguilera, Müller and Schlicht](https://arxiv.org/pdf/2011.04947#page=2) records the folklore equivalence between projective determinacy and determinacy of clopen games of lengths $\omega\cdot k$ for all finite $k$. The finite argument replaces an appeal to determinacy at the next word by a new registration and a contradiction if the two strategies disagree. Publishing whole offers, reusing them, and sharing the test levels give the reversal.

The graph of prefix parity is independently familiar. The $p$-sets are the finite maximal homogeneous sets for the coloring called $c_{\min}$ in [Geschke, Goldstern and Kojman, Definition 2.8](https://www.math.uni-hamburg.de/home/geschke/papers/ContRamseyU_rev7_3.pdf#page=6). Related tree Ramsey theorems seek strong subtrees with monochromatic level products. Here we count colors in balls of the ambient product after a succession of choices. The partial-map operation has a precedent in the [extension tests of constraint satisfaction](https://new.aaai.org/Papers/AAAI/2000/AAAI00-027.pdf). For earlier finite approaches to projective determinacy compare [Taranovsky, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) and the [RW audit][audit]. I found no previous statement of this particular finite question. Priority remains open.

**Why a single coloring can work.** Using a single initial public strategy followed only by whole-word decisions was an elementary-looking simplification with a [ZFC upper argument][one]. Here a new public offer is needed after **every** new tuple prefix. Even one fixed coloring can require different public bit strategies at all those prefixes. Its finite witness is a strategy for offering homogeneous sets and keeping color counts compatible. Its less visible freedom is the number of different continuation games in a single colored product. This should still be kept in mind in assessing the project criterion. The lower proof uses the original causal board with an input word, without a decoder of arbitrary submitted games.

**Scope.** This transfers the bounds of RW, without sharpening them. The [Replay Windows notes][rw] report an upper theorem in Lean from infinitely many Woodin cardinals in Mathlib's set universe and a [PA implication to consistency with one Woodin][woodin] conditional on the Koellner–Woodin coded-model input. The separate internal upper derivation and that external input are not proved here. The conditional comparison below the Laver period benchmark in the [project audit][audit] is unchanged.

**Checks.** Run `node uniform-check.mjs`. The local tests verify all 72 maximal offers of both parities on length-four words, 8,192 crossings of the two claims, 525,090 prefixes of delayed decodings, and 188,372 instances of the test counts and marker inequalities. These checks examine the key finite constructions, not all strategies or the quantified result.

**Decision.** Continue with the one-coloring statement. The next question I would investigate is the role of publishing an entire offer. If only successive bits of the offer are revealed as the opponent descends the word, with each revealed decision binding on all later visits to its bit history, does the resulting assertion still imply RW? The present lower proof reads full strategies for a new start, and would need a new argument under that restriction.

[rw]: ../replay-windows/README.md
[num]: ../replay-windows/numerical-finitization.md
[sim]: ../../../lean/replay-windows/Replay/Simulation.lean
[woodin]: ../../../lean/replay-windows/ONE-WOODIN.md
[audit]: ../replay-windows/replay-windows-audit.md
[one]: ../replay-windows/one-game-investigation.md
