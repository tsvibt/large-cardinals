> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/One-extra-square-after-a-grid.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# One extra square after a grid
### A finite question between two depths of Replay Windows

28 December 2026 · Research draft for the large-cardinals project

**Question.** If a contest gives priority to the first successful entry of a square array, does adding one entry *after the entire array* increase the strength of the assertion that arbitrarily long contests can be won?

I get two finite reductions and a set-theoretic upper bound. The target lower bound is open. These are paper arguments. The project’s Lean proof about eliminating a final variable in an **infinite** game and the new finite reductions have different conclusions.

## 1. The finite game

Fix $N>k\ge1$. A word consists of $N$ bits. A table $P$ takes three words $x,y,z$ and returns a word. Bit $t$ of the result uses only the first $t$ bits of each input. Call a 1 in a result a flash.

A board consists of the following ordered list of entries.

- First come the squares $(i,j)$ of an $N$ by $N$ grid, numbered from zero, in row order with the column changing fastest. Even columns belong to A and odd columns to B. Each square carries its own table. Its output at $t$ must be 0 unless $i,j<t$.
- Next comes one extra A entry, with its own unrestricted prefix-dependent table.
- Last comes a B entry whose output is always all ones.

A bid consists of an entry and a word $z$. Its result at $x,y$ is the corresponding table output. Ties in entry do not arise across sides.

Start with $p_0=k$. Play $k$ rounds.

1. Your opponent gives a new board. Choose A or B for it and publish a strategy for that side of the alternating bit play $x_1,y_1,\ldots,x_N,y_N$, A writing $x$. That strategy is binding for this board.
2. The opponent chooses **any** board presented so far, a bit play complying with its strategy, and a bid belonging to the other side on that board.
3. **Dispute or beat the bid.** Either record its result as quiet, or submit a bid of your side at a strictly earlier entry and record your result as live.
4. Choose $p_{r-1}<p_r\le N$. In $(p_{r-1},p_r]$ each live result from a **previous** round must flash, and each previous quiet result must have no flash.

All choices are visible. There is no test of the new result until the next round. Each round adds just one result.

Write $G^+$ for the assertion that for every $k$ some $N>k$ lets you win. Delete the extra A entry for $G$. Both are $\Pi^0_2$ sentences by finite backward induction. The whole list of tables is public. Bids can depend on the bit play.

**Example.** Take $k=3,N=8$. On each board suppose $(0,0)$ is always dark, $(0,1)$ flashes exactly at even times, and $(0,2)$ flashes at every time from 3 onward. Ignore the inputs. Choose B with any bit strategy. Dispute a bid on $(0,0)$ and beat any other A bid using $(0,1)$. The cuts $3,4,6,8$ work for any three such boards. At the last inspection both older results must pass the same test interval, even if they came from different boards.

## 2. Results and motivation

Let $Q_d$ be the project's [registration game, §1](../../rw/replay-windows/numerical-finitization.md). It uses the same cuts, registrations and bit strategies. Each registration has one table on $x,y,z_1,\ldots,z_d$. A and B choose the $z_i$ as whole words in turn, A first. You play your designated side. A results must be live, B results quiet. Your opponent can resume any play just before a whole word, fixing its prefix. Write $q(d,k,N)$ for a win.

My proposed implications over PA are

$$
Q_1\ \longleftrightarrow\ Q_2,\qquad
Q_1\ \longleftarrow\ G\ \longleftarrow\ G^+\
\longleftarrow\ Q_3\ \longleftrightarrow\ Q_4.
$$

The pair equivalence holds at **every** adjacent odd and following even depth. The game with just one A entry and the permanent B entry already gives $Q_1$. In particular, the candidate inherits a concrete lower-bound problem about analytic determinacy before introducing the grid.

I get the following upper bounds in set theory.

| Version | Sufficient over ZFC |
| --- | --- |
| Remove the choice of $z$, keeping even the extra A entry | No extra hypothesis |
| One A entry and the permanent B entry | Sharps for all reals |
| Grid $G$ | One measurable cardinal |
| Grid plus one entry $G^+$ | Two measurable cardinals |

Here is why the extra entry is interesting. Let each word be infinite and consider a single alternating bit play. Call an entry successful if **some** $z$ makes it flash infinitely often. This is an analytic predicate of the play. The earliest successful entry wins. Against any bid from the losing side, either that bid flashes finitely often or a strictly earlier winning bid is available.

The ordinary grid has order type $\omega^2$. In $G^+$ the optional tests have type $\omega^2+1$, and B wins by default if none succeeds. In the convention of [Martin, *Determinacy of Infinitely Long Games*, chapter 5](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=216), take the complement of each success set. These are coanalytic sets. Their first failure determines the winner by parity, including the default at the end of the list.

Conversely, every analytic predicate can be used as a success test. Write it as the projection of a tree with a Baire-space witness. A binary word codes that witness by blocks of zeros terminated by ones. Flash at a terminator precisely when the decoded prefix and corresponding play prefix are still on the tree. Ignore the first $\max(i,j)$ outputs on a grid square. The delay does not affect infinitely many flashes. This works uniformly for a countable list of trees.

**Endpoint check.** Martin counts odd as winning and gives the no-failure case the parity of the length. For $G^+$ take B's payoff. The extra position $\omega^2$ is even and the default $\omega^2+1$ is odd. For $G$ take A's payoff, inserting a never-successful test at the beginning of **each** row. This flips the parity of every actual test while keeping the order type $\omega^2$ and a losing default for A. The inverse encoding inserts a dummy column in the other direction. If comparing determinacy conventions with the other side moving first, give the initial player one ignored move and interchange roles. In the reverse direction fix any opening allowed by a winning strategy or any opening by the opponent. To complement either payoff in a longer list, flip the finite-column parities in the same way, adjust any extra entry's parity by a dummy, and put an always-successful test of the desired default parity at the end.

Thus both polarities for $G$ fit length $\omega^2+1$, and both for $G^+$ fit length $\omega^2\cdot 2+1$ by padding after an always-successful test. [Martin, Theorem 5.2.32, p. 253](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=254) gives the two upper bounds. The one-entry case uses ordinary analytic determinacy. Removing $z$ makes all success tests Borel, so Borel determinacy suffices. Reading by diagonals of constant $i+j$ instead of rows also changes the problem. The grid then has order type $\omega$ and even adding the extra entry stays below $\omega^2$. Sharps for all reals suffice by Martin §5.3, using dummy tests to set parities.

**Why a finite bound follows.** Suppose the opponent wins at arbitrarily large horizons for a fixed $k$. Choose such strategies. Along a subsequence the first boards stabilize on every fixed finite set of entries and prefixes. Play the finite truncations of a winning bit strategy for the limiting board. Pass to a further subsequence where the opponent's chosen registration is constant and the bit play and bid word converge. For a bid, pass either to a constant entry or to grid indices with $\max(i,j)$ tending to infinity. In the latter case the result tends to the all-zero word by the blank-prefix rule, so dispute. For a constant entry dispute a finitely flashing bid, or use an earlier successful bid for your side and truncate its witness. All these responses are legal eventually. Choose a fixed cut past the last flashes of **all** limiting quiet results, including the new one, and past a fresh flash of each older live result. Every inspection holds eventually because the cut is finite. Repeat for $k$ rounds. This contradicts the finite opposing strategies. The argument avoids assuming any continuity in how winning bids are chosen.

Martin's [discussion on pp. 267–268 and Exercise 5.3.6](https://www.math.ucla.edu/~dam/booketc/D.A._Martin,_Determinacy_of_Infinitely_Long_Games.pdf#page=275) places the infinite determinacy problem at $\omega^2+1$ at a model with a measurable cardinal and indiscernibles. The exercise concerns games on all countable trees. Integer moves can be encoded by unary blocks in bit games, charging a stall to its author. The two disjoint Borel stall outcomes can be handled in the first two positions and all original tests restricted to legal codes. This keeps the order type and all old parities. **The infinite reversal is motivation. It cannot just be applied in the arithmetic cut of §5.**

## 3. Eliminating a final B word in the finite game

**Claim.** For even $d\ge2$,
$$
q(d-1,2k,N)\ \Rightarrow\ q(d,k,N),\qquad
q(d,k,N)\ \Rightarrow\ q(d-1,k,N).
$$
The reverse direction ignores the last variable. For the forward direction, simulate the shorter-depth contest with two rounds per actual round. For each fixed input through $z_{d-1}$, let $r_w$ range over the outputs as the last word $w$ varies. Starting at $c_0=0$, mark the earliest $c_{i+1}>c_i$ such that **every** $r_w$ flashes in $(c_i,c_{i+1}]$. Stop when impossible. Give the simulated table a 1 exactly at marks other than zero. The table is causal since all choices of prefixes of $w$ extend.

Two facts suffice.

1. Two marks in an interval imply every $r_w$ flashes there. Take two consecutive marks in that interval.
2. At time $s$ choose a word $w$ delaying its first flash after $s$ as long as possible, assigning a missing flash time $N+1$. It remains dark through every later time $t$ with no mark in $(s,t]$. Otherwise every word would flash in $(s,t]$ and the next mark after $s$ would occur by $t$.

On a new play simulate through $z_{d-1}$ in the first virtual round. Register and play a dummy in the second. Use the second virtual cut as the real cut. On A's side accept any last word supplied by the opponent. On B's side take the delaying word from fact 2 with $s$ the **first** virtual cut of this pair. This choice can be made before announcing the real cut. The newborn virtual row is already tested from $s$ onward. From the next real round on, every older A row has two marks per real interval and every older B row stays dark.

Replays through $z_{d-1}$ use the corresponding saved virtual prefixes. On resuming immediately before the deleted last word, the previous virtual result is still scored. Use a dummy pair, allow a new last word for A's live claim, and reuse the delaying word for B's quiet claim. The discrepancy between the initial cuts $k$ and $2k$ affects only the first interval, which scores no row. Everything is a finite search and induction available in PA. The direct finite equivalence complements the common infinite upper bound for adjacent depths in the project's [tower proof](../../../lean/replay-windows/TOWERS.md).

## 4. Locating the grid between $Q_1$ and $Q_3$

**Lower finite reduction.** For $G\Rightarrow Q_1$, put the single table at $(0,0)$ and silence all other optional entries. On A's side challenge with the permanent B bid. Only a live response at $(0,0)$ can pass the next inspection. On B's side challenge with the supplied A word at $(0,0)$, which has to be disputed. Replaying before the sole word is just presenting the same bit play again. In the final round unscored choices are immaterial. Silencing the extra A entry in $G^+$ similarly gives $G$. If the extra entry is chosen as a live answer on the last round, replace that answer by a dispute. An extra live answer is impossible on any earlier round. With only one A entry and the permanent B entry, the reverse simulation of $Q_1$ is direct.

**Upper finite reduction.** I get
$$
q(3,K,M)\ \Rightarrow\ G^+(k,\lfloor M/4\rfloor)
\quad\text{for }K=k(k+12)+2.
$$
Here $G^+(k,N)$ denotes the fixed-size win. The extra time allows virtual replays and checks that a bid has become visible. I spell this out because a priority encoded by a long unary word can otherwise be misread at a cut.

Use physical times $4t$ for real time $t$. All unspecified output bits are zero. Read $x_t,y_t$ at physical positions $4t$ of the two public words. Set unused opponent bits to zero and read the strategy's responses to obtain an ordinary public strategy, retaining a canonical compatible physical play for each actual play. Ignored bits after the last full block are filled in the same way.

For a selected registration the first virtual word encodes an A bid $a$, the second a B bid $b$. In each block of four bits use one track for a special-entry flag (read only in the first block), two tracks whose first ones in blocks $i+1,j+1$ designate the grid indices, and a fourth track for the witness word. A special entry is the extra square for A or the permanent last entry for B, revealed at time 1. A grid bid is revealed at time $h=1+\max(i,j)$. A missing index or wrong color means it is never revealed. Every real bid can be encoded. The third word gives a marker $m$, the first block with a 1 in its first track, if any.

The virtual table, at $4t$, outputs the following bit, computed from what has been revealed.

- If $a$ is still hidden, output 0.
- If $a$ is visible and $b$ is hidden or later in the order, output the result bit of $a$ at $t$.
- If both are visible and $b$ is earlier, output 1 exactly if $m$ is present by $t$ and $b$ has no flash in $(m,t]$.

This is causal. In the third case any past result bits needed can be recomputed from the visible input. At each real registration submit this table and take its designation and projected strategy. On the selected registration simulate the submitted public play, encoding the opponent's bid on its own virtual move. If the opponent controls the third word, use no marker. This takes one virtual round.

**Making the comparison stable.** For each of the two bid codes register and play a separate constant table whose output at $4t$ is $[t\ge h]$, always zero for a never-revealed bid. These are new registrations after seeing both words. Then play a dummy round. At the resulting physical cut $u$ each test has been inspected at least once. A live test forces $h\le\lfloor u/4\rfloor$. A quiet test forces $4h$ beyond all subsequent physical cuts. To see the latter, ensure that at least four further physical steps are taken before the next real cut, as below. A threshold already attained at $u$ would then have to flash in a scored interval. Consequently each bid is visible now or stays hidden through the last real cut. Use one more dummy round so the main result has an inspection strictly after $u$.

**Answering a bid.**

- If the opponent's bid stays hidden, dispute it. All its scored positions are blank.
- On A's side $a$ must now be visible, since otherwise the virtual live result cannot flash. If $a$ is earlier, beat $b$ with it. If $b$ is earlier, the first inspection after $u$ forces a marker and a time with no $b$ flash since that marker. Any subsequent $b$ flash makes the virtual result permanently zero while the comparison is stable. Dispute $b$. Reserve an extra virtual inspection after the final real cut so even a flash at the last real time is ruled out.
- On B's side, if $b$ remains hidden or is later, the virtual quiet result is $a$ at the checkpoints. Dispute $a$. If $b$ is visible and earlier, beat $a$ with $b$. Keep this virtual prefix just before the marker word.

**Finishing the interval.** For each *older* live B answer replay its saved prefix, requesting a marker at the preceding real cut $p$. Give each replay a fresh dummy registration. Take four more dummy rounds, then set the new real cut to the physical cut divided by four, rounded down. Between the replay's birth cut and this last cut there is a checkpoint strictly beyond $p$. Quietness at that checkpoint forces a flash of $b$ since $p$. Older live A results flash by the virtual inspections, and older quiet results stay dark by the preceding cases. Flooring loses no checkpoint. The first real cut exceeds $k$ since the virtual initial time is $K$. The cost is at most $1+2+1+1+(k-1)+4=k+8$ virtual rounds per actual round plus the final extra inspection. Unused rounds can be filled with dummies. The construction uses only finite table operations and induction. In particular, the two threshold tests are allowed because the rules permit fresh registrations after a bid pair has been seen. No online bound on either index is assumed.

## 5. What the finite answer recovers

The following is a **paper transfer argument**, using the project's [fair history and cut, §§3–4](../../rw/replay-windows/numerical-finitization.md). The benchmark for the lower bound is a statement of second-order arithmetic.

Let $T_+$ be $\mathrm{ACA}_0$ plus determinacy of bit games with a real-coded list of analytic tests of order type $\omega^2+1$, using the parity of the first success and the default above. Define $T_{\rm an}$ using ordinary boldface analytic determinacy instead. Analytic means projection of a coded tree. The argument gives, for each particular arithmetic $\Pi^0_2$ sentence $\varphi$,

$$
T_+\vdash\varphi\quad\Longrightarrow\quad
\mathrm{PA}+G^+\vdash\varphi,\qquad
T_{\rm an}\vdash\varphi\quad\Longrightarrow\quad
\mathrm{PA}+Q_1\vdash\varphi.
$$

This is a metatheorem about individual consequences. It does not assert a uniform reflection sentence.

Suppose the arithmetic theory on the right has a countable nonstandard model with a counterexample $a$ to $\varphi$. Use nonstandard $k>a$ and a winning strategy there. Run standardly many rounds externally. Register every internal board and try every internal opponent bit word and bid at every registration, dovetailing by creation time. Insert the two-round jumps of the registration proof between tasks. For the grid use only the $(0,0)$ table and the permanent B entry as in §4. With nonstandardly many rounds left, an unscorable answer is impossible. The jump from $p$ reaches at least $2^p-1$ and a later cut passes it.

The initial segment $I$ below the supremum of these cuts contains $a$ and is exponentially closed. Use as sets the restrictions to $I$ of internal words. A live result has unbounded flashes in $I$, a quiet one has bounded flashes. Public strategies and tables restrict by elementary addressing. Finite histories on representatives give the intended plays by first disagreement. A live grid response has both indices in $I$ because a flash requires both indices below its time. Every opposing bid with indices in $I$ and witness in the set domain was tried.

Thus at every play against the strategy, **each successful opposing bid has an earlier successful bid of the chosen side**. This statement does not assume the existence of a least successful index in a nonstandard cut.

Here are details for the background comprehension needed to read this claim.

1. Bounded comprehension and set induction hold by internal bounded computation and minimization below any given counterexample. To form a relative halting set, let B announce $n$ in unary, then let A answer with its next bit. At time $t$ the single A test flashes if B has yet to announce, the answer is pending, or the answer agrees with the halting computation through $t$ steps with the given oracle. Ignore $z$. In the cut a correct answer flashes unboundedly, an incorrect one only boundedly. B cannot have a winning strategy, since one can run against it until the announcement and then use the correct bit. A's published answers on canonical plays give the halting set by elementary addressing. This works for every set parameter. Finite iteration and elementary coding give arithmetical comprehension and hence $\mathrm{ACA}_0$.
2. With a single A test this already gives determinacy for analytic payoffs by the tree encoding of §2. For a real-coded tree or list, read the corresponding internal representative at addresses that fit and default to zero elsewhere. Every address needed at times and indices in $I$ lies in $I$ by exponential closure.
3. For the grid one can form the set of successful indices for any fixed list and play. Given analytic predicates $D(n)$, use the same announcement and answer game. At $(0,0)$ put “answer 1 and $D(n)$”, at $(0,1)$ put “$D(n)$”, and at $(0,2)$ put “answer 0”. Also make $(0,0)$ succeed on a stall. Silence the remaining optional tests. These are analytic tests. In the four possible truth/answer cases the first success belongs to A exactly for a correct answer. Again B cannot win, and the A strategy gives the comprehension set. Apply this to the success predicates of the list. Least-number search first on rows and then on columns is now justified. The extra A entry and permanent B entry settle the empty-grid case.

It follows that the cut satisfies the indicated theory and still falsifies $\varphi$, by absoluteness of bounded arithmetic and the presence of $a$. This proves the transfer subject to the stated cut argument.

## 6. What to check next

**First check the weak base.** [Taranovsky's argument](https://mathoverflow.net/a/455943) sketches how boldface analytic determinacy over a weak base gives sharps for every real. [Manthe, Proposition 4.2 and Corollary 4.9](https://arxiv.org/pdf/2612.34547) discusses the boldface step in second-order arithmetic. The distinct lightface question remains open there. Audit the exact base needed for the coded-model consequence before quoting a large-cardinal lower bound for $Q_1$.

**Then test the extra entry.** Can $T_+$ prove consistency of ZFC with one measurable? A positive answer transfers by §5. Since ZFC with one measurable proves $G$, it would also separate $G^+$ from $G$ over PA, assuming consistency of that set theory. The missing step is a weak-base version of the appropriate reversal, not the order type computation. In the opposite direction, try to absorb the last A test into the grid by a finite strategy transformation. Ordinary enumeration by diagonals changes priority on infinitely many pairs.

**Assessment.** The game gives a concrete mathematical task and an upper bound well below the Laver benchmark. It belongs to the RW family. Arbitrary new boards remain a real naturalness concern. Its closest precedents are the project’s registration game, Martin’s difference hierarchy, and [Taranovsky’s estimator games, §6](https://taranovsky.github.io/FinitismPaper.html). The finite game needs no externally certified estimator. I have not established priority, a separation between the two grid versions, or the proposed measurable lower bound.
