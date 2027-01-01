> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/replay-windows.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two claims, which are checked by a second reader (Claude, claude-opus-5-6). First, in section 2: ZFC with infinitely many Woodin cardinals proves RW, assuming the published Martin–Steel theorem. Second, in section 4, equation (3): PA with the scheme of all RW_d proves the same Π⁰₂ sentences as full second-order arithmetic with projective determinacy. Changes at import: working-process remarks restated or cut. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-rw-upper-woodin-summary.md](../../../reviews/2026-12-31-claude-rw-upper-woodin-summary.md), for the first claim only.
>
> Report: [reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md](../../../reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md), for the second claim only.

# Replay windows

> **Update.** Two later results update the closing questions. See the [LT separation argument](replay-windows-audit.md#5-strength-and-its-limitations) and the [ZFC proof for seed-only play](one-game-investigation.md). The [overview](README.md) fixes the verification target.

Research draft, 27 December 2026. A new numerical question after the diagonal tree games. The lower bound is an argument for review. It does not apply to the old tree question.

**Question.** Can a player predict whether a binary output will keep flashing or go dark, against every replay, if the player gets to decide when the lights are inspected? Use the same inspection times for all the outputs. Each output becomes an input to the very same operation.

**Proposed calibration.** Write $W=\mathrm{ZFC}+$ “there is a Woodin cardinal”. For some fixed number $d$ of whole-word moves the argument below gives
$$
 \mathrm{PA}+RW_d\ \vdash\ \mathrm{Con}(W).
$$
I do not have an explicit value of $d$ for this consequence. The single statement with $d=k$ works as well, including on the single operation below. Infinitely many Woodins suffice for the upper bound. There is a more precise result for the *scheme* with each fixed $d$, in §4.

**Sharp restriction.** For the proposed consistency lower bound, one generation of feedback and a single explicit operation at each size suffice. The operation can be computed in one pass through the input columns with at most $10(N+2)$ possible memory states per time step. This bound concerns the operation alone. The players' strategies are unrestricted.

## 1. The finite question

Fix $k\ge 1,\ d\ge 0,\ N>k$. A word has $N$ bits, numbered from 1. The board is any operation
$$
 F(s,x,y,z_1,\ldots,z_d)\in\{0,1\}^N
$$
on words. Its first $t$ output bits may depend only on the first $t$ bits of each input. Equivalently the board is a binary labeling of the nonroot vertices of a regular tree of height $N$.

A play from a word $s$ has the following order.

* A and B write $x,y$ a bit at a time, in order $x_1,y_1,x_2,y_2,\ldots,x_N,y_N$.
* They then write $z_1,\ldots,z_d$, **one whole word per move**, alternately starting with A. All earlier moves are visible.
* The result is the word $F(s,x,y,z_1,\ldots,z_d)$.

The actual contest is between Keeper and Challenger. Each time a starting word is created, Keeper picks a side A or B and a strategy for that side's bit moves. Both choices are public and permanent at this occurrence. Start with $0^N$ alone. Put $t_0=k$.

In each of $k$ rounds do the following.

1. Challenger picks any starting word and runs any bit play consistent with its strategy. On the whole-word moves Keeper plays the chosen side and Challenger plays the other side. **Replay is allowed.** Challenger may instead resume an old play at any point just before a whole-word move, retaining the exact starting occurrence and all moves up to that point. Finish the play in the original roles. Nothing is erased.
2. Record the result as **live** if the starting side was A and **quiet** if it was B. Also make the result a new starting word. Keeper chooses its own side and bit strategy afresh, independently of the inherited label. Equal words can occur multiple times.
3. Keeper chooses $t_j$ with $t_{j-1}<t_j\le N$. On **every result from a strictly earlier round**, the interval
   $$
      (t_{j-1},t_j]
   $$
   must contain a 1 for a live result and no 1 for a quiet result.

Keeper wins by completing the $k$ rounds. The seed has no label. A result is exempt in its birth round, giving Keeper one chance to skip past a transient before inspections start. No restriction is placed on how a whole-word move depends on the history. Only actual saved moves have to remain fixed.

Let $R(d,k,N)$ assert that Keeper can win on every such board. The questions are
$$
 RW_d:\quad \forall k\ge1\ \exists N>k\ R(d,k,N),
 \qquad
 \boxed{RW:\quad \forall k\ge1\ \exists N>k\ R(k,k,N).}
$$
The test $R$ is primitive recursive by exhaustive finite minimax. Over PA, $RW$ is equivalent to the single sentence $\forall d\,RW_d$. To decrease the number of whole-word moves, append unused moves to the board and simulate them with arbitrary dummy Challenger moves and Keeper's prescribed responses. Every old replay boundary still exists. To decrease the number of rounds from $K$ to $k$, run the first $k$ rounds of the longer strategy. Only the left end of the first interval changes, and no row is tested there. Use $K=\max(k,d)$. The *scheme* $\{RW_d:d\in\mathbb N\}$ only includes standard numeral instances.

### Two small boards

For $k=3,N=6,d=1$, let every output bit be
$$
 (1-s_1)\,[x_1=(z_1)_1].
$$
At a start beginning with 0 choose A and copy $x_1$ in the whole-word move. The result is all ones. At a start beginning with 1 choose B, since the result is all zeros. Take the three cuts $4,5,6$. In particular the first result is live and its own starting side is B.

For $k=4,N=8,d=0$, return all ones if $s_1=0$, and a single 1 at position 7 otherwise. The cuts have to be $5,6,7,8$. Use the first result as input in round 2. Its output cannot fit either label on the two subsequent intervals $\{7\},\{8\}$. If only the seed is playable, Keeper wins. This shows that feedback matters at fixed size. It does not separate two asymptotic principles.

### Where the strength could be

The older two-edge argument gave large growth even in a ZFC fragment. Here the opponent gets to use **exactly a word that was actually sent**. One can force an entire family of such outputs at the seed. Two kinds of persistence interact. A public bit strategy must still work when run again, and an intermediate whole-word answer can be tested against fresh continuations indefinitely. One common clock makes their claims comparable.

The upper proof uses determinacy *after* alternately projecting a recurrence condition. The lower proof recovers these projections by branching at saved moves. There is no instruction to provide a model, a truth predicate, a correct answer about a formula, a closure witness or a certificate of well-foundedness. The only test is the occurrence of a bit in an interval. The capacity to program a general finite table is important in the lower proof and worth scrutinizing under the project criteria.

## 2. The upper bound

Write $\operatorname{Inf}(r)$ for the assertion that the 1s of $r$ are unbounded. First replace words by infinite binary sequences and allow arbitrary finite cuts. At a start $s$, play the public bit game with A's payoff
$$
   \exists z_1\ \forall z_2\ \exists z_3\ \cdots Q_d z_d\
   \operatorname{Inf}(F(s,x,y,z_1,\ldots,z_d)).                 \tag{1}
$$
At $d=0$ there is no prefix. The table of $F$ and the start are real parameters. Determinacy gives a side and a bit strategy. For this side maintain the true residual statement, using the negation of (1) when B was selected. A Keeper move in the tail is existential in the relevant polarity. A Challenger move is universal. Every saved prefix is therefore still good on replay. Every live result flashes unboundedly often and every quiet result has only boundedly many flashes.

Choose an increasing cut past all flashes of quiet results, including the new one, and past a fresh flash of each older live result. Such a cut exists for any finite history.

### Uniformity, including the proof in second-order arithmetic

This passage to a finite bound deserves care. A whole-word reply in the infinite argument can be discontinuous. We never truncate one such response function wholesale.

Represent the current history by infinite tables, strategies and sequences, with ordinary integer indices and cuts. For each $N$ above $k$ and all cuts so far, truncate the data and evaluate the **remaining finite game** by minimax. Pending moves at a partially completed round are included. A failed previous test stays failed. For fixed $N$ this is a clopen test of the data, since finite bit strategies restrict to the first $N$ pairs and the rule preserves prefixes. Success persists as $N$ increases. Simulate the smaller game, padding Keeper choices, projecting Challenger choices and keeping the cuts. A replay of a longer prefix projects to the same saved occurrence.

Call a position bad if no such $N$ succeeds. Before a Keeper choice every fixed infinite extension of a bad position is bad, since a finite bound on that extension would work at the previous position. This includes a fixed integer cut, taking bounds above it. Before a Challenger choice, the sets of moves leaving failure at size $N$ are nested nonempty clopen sets in a compact space. A move consists of a finite menu index and possibly a binary word. A public play can be supplied by its free opponent word. A finite move always extends. Weak König's lemma gives a single move leaving badness. The same argument for the initial universally chosen causal table gives one infinite bad rule if no uniform bound works.

Starting there, follow the infinite prescription at Keeper moves and preserve badness at Challenger moves. At the end the finitely many checks all hold at any sufficiently large bound, a contradiction.

For fixed standard $d$ this proves $RW_d$ in full second-order arithmetic with the corresponding determinacy instance. Here are the formalization details needed for the scheme comparison.

* A finite list of reals is one real by columns. Finite minimax and badness are arithmetic in the coded position. Compactness uses a binary tree for finitely many discrete options and real coordinates. One can enumerate causal table bits in order of depth.
* The invariant says that the starts have winning strategies for the indicated polarity of (1), the saved tail prefixes satisfy their residual formulas, the completed rows have the indicated recurrence behavior, the current cut covers all quiet flashes, and the position is bad. There are just $d+1$ tail formulas for fixed $d$. Use the corresponding partial invariant within a round.
* Induct on the number of completed rounds for the existence of a coded history satisfying the invariant. To choose a cut, a common bound for a finite coded list follows by induction, including for lists of nonstandard length. No set of strategies indexed by all reals or truth predicate for formulas of variable length is used.

Thus the formal proof allows nonstandard $k$. In ZFC one also obtains the uniform statement from projective determinacy in its set-theoretic form, using the projective sets of reals and induction on tail length. By Martin–Steel, a sequence of infinitely many Woodins suffices. Each fixed $d$ only needs a fixed finite level of projective determinacy.

### Tests for an elementary or ZFC collapse

* If the bit play is removed or replaced by whole-word moves, ordinary finite backward induction on sets of reals gives the winning side. The same compactness proof works in ZFC uniformly in the number of moves. Keep feedback, replays and the common clock.
* With the bit play but $d=0$, (1) is Borel, hence ZFC suffices. At $d=1$ it is analytic, so a measurable suffices.
* For a constant output row $r$, the exact test is $N\ge2k$ and either at least $k-1$ flashes strictly after $k+1$, or a block of $k-1$ consecutive zeros strictly after $k+1$. Necessity follows by repeating the seed. For sufficiency give every start the same side, and place the first cut just before the selected quiet block or at $k+1$ in the live case. The quiet block need not reach the end.
* A tempting finite proof chooses a final cutoff, solves for the last flash before it, and thins the intervals. For a single fixed row that works. A new row can place its only flash inside a later proposed interval, as on the second small board. More seriously, §3 forces the bit strategy itself to decide where the inspection times run out in a nonstandard play. A row-by-row choice of subsequences would lose that information.

## 3. Recovering the games from the finite assertion

This is the main proposed lower bound. The only model used by the construction is an ambient model of arithmetic in a proof by contradiction. It is never part of the finite question.

### 3.1 One adversarial board

Fix a standard $d$. Let $M$ be a countable nonstandard model of $\mathrm{PA}+RW_d$, and let $k$ be any nonstandard number of $M$. Take $N$ from the assertion in $M$. All finite words, strategies and tables in the construction below are internal to $M$. Use this one causal $F$.

1. At time 1 always output $y_1$. From time 2 on, if $s_2=0$, output 1 at even times and $y_t$ at odd times.
2. For $s_2=1$, use $s_1$ to select one of the next two instructions. The payload bit with index $j\ge1$ is $s_{2j+1}$.
3. **If $s_1=1$**, wait for the first 1 in the payload. Let $c+1$ be its **physical position** in the start, so $c$ is positive and even. Output zero at times $t\ge2$ before this mark, or forever from time 2 if there is no mark. From the mark on, output
   $$
       [\,x_{c+1}=[i\le t]\,],\qquad i=\text{the number with binary digits } y_1,\ldots,y_c.       \tag{2}
   $$
   Allow leading zeros in $i$. Thus this output can switch at most once from the mark on.
4. **If $s_1=0$**, at time $t=2j+1$ with $j\ge1$ write $j$ in binary. After its leading 1, the remaining digits must describe $n\ge1$ complete time slices of the $d+2$ tracks $x,y,z_1,\ldots,z_d$, in that order within each slice. If they agree with the actual prefixes of length $n$, output $s_t$. Output zero in all other cases at times $t\ge2$.

These instructions define an elementary table by bounded finite computation. In particular instruction 4 reads only $n\le t$ past bits. Neither instruction refers to the cut that will be defined below.

At the seed the choice of B is impossible. The output of round 1 has a 1 at every even position, whereas the two consecutive nonempty inspection intervals in rounds 2 and 3 would both have to miss every even position. Hence Keeper selects A at the seed. **Every internal word with 1s at even positions can now be produced**, by running the seed with a suitable $y$. The $x$ strategy and tail have no power to change that word. In particular the starts needed below really occur as outputs.

**Memory bound.** Read the input a column at a time, where column $t$ consists of the $t$-th bit on all tracks. Allow the transition to depend on the time and the known size, as in a layered branching program. At time 1 remember the start bit. Additionally, when $s_1=1$ store only the clock data, and when $s_1=0$ store only the prefix data. If $s_2=0$, discard all memory from then on.

* In instruction 3 keep the binary accumulator for $y$ capped at $N+1$. Until a mark, update by $i\mapsto\min(2i+y_t,N+1)$. At the mark retain the **old** accumulator and $x_t$, then freeze them. The cap preserves all comparisons through $N$. This uses at most $3(N+2)$ states including the waiting mode.
* In instruction 4 keep the first $L=\lfloor\log_2 N\rfloor$ bits of the interleaved play tracks, or all those read so far if fewer. All comparisons have length at most $L$. The length retained is known from the layer and the arity. This uses at most $2^L\le N$ states. Alternatively store the string with a leading sentinel 1.

Including the initial and seed modes, $10(N+2)$ states per layer more than suffice, independently of $d$. Counting the time externally this is linear width. Storing the time as well still takes logarithmically many bits. The large strategy trees are not included in this bound. Section 5 pushes the width down to any fixed positive power and proves a ZFC theorem for bounded width.

### 3.2 One schedule and its cut

Take an internal winning Keeper strategy. Externally run it for standardly many rounds, indexed by the positive standard integers. This is possible since $k$ is nonstandard. At each standard finite stage the history belongs to $M$ and has an internal winning continuation.

Make the run fair. At each start that appears, eventually use every internal opponent word in a fresh bit play. At every stored boundary just before a Challenger whole-word move, eventually resume with each internal word there. The obligations are countable. Dovetail the round of creation, boundary index and index of a word in an external enumeration, using arbitrary filler moves to finish a round. Keep every actual occurrence. The resulting infinite list need not be an element of $M$.

Define an external initial segment
$$
  I=\{a\in M: a\le t_j\text{ for some standard }j\ge0\}.
$$
It contains $k$, has no last element and lies strictly below $N$. Every live row ever completed has unbounded 1s on $I$, by taking future intervals past each proposed bound. Every quiet row has bounded 1s on $I$, since all positions in $I$ past its birth cut lie in later inspection intervals. All rows are evaluated on this same $I$.

### 3.3 Why the cut is closed under exponentiation

For any positive even $c$ in $I$, issue the start for (2) via the seed. Make the first physical position carrying a payload 1 be $c+1$. Only successor closure is needed to make this position available.

Keeper cannot have selected B here. Play zeros for the first $c$ bits of $x$ and let the B strategy supply $y_1,\ldots,y_c$, thereby fixing $i$. Choose $x_{c+1}=1$ exactly if $i\in I$. This is an external choice between **two internal opponent words** with the same first $c$ bits, padded by zeros thereafter. The chosen word occurs by fairness. In either case (2) is eventually constantly 1 on $I$, contradicting quietness.

Thus Keeper selected A. For every internal $i<2^c$ feed its $c$ bits as $y$, padded by zeros. The strategy's bit $x_{c+1}$ must be exactly $[i\in I]$. A wrong bit gives eventual zero on $I$, contradicting liveness. Simulating the single permanent strategy on all these inputs defines an internal subset of $[0,2^c)$. If $2^c\notin I$, that subset is precisely $I$. It is nonempty and bounded internally, so PA gives it a largest element. Contradiction.

Consequently $2^c\in I$ for each $c\in I$, by taking a positive even number at least as large in the cut. This gives closure under addition, multiplication, fixed finite towers and elementary coding. The gain comes from one irreversible public bit written after the opponent has named an index. No growth condition was imposed on the inspection times.

### 3.4 Binary games on the cut

Let $\mathcal S$ be the collection of restrictions to $I$ of internal $N$-bit words, identifying position $a+1$ with the membership bit of $a$. Use the arithmetic inherited from $M$. Bounded formulas with set parameters are absolute on $I$ using representatives. Bounded comprehension, elementary recoding of reals and set induction hold. For induction, if an initial assertion fails somewhere in $I$, minimize the failure internally below that witness using the representing word. These facts require no closure under full second-order comprehension.

Public strategies restrict to strategies in $\mathcal S$. The address of a history of length $n\in I$ is bounded by a fixed exponential in $n$, and hence is in $I$. Opponent words from $\mathcal S$ have internal representatives. Running a representative against the internal strategy agrees on $I$ with the indicated public bit play. To verify uniqueness, a first disagreement below any specified $n\in I$ can be minimized in $M$. Strategy and play codes are obtained by truncating internal arrays, or by padding unused positions.

Take any causal binary table on the $d+2$ play tracks coded in $\mathcal S$ by the addresses $j$ of instruction 4. By the seed observation a start occurs whose payload agrees on every such $j\in I$ with this code. Indeed, copy a representative at all payload positions that fit, and use the prescribed first two bits and even positions. If $n\in I$, all slots for length $n$, and their times $2j+1$, lie in $I$ since
$$
  2^{(d+2)n}\le j<2^{(d+2)n+1}.
$$
Conversely any matching slot in $I$ uses a length in $I$. For each length there is exactly one matching slot on an actual tuple of words. The matching slots increase with length. Thus unboundedly many output flashes on $I$ are equivalent to unboundedly many 1s of the coded table along that tuple in the cut.

For the selected side at that start, every public play against an opponent in $\mathcal S$ is represented by an actual play in the schedule. At a stored tail boundary the following induction on the number of remaining moves applies.

* At a completed play, the common cut gives exactly the correct polarity of $\operatorname{Inf}$.
* On Keeper's move use the actual next word as an existential witness.
* On Challenger's move every member of $\mathcal S$ can be played by resuming at this very occurrence with an internal representative. Use the corresponding completion.

This is an external induction of fixed finite length $d$. There is no requirement that two independent responses coincide. The moves *before* a challenged response have to be the same. Therefore in $(I,\mathcal S)$ game (1) is determined for every coded table, with all parameters available in $\mathcal S$. This is the step that would fail if independently fabricated replies were substituted for saved ones.

### 3.5 Passing to arbitrary fixed formulas without circularity

For any **finite list** of ordinary formulas of second-order arithmetic defining bit payoffs, a sufficiently large standard $d$ makes the previous argument give their determinacy simultaneously, uniformly for all parameters in the cut. Here is a direct normal form argument, before using full comprehension.

1. Use a language with ordinary elementary arithmetic terms and membership. Expand set equality extensionally. Replace a quantified number by a quantified set interpreted as the position of its first 1 minus one, defaulting to 0 if there is none in the cut. This is a total surjection onto $I$ because singleton words are available. Leave free parameters fixed.
2. Prenex the resulting set quantifiers by ordinary first-order logic in two sorts. Pad to an alternating prefix starting existentially, inserting unused variables as necessary. Both domains are nonempty.
3. On a tuple of length-$n$ prefixes compute the quantifier-free matrix with first-1 decodings so far, defaulting to 0, and use 0 for an unavailable membership bit. For every fixed tuple in the cut this value eventually stabilizes to the correct truth value. There are only standard finitely many decodings and probes. The relevant term values are in $I$, and a set having no 1 in $I$ always has the default at lengths in $I$.
4. The finite approximation at each slot is an elementary computation in $M$ on representatives and parameters, with arbitrary default padding outside their ranges. Form its table of the first $N$ slots in $M$. Its restriction is in $\mathcal S$. Unbounded 1s of this table on the cut mean exactly truth of the matrix.

Only the proof programs these particular tables. The contest does not ask the player to read formulas or certify their truth. This construction uses fixed standard formulas throughout, never a satisfaction predicate for a nonstandard list.

### 3.6 Comprehension and choice from the same games

For a desired instance $\forall n\,\exists X\,\varphi(n,X)$ use the following bit game. B writes zeros until a first 1 announces $n$, the number of preceding zeros. If B never announces, A wins. Otherwise the bits of A **after** the announcement give $X$, and A wins just when $\varphi(n,X)$. B's later bits are irrelevant to the payoff.

If the premise holds, B cannot have a winning strategy. Run it on dummy zeros from A. If it announces, append a witness after that first announcement. Causality preserves the announcement. The modified word and the resulting play belong to $\mathcal S$ by elementary recoding. If it stalls, B already loses. Thus A has a winning strategy by the preceding result for this fixed payoff. Run that strategy on the canonical announcing words with zeros thereafter. A single set in $\mathcal S$ codes all the resulting answers by pairing. For each pair of indices its bit is computed by internal finite strategy simulation up to the requested time, with default padding for indices outside the finite range. Each time and address needed in the cut lies in the cut.

This proves the corresponding countable choice instance. For comprehension take $\varphi(n,X)$ to be $0\in X\leftrightarrow\psi(n)$, with $X$ fresh. The premise holds using the empty and singleton sets. Extract the zeroth column of the coded answers. Set induction now yields each needed induction instance by including the corresponding comprehension instance in the finite list.

## 4. Consequences over PA

Let $T$ be full second-order arithmetic (two-sorted first-order axiomatization) with the scheme of determinacy for all formula-defined bit games with real and number parameters. This is the usual boldface projective determinacy scheme. One can add the scheme of countable choice for formulas without changing the argument. Over full second-order arithmetic the bit and integer versions agree. Encode an integer by zeros terminated by 1, give the inactive player dummy turns, and make failure to finish the current move lose for the writer. A winning bit strategy is decoded against canonical dummy bits. If it stalled at a reachable position, the other player could continue with dummies to refute winning. The converse reduction penalizes a first nonbinary move.

**Draft theorem.**
$$
 \mathrm{Th}_{\Pi^0_2}\bigl(\mathrm{PA}+\{RW_d:d\in\mathbb N\}\bigr)
       =\mathrm{Th}_{\Pi^0_2}(T).                                      \tag{3}
$$

The inclusion from left to right is §2. For the converse let a $\Pi^0_2$ theorem of $T$ fail in a model of the left-hand theory. Take a countable nonstandard such model $M$, using compactness if necessary. Write the failure as
$$
 \exists a\ \forall b\ \neg D(a,b)
$$
with $D$ bounded, allowing elementary codes. A computation transcript can be included in $b$. Fix a witnessing $a$ and a nonstandard $k>a$.

For any finite fragment of $T$, take the finite list of payoff formulas required for its determinacy, comprehension, induction and optional choice instances as in §§3.5–3.6. Take a standard $d$ large enough for this list. Construct $(I,\mathcal S)$ as in §3. It satisfies this fragment and the same failure, because $a\in I$ and bounded tests on its numbers are absolute. Different fragments may use different $d$, strategies and cuts. First-order compactness in the two-sorted language gives a model of $T$ plus the failure. This contradicts the assumed proof in $T$.

This is a metatheoretic proof of syntactic provability over PA by completeness. It never assumes that PA proves compactness, that its models are standard, or that consistency of a stronger theory entails its arithmetic soundness. The preservation of the possibly nonstandard $a$ is essential.

### A restriction that preserves the whole comparison

Let $U_d$ ask for arbitrarily many rounds in the same $\forall k\,\exists N>k$ sense, on **only the explicit operation in §3.1**, allowing only the seed and direct outputs of the seed as starts. Outputs of other starts are still scored and all tail boundaries remain replayable. The seed can be played arbitrarily often.

The proof of §3 goes through unchanged. Schedule just the legal starts and their continuations. The first level supplies every needed clock and table. No clock or table output has to become a start. Thus (3) holds with $U_d$ in place of $RW_d$. Conversely, each fixed $RW_d$ is itself $\Pi^0_2$ and is proved in $T$, so the two *schemes* are equivalent over PA. There is no assertion here of an index-preserving equivalence between $U_d$ and $RW_d$.

### The Woodin lower bound

Koellner and Woodin, [*Large Cardinals from Determinacy*, Theorem 7.10, printed p. 186](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186), give a model of ZFC with a Woodin cardinal containing any prescribed real, working in second-order arithmetic with **boldface** $\boldsymbol{\Delta}^1_2$ determinacy. See also their description of $\mathrm{PA}_2$ on printed p. 179. Theorems 7.5 and 7.11 have different hypotheses and conclusions. Their external consistency implications alone would not justify the following step.

The hypothesis of Theorem 7.10 holds in $T$. In particular a fixed universal projective payoff with a real code parameter suffices for the usual coded pointclass formulation. A coded model of $W$ yields $\mathrm{Con}(W)$ in second-order arithmetic by soundness for coded proofs. One can construct the satisfaction relation for a countable coded structure by recursion on formula complexity using full comprehension. This uses the theorem's internal model assertion for the full theory. I am relying on that published theorem, including its formalization in second-order arithmetic. I have not independently reconstructed the inner model proof.

Now $\mathrm{Con}(W)$ is $\Pi^0_1$. Hence (3) gives it over PA from the scheme. A proof uses only finitely many $RW_d$, and the largest of these implies all smaller ones. Thus
$$
   \boxed{\exists d_0\in\mathbb N\quad
      \mathrm{PA}+RW_{d_0}\ \vdash\ \mathrm{Con}(W).}
$$
For a single fixed-index consequence for $U_d$, choose the finite fragment of $T$ used to prove $\mathrm{Con}(W)$. The construction of §3 works for that fragment with any one sufficiently large standard $d$, starting with a model of just $\mathrm{PA}+U_d+\neg\mathrm{Con}(W)$. This avoids assuming dummy-move monotonicity of the special decoder when its arity changes.

**A single numerical version even on the explicit operation.** One may also set $d=k$ in the restricted question. For the lower bound take nonstandard $k>a$ as in (3), then internally finish every challenged round, including all $k$ tail moves. The schedule only needs to branch at the first standardly many boundaries, in addition to replaying the bit strategies. The clock argument ignores the entire tail. For a formula needing $e$ standard words, program the payload at addresses of arity $k+2$ with the desired table bit on just the first $e+2$ tracks, ignoring the remaining tracks. The physical address of each length $n\in I$ still lies in $I$, since $k\in I$ and the cut is exponentially closed. On any actual internal completion, the unique matching slot at each such length therefore gives the desired bit. The output polarity is already independent of all words after the first $e$. In §3.4 use this fact at depth $e$ and induct back over only those $e$ moves. No semantics for a nonstandard quantifier string is required. Thus this single restricted sentence gives every $\Pi^0_2$ theorem of $T$ over PA. The upper proof uses the uniform set-theoretic form of determinacy.

In particular $\mathrm{PA}+RW\vdash\mathrm{Con}(W)$. If $W$ is consistent, ZFC cannot prove $RW_{d_0}$ or $RW$, by Gödel's second incompleteness theorem applied to $W$. For the other direction in the ordinary independence question, consistency of ZFC with infinitely many Woodins rules out a ZFC proof of the negation. These statements are conditional on the draft argument.

Three distinctions matter.

* Each individual standard $k,d$ with a true finite witness admits a finite PA verification. The strength is in the uniform assertion in $k$, even with $d$ fixed.
* Equation (3) is about the **scheme**. The uniform arithmetic assertion $RW$ implies that scheme over PA. The reverse at the level of $\Pi^0_2$ consequences has not been proved here.
* The explicit consequence claimed is consistency. A formalized transitive-model version could also give arithmetic reflection. No such strengthening is needed here, and no independence result for the old interval or diagonal questions follows.

## 5. How much memory does the operation need?

Measure width by the number of possible memory states at each step of a left-to-right scan of the input columns. The transition and the output bit may depend on the layer, the old state, and the column. Time is supplied externally. This permits arbitrary advice depending on the time, but no random access to earlier inputs. Only the operation is width-bounded.

Here is a structural distinction that persists with one generation of feedback. One may also use unrestricted feedback.

| Allowed width of the operation | Draft result |
| --- | --- |
| A bound $b$ fixed before choosing $N$ | ZFC proves $\forall b,d,k\ \exists N>k$ for this class. |
| $\lfloor N^{1/r}\rfloor$ for any fixed positive integer $r$ | The $\Pi^0_2$ comparison (3) still holds for the scheme. Some fixed $d$ already implies $\mathrm{Con}(W)$ over PA. |

In particular the second line covers every fixed positive power by passing to a small enough reciprocal exponent. The estimate concerns memory *states*. A power of $N$ states uses a constant times $\log N$ bits.

### 5.1 Bounded width collapses in ZFC

For fixed $b,d$ code the successive transition and output tables as an advice word over a finite alphabet, with the initial state fixed by relabeling. Regard this advice and the starting word as extra input tracks. The infinite relation saying the output flashes unboundedly is recognized by a finite Büchi automaton. It just executes the transition read in the current column and records whether the latest output was 1.

The class of $\omega$-regular languages is closed under projection of a track and under complement. Thus after all the alternating word quantifiers of (1), the relation on advice, start and bit play is still $\omega$-regular. It is Borel by deterministic Muller recognition. Fixing the advice and start gives a Borel section, even when the advice is noncomputable. Apply Borel determinacy and §2, taking the initial compact space to be the advice streams. Padding states and appending transitions extend any finite advice. This proof is uniform in $b,d,k$ in ZFC.

For the automata facts see [*Computational Logic*, §3.4](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/muller/cl.pdf#page=82) and [the deterministic Muller characterization, Theorem 1.17](https://people.mpi-sws.org/~mvahanwa/publications/det-parity.pdf#page=11). The proof does not assert that the section after fixing arbitrary advice is itself regular.

### 5.2 A comparison using only one digit at a time

Fix a standard positive integer $q$ and put $m=\lceil N^{1/q}\rceil$. Modify §3.1 as follows, retaining the same seed.

* On the table branch keep slots $j<m$ only. Store at most $\lfloor\log_2 m\rfloor$ interleaved bits.
* On the clock branch put $p=c+1$ for the first marked odd position as before. Set
  $$
  u=(c/2)\bmod q,\qquad B=m^{u+1},\qquad
  a=B\lfloor p/B\rfloor,\qquad
  i=\min(\operatorname{val}(y_1\cdots y_c),m-1).
  $$
  For $t\ge p$ output
  $$
     [\,x_p=[a+i m^u\le t]\,].                                     \tag{4}
  $$
  As before there are zeros from time 2 before the mark.

This takes $O_q(m)$ states. Cap the accumulator at $m-1$. At the mark retain $u,i,x_p$. In the block of length $B$ containing the mark, compare $i m^u$ with $t\bmod B$ using the layer table. Latch the comparison true at the next block boundary and keep it true forever. If the mark itself is a block boundary it starts a fresh block. Equivalently one can latch as soon as the comparison first becomes true. There is **no need to remember $a$**. The same capped accumulator works before the mark for every level.

Now work with a fair run and cut $I$ as before. Whenever $p\in I$, the argument for (2) shows that the permanent strategy must be A and must compute, on the possible digit inputs $i$, whether
$$
              a+i m^u\in I.                                       \tag{5}
$$
Indeed the bracket in (4) is eventually the bit (5) on the cut. A B strategy loses against one of two internally coded words differing at $p$, and any wrong A answer violates liveness. For each such start the set of digits answered positively on canonical inputs is internal.

**Claim.** $m\notin I$. Otherwise start at $a=0$ with the block $[0,m^q)$ containing all of $I$. For $u=q-1,q-2,\ldots,0$ maintain a block $[a,a+m^{u+1})$ with $a\in I$ and its right endpoint outside $I$. Earlier points of $I$ may of course precede this block.

Choose a mark $p\in I$ inside the block selecting level $u$, with $2^{p-1}\ge m$. When $a=0$ take an odd position just past the bit length of $m$ with the desired residue, a bounded standard offset and still below $m$. When $a>0$ one has $a\ge m$, and an odd position at most $2q$ steps after $a$ suffices. This uses only successor closure and $m$ being nonstandard. Every digit $0\le i<m$ can be played. The internal set given by (5) contains 0 and has a largest digit $h$. Replace the block by
$$
        [a+h m^u,\ a+(h+1)m^u).
$$
The left endpoint is in $I$. The right endpoint is outside by maximality or by the old endpoint if $h=m-1$. After the standard $q$ steps this gives consecutive integers across the cut, impossible. This proves the claim. Crucially this descent does not iterate externally a nonstandard number of times.

For any $b\in I$, take an even $c\ge b$ in $I$ with $(c/2)\bmod q=0$, using a bounded standard offset. Now $p=c+1<m$, $u=0$, and $a=0$. On the interval $i<\min(2^c,m)$ the internal answers agree with membership in $I$. If $2^c\notin I$, this bounded internal set again equals the whole cut, impossible. Thus $I$ is exponentially closed. Since $m$ is outside the cut, the truncated table branch still supplies **every** slot required in §3.4. The rest of the lower proof is unchanged.

Finally for a width cap $\lfloor N^{1/r}\rfloor$ use $q=r+1$. The fixed constant in $O_q(m)$ is absorbed at sufficiently large $N$, automatically in the nonstandard argument. For the upper bound use §2 on all operations. The proof requires no assumption that a width restriction depending on $N$ is preserved under truncation. The argument for the single restricted sentence with $d=k$ in §4 also works here, since the width estimate is independent of arity.

This leaves a real interval to investigate. The proof for constant width allows $b$ to depend arbitrarily on $k$ before $N$ is chosen. The proof for powers uses a fixed number of digits. Neither settles, for example, a cap of $\lceil\log_2 N\rceil$ states.


## 6. What to check next

**Nearest comparisons.** The project antecedents are the common inspection windows in the earlier Woodin window games, the actual packet problem in the diagonal restart and deadline notes, and §5 of the two-edge note. The old test compared maps on truncated trees. This one studies recurrence of binary outputs of a single causal operation under repeated play. The lower proof uses the actual range at the seed, then the very same intermediate choices at every later challenge.

Dmytro Taranovsky's [*Finitistic Properties of High Complexity*, Theorem 6.7](https://taranovsky.github.io/FinitismPaper.html) compares lightface projective determinacy with games using sufficiently good estimators. The quantification over goodness is a central difference. Here the size question has a literal finite minimax predicate, with no external goodness restriction. Harvey Friedman's [FOM 429, *Finite Games and Incompleteness 2*](https://fomarchive.ugent.be/2010-June/014827.html) studies regularity of strategies on spans in downward relation games. No order-invariance, lower shift or span condition occurs here. Olivier Finkel's [*The Determinacy of Context-Free Games*](https://arxiv.org/abs/1312.3412) is particularly relevant to the memory question. He obtains effective analytic determinacy from infinite games with real-time one-counter Büchi acceptance. The present question has a finite horizon and common inspection times, with a deterministic operation and a separate alternating whole-word tail. I found no exact match in the searches. Priority remains open.

**Upper references.** Donald Martin and John Steel, [*Projective determinacy*](https://pmc.ncbi.nlm.nih.gov/articles/PMC282021/), and Martin, [*Determinacy of Infinitely Long Games*, chapter 8](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=420). These cover the determinacy input. The compactness and cut arguments above are the parts being proposed.

**Computation.** Run check-replay-windows.py with Python 3.10 or newer and assertions enabled. It implements exact finite minimax for rules reading only the first bit of each input track, allowing arbitrary output words. Later input bits then have no effect on labels, moves available at a given first-bit history, or future first-bit states. Identical histories with identical remaining options can be merged because a move may be replayed arbitrarily. It compares 1,268 constant boards with the formula in §2, checks 272 Boolean tables without state dependence, the examples, 16,368 clock comparisons and 38,860 prefix addresses. It also compares the direct rule with the scanning implementation on 2,400 reproducible inputs, including the small-width variants, and checks 139,828 finite endpoint descents. These are local tests. They do not test nonstandard cuts or verify the metatheorem.

**Project assessment.** The operation is elementary. The hard part is simultaneous stabilization on an adaptively growing family of runs of the same operation. Erasing either the public strategy or the whole-word tail gives a ZFC proof with all the other machinery still present. At a fixed sufficiently large $d$, increasing $k$ adds inspections and replays without increasing the complexity of the tail. The programmability of $F$ is the main naturalness concern. The finite condition asks for no internal universe or logical correctness, even in an intermediate round. The lower proof derives such consequences from the frequency test. There is no self-distributive law, distinguished integer orbit or identified Laver-table quotient. The upper hypothesis is well below the intended rank-into-rank benchmark. This is not a proof of strict arithmetic separation from LT.

**Decision — continue.** First independently try to break the strategy restriction, the quantifier transfer and the formal use of Theorem 7.10. Then determine whether $RW_2$, with one whole word from each player, already implies $\mathrm{Con}(W)$. Its upper proof only uses determinacy for a single $\boldsymbol{\Sigma}^1_2$ form. The unresolved point is how much comprehension is needed in the lower proof at that fixed depth. It would also be valuable to decide whether the same lower bound survives when only the seed can be used. The fixed-size counterexample alone leaves this open. The logarithmic-state case in §5 offers a separate way to isolate what memory is buying.

