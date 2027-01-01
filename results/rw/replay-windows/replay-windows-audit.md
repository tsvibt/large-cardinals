> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/replay-windows-audit.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for four claims, which are checked by a second reader (Claude, claude-opus-5-6). First, in section 2: PA proves that RW and its registration form Q are equivalent. Second, in section 5: RW lies strictly below LT over PA, assuming Hu's Theorem A (a preprint, not checked here), the published Martin–Steel theorem, and, for strictness, the consistency of ZFC with infinitely many Woodin cardinals. Third, in section 6.1: for each fixed d, second-order arithmetic with lightface projective determinacy proves S_d. Fourth, in section 6.3: the two inclusions for the scheme of all S_d, called the draft sandwich there. Changes at import: 4 links remapped; working-process remarks restated or cut. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-rw-below-laver-periods-summary.md](../../../reviews/2026-12-31-claude-rw-below-laver-periods-summary.md), for the first two claims only.
>
> Report: [reviews/2026-12-31-claude-s-zfc-proof-summary.md](../../../reviews/2026-12-31-claude-s-zfc-proof-summary.md), for the third claim only.
>
> Report: [reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md](../../../reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md), for the fourth claim only.

# Replay Windows under the project criteria

> **Update.** The proposed one-game direction in §6 has since yielded a [ZFC proof](one-game-investigation.md). The [current assessment](research-status.md) returns to the unrestricted candidate for verification and keeps the model-construction concern explicit.

Research audit · 27 December 2026 · Draft arguments for scrutiny

The source is the 27 December Replay Windows draft, version 0. This audit supersedes its recommendation about the direction of research. PD denotes projective determinacy throughout.

**Decision. Redirect the flagship search to one fixed game.** Keep the original Replay Windows (RW) as a candidate numerical formulation of projective determinacy. I would withdraw the earlier suggestion that the recurrence of a single operation explains its strength. The key evidence is a finite equivalence in §2. Even the restricted operation with only one generation of feedback lets an opponent present arbitrary new payoff tables, online, with a constant factor in the number of rounds once the arity is covered.

The distinction that matters is between the **statement**, the **adversarial board used to prove a lower bound**, and the **model obtained in the proof**. Only the last is plainly a model. The finite statement passes the literal model-diagram test. It is too close to the project's broader exclusion of accumulating answers to arbitrary predicates for me to recommend it as the flagship example. This judgment does not depend on the correctness of the proposed Woodin consistency lower bound.

| Criterion | Assessment | Decisive observation |
| --- | --- | --- |
| Model construction | Literal pass, serious problem under the functional test | The finite rule has no model domain. Arbitrary game registration is exactly equivalent. Even a single-bit answer format retains the arithmetic consequences of full comprehension. |
| Simplicity | Mixed | The version in §2 has fewer rules. It exposes how much of the operation was serving as a way of naming problems. |
| Originality | Plausible, narrower than first suggested | The closest prior construction is Taranovsky's estimator game. The distinctive candidate contribution is an ordinary numerical bound using online common inspections and replay, with a converse via cuts. |
| Evidence against ZFC | Substantial, conditional on draft proofs | The public game after alternating projections is the high-strength step. The one-bit answer version is provable in ZFC. |
| Below LT | Pass conditional on the upper proof and Hu's theorem | Arithmetic reflection gives the forward implication. Gödel II rules out the reverse under the stated consistency assumption. |

The finite equivalence, the single-bit comparison and the one-game results below are deductions for this audit. They have not been formally verified. The originality assessment is a search result, not a priority claim.

## 1. Exact object under review

Take integers $k\ge 1,d\ge0,N>k$. Bits are numbered $1,\ldots,N$. A table is causal if its first $t$ output bits depend only on the first $t$ bits of all input words. In RW one table $F(s,x,y,z_1,\ldots,z_d)$ maps words to a word.

* The initial start is $s=0^N$. At each new occurrence of a start, Keeper permanently chooses a side A or B and a strategy for that side in the alternating bit play $x_1,y_1,\ldots,x_N,y_N$, with A writing $x$.
* Each round Challenger chooses any start and any compatible bit play. Then A and B alternately supply $d$ whole words $z_1,\ldots,z_d$, starting with A. Keeper plays the chosen side. Challenger can instead resume an earlier play just before any whole-word move, preserving the occurrence and all earlier moves. All continuations remain available.
* Record the output as live for A and quiet for B. It is also a new start, whose own designation is free. Set $t_0=k$. After round $j$ Keeper chooses $t_j$ strictly larger and at most $N$. Each row **born before** round $j$ must have a 1 in $(t_{j-1},t_j]$ if live and none if quiet.

Write $RW_d$ for $\forall k\,\exists N>k$ such that Keeper wins on every table. Write $RW$ for the single sentence with $d=k$. All finite tests use ordinary finite minimax. The individual fixed-$d$ sentences form a scheme, distinct from their uniform quantification.

**Example.** For $k=3,N=6,d=1$, let every output bit be $(1-s_1)[x_1=(z_1)_1]$. At a start beginning with 0 choose A and copy $x_1$ on the whole-word move. The result is all ones. At a start beginning with 1 choose B, giving all zeros. Use cuts $4,5,6$. The first row is live while its designation as a new start is B. Already this example needs two meanings of the same side label.

## 2. A finite test of what the feedback rule buys

### 2.1 Remove the feedback rule altogether

Consider this alternative contest $Q_d$ with the same quantifiers over $k,N$ and the same clock.

1. At the beginning of each round Challenger supplies **any new causal table** $P(x,y,z_1,\ldots,z_d)$, with knowledge of the entire history. Keeper chooses its permanent side and bit strategy.
2. Challenger plays on any registered table, including the new one, or replays from a saved whole-word boundary. The rules for completing a row and inspecting earlier rows are unchanged. The resulting word has no other use.

This has no initial word, no requirement that new inputs actually be reached, and no iteration of an operation. For example, a new table can be chosen in response to the complete bit strategy just disclosed for a previous one. Duplicates may be registered.

Let $U_d$ be the restriction from the original draft, with only the explicit operation below and only seed outputs usable as new starts. Every completed row still scores. I obtain
$$
 \boxed{\mathrm{PA}\vdash (Q_d\leftrightarrow RW_d)\ \land\ (RW_d\leftrightarrow U_d).}
$$
The construction also proves equivalence for the three **single** sentences with $d=k$. The arity is preserved for a fixed $d$. This strengthens the scheme comparison in the original note. It makes no use of compactness, determinacy, nonstandard models or the metatheorem in that note.

**Easy directions.** To play RW using $Q_d$, submit the seed's section $P=F(0^N,-)$ first. At the beginning of the next round submit the section of the output just obtained. Keeper can compute this registration when the start is born. No opposing move intervenes and the preceding cut is already determined by the simulated strategy. The final unused designation is arbitrary. Replays have exactly the same boundaries. Thus $Q_d$ gives $RW_d$ with the same sizes. Restricting the board and the allowable starts gives $U_d$.

### 2.2 The explicit operation in the difficult direction

Let the physical board have $K$ rounds, $D$ whole-word moves, and length $N$. The following restates the operation in §3.1 of the draft. Output $y_1$ at time 1. At later times use these branches.

* If $s_2=0$, output 1 at even times and $y_t$ at odd times.
* If $s_2=s_1=1$, let $p=c+1$ be the first odd position at least 3 with $s_p=1$. Before the mark output zero from time 2. If there is no mark, continue with zeros. From the mark on output
  $$[x_p=[i\le t]],\qquad i=\operatorname{val}(y_1\ldots y_c),$$
  with leading zeros allowed.
* If $s_2=1,s_1=0$, each odd time $t=2j+1\ge3$ is a possible slot. Drop the leading 1 of the binary numeral of $j$. If the remainder describes $n\ge1$ complete columns of $D+2$ bits each, and they match the first $n$ columns of the actual play, output $s_t$. Otherwise output zero. Output zero at even times.

At the seed, B is impossible as long as there are at least three rounds. The first row has ones at every even time, so two successive nonempty inspection intervals cannot both miss them. A is compulsory. Challenger can therefore issue **every** start with ones at all even positions by choosing the odd $y$-bits. No tail choices affect this. The clock and slot instructions are available throughout the contest.

### 2.3 Five rounds force a jump

Suppose Keeper has a winning continuation at a current cut $T\ge8$ with five rounds available. There is a legal way to spend five rounds ending at a cut at least $2^T-1$.

Choose $c$ the least even number at least $T$, so $p=c+1\le T+2$. Issue this clock via the seed in round 1 of the block. The mark fits since at least five cuts remain. By the end of round 2 the physical cut is already at least $p$. The two responses in different plays below are fixed by the same stored strategy.

* If Keeper chose B at this clock, play the two $x$-words that are zero up to $c$, differ at $p$, and are zero thereafter, in rounds 2 and 3. They give the same $i$. The rows are complementary past $p$, so they cannot both be quiet in round 4.
* For A, write $h(i)$ for the permanent bit $x_p$ against the $c$-bit expansion of $i$ padded with zeros. A zero at $h(0)$ loses by playing that input in round 2 and testing in round 3. If there is a first zero at $i>0$, play $i-1$ and $i$ in rounds 2 and 3. Past the mark the two live rows require a time at least $i-1$ and a time less than $i$, respectively. **Every integer interval meeting both requirements contains $i-1$.** Rounds 4 and 5 are disjoint, a contradiction.
* Thus $h$ is all ones. Play $2^c-1$ in round 2. The round 3 interval must reach $2^c-1$. Finish with arbitrary seed plays.

The contradictory continuations merely show which answers are impossible. None requires advance knowledge of future cuts. The argument also shows why an insufficiently long board could not have had a winning continuation.

Two such blocks from $T$ cover every slot of length at most $T$, provided $D\le T$. Indeed the largest such position is bounded by
$$
 L_D(T)=2^{(D+2)T+2}-1
     \le 2^{2^T-1}-1
$$
since $2^T-1\ge (T+2)T+2$ for $T\ge8$. Each matching slot of length $n$ has physical time at least $n$.

### 2.4 Simulating the arbitrary tables

For a target $k,d$ choose $K=\max(12k,d,8)$ and $D=d$ in the fixed-arity case. In the uniform case $d=k$, use $K=12k$ and $D=K$. Use the same word length $N$ provided by the physical assertion. In either case $D\le K$. Spend twelve physical rounds on each target round.

1. Issue a start by the seed. On the slot for each tuple of length $n$ whose address fits, write the $n$th bit of the newly requested table at those prefixes. Ignore any extra tracks. This is well-defined by causality. Use the physical side and bit strategy as the registration response.
2. Carry out the requested play or replay on that start or any earlier registered one. For any extra tail moves simulate Keeper and use dummy Challenger moves. Keep the saved occurrences. Let $b_j$ be the physical cut at the end of this second round. Use $b_j$ as the target cut, with $b_0=k$.
3. Spend ten rounds on two successive jumps from $b_j$. This can be computed before asking for the next target move. Physical time now covers all slots of lengths through $b_j$.

For every earlier **live** target row, the first physical round of the current block contains a hit after all the slots through $b_{j-1}$, by the preceding block's jumps. That hit is a matching slot of some length $n>b_{j-1}$ and $n\le b_j$, giving a target hit. For an earlier **quiet** row, every matching slot with $b_{j-1}<n\le b_j$ lies after $b_{j-1}$ and no later than the end of the current block. All that time is covered by quiet inspections, so there is no target hit. In the first block no prior target row exists. The exceptional physical bit at time 1 never enters a test.

This handles both the large gaps between addresses and the possibility that an address varies from play to play. Simply taking logarithms of the cuts would not work. All operations are finite searches, padding and bounded simulations formalizable in PA. In particular the proof is uniform when $D=K$.

**Interpretation.** No bound on the complexity of a future game is enforced by making its input be the actual output of another play. The arbitrary new table need only be supplied where its bits can be inspected. One generation suffices. This says much more than comparing the consistency strengths of two problems.

## 3. Does this actually build a model?

### Evidence against the literal diagnosis

The winning object is a finite strategy tree. There is no list of objects closed under specified operations, no application map required to be correct on that list, no diagram of a membership relation, and no designated satisfaction predicate. Output rows are observations, with no requirement to be internally definable from one another. Strategies at two equal inputs may differ. Neither opponent plays nor strategies have to belong to a smaller domain chosen by Keeper.

There need not even be one instant at which all live and quiet labels agree with the bits. For example, on the two constant-in-play tables with outputs $1010\ldots$ and $0101\ldots$, choose A on both, and take every interval of length two. Both pass on every subsequent inspection and the two streams never flash together. In the contest restricted to those two tables this works for any $k$ at $N=3k$. Thus interpreting live as truth at a shared finite cutoff is invalid. This example does not refute an interpretation using recurrence.

In the lower proof, the class of sets consists of **all** internal words restricted to a cut chosen by an external fair schedule. Keeper never enumerates this domain. A cut proof alone is no reason to reject a finite principle. Compare the use of indicators in [Keita Yokoyama's account of Paris–Harrington and second-order arithmetic](https://ems.press/books/standalone/275/5437).

### Stronger evidence for the project's functional objection

In the exact formulation $Q_d$, one player supplies new predicates and the other owes a permanent answer policy for each of them, exposed to further challenges in the same history. In the universal board, whatever first looked like iterating a mathematical operation is only used to distribute arbitrary programs. Neither algebraic relations among the programs nor repeated composition explain the lower bound. The finite simulation in §2 works even if the nonstandard proof collapses.

Here is a quantitative control. Remove essentially the entire public game, letting B ask **one question** and A provide **one bit**. Leave the arbitrary causal tables for the tail, the common clock and replay intact.

### 3.1 The one-bit restriction

At registration specify a prefix-free set of nonempty binary question words of lengths below $N$. B's stream asks the first question $q$ appearing as a prefix, at length $\ell$. Only A's bit $b=x_{\ell+1}$ in response matters. Output 1 until the response. If no question arrives output 1 forever. After and including the response, the output is an arbitrary causal function of $q,b$ and the tail words. The remaining public bits have no effect. Denote this restriction of $Q_d$ by $C_d$.

**Finite test for exact answers.** Fix equal-length questions of length $m$ with $m+1\le k$, and any predicate $R(q,z_1,\ldots,z_e)$ on $m$-bit prefixes. Test the answer to
$$
 \exists z_1\ \forall z_2\ \cdots Q_e z_e\ R(q,z_1,\ldots,z_e)
$$
using $d=e+1$. If $b=1$, use the original matrix on the first $e$ moves, ignoring the last. If $b=0$, use its negation on the last $e$ moves, ignoring the first. This moves each quantifier to the other side. Repeat the resulting bit at every time from $m+1$ on.

If registered with at least one later inspection available and immediately testable, the side must be A. Against a B strategy the opponent can supply the correct bit and win the finite tail, forcing an all-one tested row. For side A, on canonical question streams every answer must be correct. A wrong bit lets Challenger force a row constantly zero throughout testing. In B's case run dummy A bits until the question is known. In A's case Challenger simply supplies the chosen question. No future numbering of formulas or coding of models is needed. Of course this particular bounded calculation is elementary in character and decidable by finite search. Its significance is what a single registration can demand.

### 3.2 What remains of the arithmetic strength?

**Draft comparison.** With $Z_2$ denoting full two-sorted second-order arithmetic without an extra choice scheme,
$$
 \mathrm{Th}_{\Pi^0_2}(\mathrm{PA}+\{C_d:d\in\mathbb N\})
     =\mathrm{Th}_{\Pi^0_2}(Z_2).
$$
The sentence with $d=k$ is provable in ZFC. The displayed comparison concerns the scheme.

**Upper direction.** For each finite question $q$ and bit $b$ on an infinite board let $P(q,b)$ say that alternating the $d$ tail quantifiers, beginning existentially, makes the output flash unboundedly often. At fixed $d$ this is one second-order formula with the table as a parameter. If every question has a successful bit, comprehension selects the least such bit at every question. A wins, including on a stream which never asks. Otherwise B chooses a question with neither bit successful. Maintain the appropriate polarity of the remaining quantifiers at every saved prefix. Use the birth interval to get past all quiet flashes and advance to a fresh flash on each older live row.

For completeness, the compactness step works with each newly offered table. Code the question tree by membership bits for finite words and the causal tables by labels. Prefix-freeness defines a closed space, and every finite code extends by adding no questions. At an infinite-coded partial history, failure of the remaining finite game at size $N$ is clopen once $N$ covers the existing cuts. These failures decrease with $N$ by truncation. If all sizes fail before a Challenger choice, weak König's lemma supplies an infinite move retaining failure at every size. Before Keeper chooses, every fixed move retains such failure. Induct on the finite history maintaining both failure at all sizes and the infinite prescription. At the end previously chosen cuts work at a finite size, a contradiction. At fixed $d$ the invariant has fixed formula complexity, so the induction is available in $Z_2$. Set theory handles variable $d$ by ordinary recursion on the finite tail with sets of reals. No projective determinacy is used.

**Lower direction.** Work in a countable nonstandard model of PA plus the scheme, with any nonstandard $k$ above a specified number to preserve. Choose a fixed standard $d$ sufficient for the finite list of formulas under consideration. Externally, schedule every internal table for registration, and every opponent word at every registered start or relevant saved boundary, by dovetailing through standardly many rounds. Registration and a play can occur in the same round. The initial segment $I$ consisting of numbers below some cut in this external sequence contains $k$, has no last number, and is below $N$. All actual live rows have unbounded 1s there and all quiet ones bounded 1s.

For $c\in I$, $c>0$, the entire family of length-$c$ questions may ask whether the integer $i$ represented by the question has been reached by time $t$, giving output $[b=[i\le t]]$ after the response. B is impossible by comparing two answers to the same question. A must give $[i\in I]$ for every $i<2^c$. Otherwise some live row is eventually zero on the cut. If $2^c$ were outside $I$, the internal answer table would code the whole cut on a bounded internal interval. It would have a last positive answer by PA. Thus $I$ is closed under exponentiation.

Take as sets all restrictions to $I$ of internal words. Bounded coding and bounded comprehension with such parameters work by initial segment absoluteness. Set induction follows by minimizing below a counterexample. Public strategies restrict because finite histories have exponentially bounded addresses. Internal simulation on word representatives computes the restricted plays. Induct backward through the standard $d$ tail moves. At a Keeper move take the actual answer. At a Challenger move replay with any representative at the very same boundary. This verifies the required polarity of the quantified recurrence statement for every registered question in the cut.

For any fixed $\psi(n)$ with arbitrary available set parameters use questions $0^n1$ and the desired relation $b=1\leftrightarrow\psi(n)$. All $n\in I$ have such questions. Put this relation in prenex form over sets, representing each quantified number by the first 1 of a set, with default zero if missing. Singletons are available. Expand set equality and pad the prefix to start existentially and alternate. At time $t$ evaluate the remaining elementary matrix on the prefixes seen so far, with zeros for missing probes and the same default for first-1 codes. For any fixed tuple on $I$ these finite approximations stabilize to the matrix truth, since all needed term values and finitely many probes lie in $I$. The table is formed in the ambient model on representatives, with no reference to $I$. This works for a finite list with $d$ sufficiently large.

At every question one bit satisfies the relation. A B strategy could be beaten with that answer, or by stalling on its part. The permanent A strategy's canonical answer bits now form the comprehension set, obtained by internal simulation. Include the corresponding instances for induction. Thus the cut satisfies any selected finite fragment of $Z_2$. Failure of a $\Pi^0_2$ sentence has a numerical witness to a universal bounded-test failure. Choose $k$ larger than that witness. The failure persists on the cut. Compactness for the two-sorted theory proves the claimed inclusion as in the RW draft.

### 3.3 Verdict on the model line

This control locates the issue more precisely than the observation that some restricted game has a ZFC proof. The background mechanism by itself can implement a very general supply of sets. It does not reach the proposed Woodin lower bound on its own. In fact, ZFC proves the uniform one-bit assertion. Under the usual consistency assumption for ZFC this control cannot itself imply $\mathrm{Con}(\mathrm{ZFC})$ over PA.

I would **not** describe RW as a coded finite model of ZFC. That claim would lose the essential distinction above. I would reject the universal decoder as an independently natural finite operation and redirect work on unrestricted RW under the broader project test. Its extra starts implement general questioning, which the project criteria exclude. The strongest case for retaining RW is as a finite games result in its own right. A mathematical question about the actual orbit of an operation would need a restriction which prevents this exact simulation.

## 4. Originality audit

I searched by the operation, by translations of the operation, and by strength. Terms included finite approximations to determinacy, projective games with late real moves, estimator games, simultaneous windows, Büchi and co-Büchi objectives, branching recurrence and backtracking, cuts and indicators, arithmetic consequences of projective determinacy, and Friedman-style finite incompleteness. I checked full passages for the closest hits. Web and arXiv searches, the FOM archive and the project sources below do not cover unpublished or differently named work.

### 4.1 Closest external construction

Dmytro Taranovsky, [*Finitistic Properties of High Complexity*, §6, especially Definitions 6.3–6.4 and Theorems 6.6–6.7](https://taranovsky.github.io/FinitismPaper.html), is much closer than the first draft suggested. See also the [2016 FOM description](https://fomarchive.ugent.be/2016-August/020043.html).

| Ingredient | Taranovsky | Replay Windows |
| --- | --- | --- |
| Recurrence | A bounded interval tests for a hit, representing an unbounded search. | A live row must hit every later inspection interval. Quiet rows must miss all of them. |
| Reals and quantifiers | Finite collections of lower-level estimators coordinate witnesses and counterexamples. | One player may challenge a previous witness with new continuations at the same position. |
| Public strategy | Alternating bits, with a single strategy tested against many alternatives. | The same, with permanent commitments for each registered game. |
| Parameters | Theorem 6.7(a) treats lightface PD. Part (b) handles a real parameter and boldface PD with another estimator level. | Parameters occur as arbitrary tables in §2, including tables introduced in response to earlier strategies. |
| Adequacy | A finite estimator is tested relative to sufficiently good choices, defined using infinite data. A subsequent proposed axiomatization addresses this issue. | There is an ordinary finite minimax test at each size. No separate correctness condition is assumed for the chosen inspection times. |
| Result being compared | Equivalence with determinacy under the specified estimator semantics. | A proposed equality of arithmetic consequences for a scheme, and a separate single numerical assertion. |

Theorem 6.6 even uses an exponentially closed cut in a nonstandard proof. In RW the players' behavior is used to **derive** that closure. The discussion following 6.7 proposes axioms and conjectured equiconsistency, so saying the paper has no proposal for internalizing the semantics would be misleading. I did not find the present $\forall k\,\exists N$ replay rule there. A translation of estimator goodness into this particular game and back would require another argument.

### 4.2 Other precedents

* **Replay.** [Giorgi Japaridze, *A New Face of the Branching Recurrence of Computability Logic*, §2](https://arxiv.org/pdf/1102.1054#page=2) explicitly provides copies of positions which keep a shared past and allow different futures. Branching at a saved position has substantial prior art. The shared inspection schedule for realized output words is a different condition.
* **Windows.** [*Time Flies When Looking out of the Window*](https://arxiv.org/abs/2105.06686) is an example of specifying parity response within time windows. The bound and the position from which a response is owed play quite different roles from Keeper's successively chosen common cuts on a growing list of rows.
* **Small machines with large determinacy strength.** [Olivier Finkel, *The Determinacy of Context-Free Games*](https://arxiv.org/abs/1312.3412) obtains effective analytic determinacy from infinite games with real-time one-counter Büchi recognition. A simple machine need not mean a simple game. RW measures a deterministic finite-horizon operation with separate whole-word moves and shared inspections. The power-width argument in the earlier draft still supports arbitrary programs on the cut, so its small space bound is weak evidence of naturalness.
* **Friedman.** [FOM 429](https://fomarchive.ugent.be/2010-June/014827.html) and [433](https://fomarchive.ugent.be/2010-June/014848.html) use downward games, spans and shifts. [FOM 173, Proposition 2.1 and Theorem 2.2](https://fomarchive.ugent.be/2003-May/006637.html) announces a very high lower bound from sections of Borel images of countable sets. That comparison concerns strength. Its data are infinite. I found no reproduction of either finite or infinite construction here.
* **Projection.** The infinite payoff used in the RW proof is the ordinary alternating projection of a recurrent bit condition. An existential real can be viewed as a whole-word choice by A and a universal real as one by B. This part follows directly from the projective hierarchy. No new representation of Woodin extenders, measures, or Steel's flipping construction is supplied.

### 4.3 Closest project constructions

* [Earlier window games, §§5–6](../../woodin/window-games/woodin-window-games.md) already have positive families of tests, finite bags, projections by a common witness, and a compactness proof for simpler repeated hits. These are direct ancestors. The former equivalence still uses externally large families.
* [Finite tables of strategies, §2](../../woodin/finite-strategy-tables/finite-strategy-tables.md) is the closest internal rival. Its $F_0,F_C,F_1$ split already distinguishes comprehension, choice and full play. It selects nested domains, tracks arithmetic and application on them, refines colors and demands strategies and replies at specified levels. RW avoids those requirements, yet §3 recovers a closely related split in what the public game is allowed to see. The older draft targets **uniform reflection**. Equality of $\Pi^0_2$ consequences of a scheme in the RW draft does not prove equivalence to that single reflection principle.
* [Project questions on Woodins](../../program/questions-by-cardinal/README.md#woodin), the diagonal tree notes and the two-edge follow-up ask whether earlier replies constrain later tests. Section 2 answers that question negatively for the new decoder at the level of numerical strength. It says nothing about the old two-edge rule itself.
* [Strong-cardinal square restrictions](../../strong/copying-and-restrictions/README.md) provide the relevant negative control. There the project rejected a background copy already supporting an interpretation of ZFC. Here the one-bit control reaches second-order arithmetic in the scheme comparison and has a ZFC proof even uniformly. That difference matters.

**Narrowest plausible originality claim.** A common, adaptively chosen sequence of finite inspection intervals, coupled to challenges at saved word boundaries, may support a wholly numerical transfer for projective games. The five-round forcing and twelve-round simulation are separate concrete candidate results. Nothing found establishes priority for these claims. I would not claim the first finite treatment of PD, the first use of replay, or a new specifically Woodin operation.

## 5. Strength and its limitations

Write $W$ for ZFC with one Woodin cardinal. The original proof uses the payoff
$$
  \exists z_1\forall z_2\cdots Q_d z_d\
  [\text{the output has unboundedly many 1s}].
$$
The alternating whole words implement projections. The permanent public policy needs to win against a stream supplied over time. The observations on all saved continuations must use the same notion of unboundedness. Without the public bit play, set-sized backward induction and compactness suffice in ZFC. Without the tail the payoff is Borel. With bounded memory width, the advice-and-automata proof in the original draft keeps the projected payoff Borel. These comparisons and §3 identify the public interaction as indispensable to the *known* high-strength argument.

**What survives scrutiny so far.** The fixed-$d$ upper argument via nested failure sets does not assume continuity of an entire whole-word response function. In the other direction the schedule must revisit actual occurrences, not just similar prefixes. Every proposed code can indeed be supplied, by §2. The cut proof preserves a possibly nonstandard counterexample to a $\Pi^0_2$ theorem. I found no contradiction at these steps. This audit is not an independent formal verification of the original argument.

The upper proof invokes [Martin's book, chapter 8, reporting Martin–Steel](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=420). For the lower proof, [Koellner–Woodin, Theorem 7.10](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186) is a statement inside second-order arithmetic with **boldface** $\Delta^1_2$ determinacy. This matters for deriving the numerical consistency statement. I am relying on their theorem, including its internal model conclusion. The distinct lightface consistency statements nearby are insufficient for that step. No particular small $d$ giving the Woodin lower bound has been established.

**LT correction.** Put $W_\omega=\mathrm{ZFC}+$ “there are infinitely many Woodins”, and let $T_H$ add to ZFC an $n$-huge cardinal for every standard $n$ separately. [Hu's preprint, Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2), gives over PA that LT is arithmetic $\Pi^0_2$ reflection for $T_H$. Already a huge embedding with critical point $\kappa$ and target $\lambda=j(\kappa)$ supplies $V_\lambda$ with $\kappa$ supercompact there. Indeed $\lambda$ is inaccessible by closure and the derived measures for each smaller degree lie below $\lambda$. A supercompact is a limit of Woodins, as in [Jech, chapter 34](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/34-supercompact_cardinals_and_the_real_line.pdf#page=2). Thus $T_H$ can use this transitive rank to prove both the arithmetic RW upper conclusion and $\mathrm{Con}(W_\omega)$. Arithmetic reflection gives both from LT. If PA proved $RW\to LT$, then $W_\omega$ would prove its own consistency. Subject to the upper proof, Hu and consistency of $W_\omega$, this gives strict arithmetic separation from LT. It is independent of the RW lower proof. The caution about this point in the original file was excessive.

## 6. A cleaner question left by the audit

### One public game

Use one causal table $G(x,y,z_1,\ldots,z_d)$, no start word at all. Keeper chooses **one** side and **one** bit strategy at the outset. In each of $k$ rounds Challenger runs another compatible bit play or resumes a saved play just before a whole-word move. The sides complete the alternating whole words. Append the output row and advance a common cut from $t_0=k$. For A every earlier row must hit the new interval. For B every earlier row must miss it. Call the same $\forall k\,\exists N>k$ assertion $S_d$. The single sentence uses $d=k$.

All rows have the same label. No new side or bit strategy can be demanded after the first move, even if a replay exposes a new real. This is a restriction of RW by using the seed only. For a tiny example with $d=1$, output a constant 1 precisely when $(z_1)_1=x_1$. Choose A and copy the bit, so $N=2k$ works. The clock alone requires $N\ge 2k$.

There is no claim that the new question has passed a separate priority check. It was already posed as the seed-only restriction in the first draft. Here are new reasons to investigate it.

### 6.1 Upper bound without arbitrary real parameters

For fixed $d$, full second-order arithmetic with **lightface** projective determinacy suffices for $S_d$. Suppose it fails. Take the least offending $k$. The tree of bad finite causal tables is finitely branching. Failure restricts to smaller heights because a winning prescription at a smaller height can be padded. Below the first tested height use the full tree. Being bad at a finite size is arithmetic, as is having descendants at arbitrarily large heights. The leftmost infinite path is therefore arithmetically definable, with $k$ itself defined by the least-failure condition.

Take the projected recurrence payoff for this single infinite table. Substituting the definition of the path makes it a projective formula without any real parameter. Apply lightface determinacy and the compactness argument of §3.2 for the saved moves and cuts. This contradicts badness. For full RW the same trick could name the original board, but it would still have to handle later starts depending on arbitrary opposing streams. That is exactly the parameter issue.

### 6.2 Preserving exponential closure with one strategy

One could worry that without new starts there is no way to recover even one game in the cut. We can arrange a choice of three branches in **one** game. For any specified table $G$ use the opening bit pair to select as follows.

| Opening | Rest of the play |
| --- | --- |
| $x_1=1$ | B must answer a numerical clock question from A. |
| $x_1=0,y_1=1$ | A must answer a numerical clock question from B. |
| $x_1=y_1=0$ | Run $G$ on the remaining public pairs with output delayed by one position. |

Take output zero at the opening. A question consists of $c$ zeros, a 1, then $c$ bits for $i<2^c$, on the questioner's subsequent track. Take the answerer's bit $h$ on the next pair, at physical time $p=2c+3$. On the A-answer branch output 1 before the response, then $[h=[i\le t]]$. On the B-answer branch output 0 before the response, then its complement. If there is no complete question and response keep the default. Ignore the tail on the clock branches. On the $G$ branch take the ordinary tail prefixes, without shifting them. All three branches are causal.

Run a winning prescription in a countable nonstandard model for a nonstandard $k$, with the same fair schedule of public opponents and tail challenges. Define $I$ by the successive cuts. For a fixed opponent word, an eventual wrong answer in the cut defeats the chosen side, since A needs unbounded flashes and B needs bounded flashes.

If Keeper chose A, it cannot open with 1. Against that play B can supply dummy bits until A finishes the question, then select the response so that the B-answer branch is eventually zero on $I$. If A never finishes on $I$, the default is already zero. In the completed case choose between two internally coded B words identical up to the response. Similarly a B strategy cannot answer $x_1=0$ by $y_1=1$. A can then make the A-answer branch eventually one, including by default if B stalls. These arguments use no assumption that $I$ is exponentially closed. A question ending on the cut has its response position there by successor closure.

Thus either selected side must play the $G$ branch when the opponent permits. It must also answer its own clock branch when the opponent selects it. For each $c$ with $2c+3\in I$, the same argument as before gives $2^c\in I$, using the canonical question words with all later bits zero. To remove this proviso take any large $b\in I$ and $c=\lfloor(b-3)/2\rfloor$. Then $2^c\in I$ and $2^c>2b+3$ for all sufficiently large $b$. Hence $2b+3\in I$ and the argument applies again at $c=b$. The small cases are automatic. There was no circular assumption of additive closure.

In particular the strategy can now be restricted and every replay interpreted on the cut. The delayed $G$ branch gives determinacy there for that game. When $G$ has internal length $N$, the final ignored position causes no problem, as the cut is below $N$. The choice of cut may depend on $G$.

### 6.3 Several fixed games can be combined without asking new questions

For finitely many formula payoffs $P_1,\ldots,P_r$ without real parameters, form the single formula
$$
 H(x,y)=\bigvee_{j=1}^r
 \left(\bigwedge_{i<j}\operatorname{Det}(P_i)
 \ \land\ \neg\operatorname{Det}(P_j)\ \land\ P_j(x,y)\right).
$$
Here $\operatorname{Det}$ is expanded as the ordinary second-order formula quantifying over public strategies and plays. There is no uniform satisfaction predicate. If any listed game fails to be determined in a structure, $H$ there has exactly the payoff of the first failing game. Thus determinacy of $H$ implies determinacy of every listed game in that very structure. This is a case distinction in a proof, with no change to the finite rule.

Using the same first-1 decoding and stabilization as §3.2, compile $H$ into a causal table with sufficiently many but standardly many whole words. Exponential closure ensures every required prefix has a code on the cut. Apply §6.2. This deals with arbitrary fixed finite lists simultaneously, including the following two sorts of games.

* For comprehension for a formula $\psi(n)$ without set parameters, B announces $n$ in unary and A gives the truth bit on the next pair. Stalling loses for B. Either actual bit can be supplied against a B strategy, so B cannot win. A's winning policy supplies the set of true instances. Numeric parameters can be folded into the input by pairing.
* For determinacy of a formula family $P_n$, first include that comprehension game for $\neg\operatorname{Det}(P_n)$. Also include a game with the payoff of $P_n$ for the least failing $n$, if any, and constant false otherwise. Existence of the comprehension set and set induction ensure a least failure when there is one. The second game precludes that failure. Both payoff descriptions use no free set parameter.

For precision, let $L$ consist of the elementary arithmetic and coding axioms, set induction, bounded comprehension with set parameters, parameter-free full comprehension, and determinacy of all formula bit games with number parameters but no additional free set parameters. One can include ordinary PA on the number sort. Use a language with elementary pairing and coding. The last two schemes need not hold for arbitrary real parameters. The cut automatically gives the bounded background, and pairing and the first bullet handle induction on ordinary arithmetic formulas. The same finite-fragment proof preserving failure of a numerical $\Pi^0_2$ statement gives the **draft sandwich**
$$
 \mathrm{Th}_{\Pi^0_2}(L)
 \ \subseteq\
 \mathrm{Th}_{\Pi^0_2}(\mathrm{PA}+\{S_d:d\in\mathbb N\})
 \ \subseteq\
 \mathrm{Th}_{\Pi^0_2}(Z_2+\text{lightface PD}).
$$

**The obstruction.** For a family indexed by arbitrary reals, the preceding argument supplies no first failure. Even external countability of a model need not give it a definable internal enumeration. An internal witness that some real is bad need not provide a definable choice of one. Also, full comprehension without parameters cannot simply be substituted for unrestricted comprehension. See [Victoria Gitman, *Parameter-free schemes in second-order arithmetic*, introduction](https://victoriagitman.github.io/files/parameterfreeSchemes.pdf). Her separation results alone say nothing decisive about the extra determinacy axioms here. Compare also [Sven Manthe, *Sharps in second-order arithmetic*](https://arxiv.org/abs/2612.34547) on the risks of transferring a familiar set-theoretic implication to a weak base. I do **not** infer $\mathrm{Con}(\mathrm{ZFC})$ or $\mathrm{Con}(W)$ for one game from these observations.

### 6.4 Checks and decision

For §2.3 I enumerated all triples $0\le l<m<r\le N$, $2\le N\le23$, with thresholds $1\le i\le N+2$. All 263,120 cases confirmed the two-window obstruction. I also checked 33,117 exponent bounds for $8\le T\le256,0\le D\le T$ and 36,108 slot addresses for $0\le D\le4$ and positive column counts with at most 14 play bits. These are local arithmetic checks. They do not verify the strategy transformations or the model-theoretic arguments.

**Recommendation.** Preserve the original formulation as a candidate bridge from finite games to determinacy. Stop optimizing its universal decoder as a route to naturalness. Investigate the single-game version with $d$ fixed. The first substantive question is whether one can establish a consistency lower bound beyond ZFC for it without reintroducing arbitrary new commitments. A second question is whether a direct ZFC proof can exploit the absence of those commitments. Success on either would identify how much of the original phenomenon came from administering many unrelated games.

