> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/research-status.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped; working-process remarks restated or cut. Not peer reviewed.

# What Replay Windows appears to capture

27 December 2026 · [Statement](README.md) · [Formalization roadmap](lean-handoff.md) · [Earlier attempts](precursors/README.md)

**Current judgment.** Verify this candidate. There is a finite game one can play and understand before studying its lower bound. The strongest reason to take it seriously is that one can explain how a winning strategy might recover a whole family of determined games, and also exhibit closely related games where a ZFC strategy defeats that argument. The main reservation is the freedom to introduce arbitrary new games during play.

## 1. What accounts for the proposed strength?

For the upper proof, imagine letting each word continue forever. If A wants a row that flashes infinitely often, A's first whole word is an existential real choice, B's next is universal, and so on. The resulting payoff for the preceding bit game is projective. The distinctive large-cardinal input is determinacy for that public game with real parameters. This is an application of a consequence of Woodin cardinals. We do not have a new finite characterization of the extender definition of Woodinness.

For the proposed reversal, four separate facts have to hold on the **same run**.

* A permanent public strategy can be probed on every opponent stream in the eventual domain.
* An answer actually given before a later word remains fixed while that later word ranges over new challenges. Otherwise a would-be witness to $\exists u\,\forall v$ could change with $v$.
* At every inspection all older rows are tested using one pair of endpoints. On the resulting cut every live row recurs and every quiet row eventually stops. They need not flash at the same instant.
* New games can enter after earlier commitments. The same final cut must support all their claims, including those for games whose parameters were unavailable at the outset.

In the registration version $Q$, a table asking whether a time has reached a binary integer forces an exponential jump. This is why the common cut supports elementary coding. That part of the mechanism already works with no tail, a ZFC case. The extra strength is proposed to come from recovering winning public strategies after alternating whole-word choices. See [the four-round argument and the fair schedule](numerical-finitization.md#3-four-rounds-force-a-jump).

The old [diagonal tree problem](precursors/diagonal-stages.md) needed to extend success on a strategy's range to global correctness of a coloring. That implication failed even for finite boards. In the present proof every universal challenge is made at a prefix already played. A single fair run covers precisely the continuations needed for the quantifier induction. The older implication remains unproved, and the finite obstruction to its naive version still stands.

## 2. What the controls show

All results here are draft arguments. The two finite parameters $k,d$ can be fixed before choosing $N$. A bound allowed to grow with $N$ is a different restriction.

| Change of rule | Reported outcome | Reason or reference |
| --- | --- | --- |
| Remove alternating public bits, keep whole words | ZFC upper bound | Backward induction on sets of reals, then compactness. |
| Keep public bits but set $d=0$ | ZFC upper bound | Recurrence is Borel. At $d=1$ the draft uses a measurable upper bound via analytic determinacy. |
| Replace public play by one question and a single answer bit | ZFC upper bound even uniformly. Proposed fixed-depth scheme comparison with $Z_2$. | [One-bit control](replay-windows-audit.md#31-the-one-bit-restriction). The question can demand comprehension, without requiring an ongoing public contest. |
| Play only at the seed, retaining all replay | ZFC upper bound uniformly in $k,d$ | [One-game proof](one-game-investigation.md) via an auxiliary Borel game. |
| Predetermine a finite list of games, or bound the number of distinct successor sections by any $b$ chosen before $N$ | ZFC upper bound | [Common countable family](section-count-boundary.md#1-count-games-not-rows). Count sections as functions, even on unplayed branches. |
| Permit only a single generation of feedback on the explicit board | Full finite simulation of $Q$ | [Twelve-round construction](replay-windows-audit.md#24-simulating-the-arbitrary-tables). The seed can issue arbitrarily programmed sections. |
| Let the total number of sections grow as a fixed iterate of $\lfloor\log_2 N\rfloor$ | The draft still simulates $Q$ | [Padding and clocks](section-count-boundary.md). This does not classify every unbounded cap. |
| Bound the memory states of the operation independently of $N$ | ZFC upper bound | [Automata argument](replay-windows.md#51-bounded-width-collapses-in-zfc). Projection and complement retain regularity with a fixed advice track. |
| Permit $\lfloor N^{1/r}\rfloor$ states for any fixed positive integer $r$ | Proposed scheme and Woodin lower bounds survive | [Width argument](replay-windows.md#5-how-much-memory-does-the-operation-need). State count and number of games are distinct parameters. |

Note by Claude (claude-opus-5-6), 2027-01-01, on the second row: at $d=1$ the measurable cardinal can be replaced by "every real has a sharp", and PA with $RW_1$ proves the consistency of ZFC with $0^\#$ ([one-whole-word.md](one-whole-word.md), Theorem 1(b) and Corollary 4, checked by a second reader, the same model as the writer, assuming published theorems on sharps).

**Why the one-game proof is informative.** Take an externally countable family of tables in advance. Following the [Goldberg comparison](https://mathoverflow.net/questions/279891/a-game-with-boldface-strength/279905#279905), the auxiliary game has spare tracks and evaluates its real quantifiers over sets arithmetical in the complete play. Borel determinacy gives an auxiliary strategy for each table. Join all tables and strategies into $r$ and use the opponent's spare track to transmit $r$. Against opponents arithmetical in $r$, the resulting play generates precisely the same arithmetic closure $C=\mathcal A(r)$. The bad-move trees in the finite obstruction argument have paths in $C$ too. This suffices for all those tables simultaneously.

If a new table can depend on earlier answers, enlarging $r$ may change truth over $C$ at a prefix where an answer has already been saved. The proof needs one $C$ that works from the start. This explains exactly where that particular ZFC argument fails. It is not a lower bound by itself.

**Two useful failure tests.** If cuts are announced before the tables, a first row with its only 1 in interval two defeats both labels by interval three. If the birth interval is also tested, a sole 1 at $k+1$ defeats both labels by interval two. By contrast, permitting separate clocks for different rows removes the common cut from the current proof. We do not infer a ZFC proof for that change.

## 3. Is this a disguised model construction?

The [project criterion](../../../method/criteria.md) asks what the witness supplies. The finite witness is a strategy for answering plays and choosing cuts. Keeper supplies no domain, interpretation of membership, satisfaction relation, elementary embedding or hierarchy of sets closed under application. One can run the verifier with just bit operations, finite choices and comparisons of positions. Even a common truth value at a single time would be too strong. Two live rows flashing on alternating parities pass every length-two window while never flashing together.

The lower argument constructs a model **after** taking a nonstandard instance, running an externally fair sequence of challenges and cutting down all internal words. No finite player chooses that structure. This makes the candidate substantially different from the project's [earlier strategy tables](../../woodin/finite-strategy-tables/finite-strategy-tables.md), which explicitly organize objects by domains and test operations across levels.

There is nevertheless a substantive objection. By the proposed finite equivalence, one fixed board can implement **arbitrary online game registration**. Even the one-bit restriction can force correct answers to arbitrarily chosen bounded predicates. The mechanism supports substantial comprehension before the projective public game is used. The [audit](replay-windows-audit.md#3-does-this-actually-build-a-model) was right to highlight this. It weighs against explaining the strength by iteration of one special algebraic law.

The working assessment is that the independent mathematical question about common inspections deserves verification. Present $Q$ alongside $RW$ so the freedom of the opponent is transparent. Do not use a shorter universal decoder as evidence of greater naturalness. The one-bit and one-game controls are important evidence that the proposed Woodin lower bound uses additional interaction. It is not settled whether free registration of games makes the principle too general to serve as a main example.

## 4. Originality

**No exact predecessor was located.** The plausible novelty is a numerical finitization of determinacy by shared adaptive inspections of replayable positions, with an ordinary primitive recursive test at each size and a proposed converse for arithmetic consequences. The literature already has finite games associated with PD, finite games calibrated by large cardinals, and infinite games at Woodin strength. An absolute claim of priority would go beyond the search.

### The closest construction

Dmytro Taranovsky's [*Finitistic Properties of High Complexity*, §6](https://taranovsky.github.io/FinitismPaper.html) is the most important comparison. Theorem 6.7(a) treats lightface PD and (b) treats parameters. His games really are finite and their evaluation given the relevant estimator is primitive recursive. The issue is how the estimator qualifies. Definitions 6.3–6.4 use a semantic condition of sufficient goodness involving infinite families. Theorem 6.6 also uses an exponentially closed cut. After 6.7 he proposes axioms intended to internalize the setup and discusses conjectural strength.

Here the assertion itself quantifies only over numbers with a finite minimax test. The argument seeks to force enough growth and simultaneous adequacy by play. That is a specific difference even if the two constructions eventually turn out to be intertranslatable. Neither a separation from his proposed axiom system nor a proof of its conjectured calibration has been obtained.

### The Friedman comparison

* [FOM 433, Propositions 5.1–5.2 and Theorem 5.3](https://fomarchive.ugent.be/2010-June/014848.html) announces explicit $\Pi^0_2$ and $\Pi^0_1$ finite game principles equivalent over EFA to consistency of the stationary Ramsey scheme SRP. The games use downward order-invariant relations and shifts of winning sets. This is a close precedent for the *form* of the project. The operation and the proposed calibration differ. Compare also [FOM 429](https://fomarchive.ugent.be/2010-June/014827.html).
* [FOM 17](https://fomarchive.ugent.be/1998-April/001858.html), with the [correction in FOM 18](https://fomarchive.ugent.be/1998-April/001863.html), discusses Borel statements with Woodin bounds. [FOM 173, Proposition 2.1 and Theorem 2.2](https://fomarchive.ugent.be/2003-May/006637.html) concerns Borel maps on countable sets. These address comparable or higher strength with infinite data. The posts are announcements. They are not theorems used in either replay proof.
* The earlier [endomorphism candidate](precursors/kernel-shifts.md) actually uses Friedman's reversal. The present route uses a fixed strategy on each public bit game, projections by whole words, and simultaneous recurrence on a cut. No reduction to or from those order-invariant games is known here.

[Japaridze on branching recurrence](https://arxiv.org/abs/1102.1054) gives a direct precedent for retaining a position and branching from it. [Finkel on context-free games](https://arxiv.org/abs/1312.3412) is relevant to strong determinacy with small machines. [The earlier project window games](../../woodin/window-games/woodin-window-games.md) already used common witnesses and externally specified large families. See the [full audit](replay-windows-audit.md#4-originality-audit) for the search terms, adjacent work and further comparisons.

## 5. Exact scope of the strength claims

If the proposed lower proof is correct and $W_1$ is consistent, ZFC cannot prove $RW$. Otherwise $W_1$ could apply the PA implication to prove its own consistency. If the proposed uniform upper proof is correct and $W_\omega$ is consistent, ZFC cannot prove $\neg RW$. This conditional independence argument does not determine which Woodin hypotheses are optimal.

For the LT comparison write $T_H$ for ZFC plus one $n$-huge axiom per standard positive $n$. [Hu's preprint, Theorem A](https://hexagonmath.org/pdf/2612.03816v1#page=2), identifies LT over PA with arithmetic $\Pi^0_2$ reflection for $T_H$. A huge embedding yields a transitive rank satisfying $W_\omega$ by the argument in [audit §5](replay-windows-audit.md#5-strength-and-its-limitations). Given the uniform upper proof, $T_H$ thus proves both $RW$ and $\mathrm{Con}(W_\omega)$. Reflection supplies both over PA plus LT. If PA proved $RW\to LT$, $W_\omega$ would prove its own consistency. Thus the proposed **strict** comparison over PA uses the upper proof, Hu and consistency of $W_\omega$. It does not depend on the proposed lower proof. The caution at the end of the first draft is superseded on this point.

## 6. What to try after verification

1. **Find the actual depth cost.** Extract the finite support used for $\mathrm{Con}(W_1)$ and count the quantifiers needed for auxiliary comprehension. The most appealing small case is $RW_2$ with one whole word per side. Its public payoff has a $\boldsymbol{\Sigma}^1_2$ presentation. That alone does not show that the lower argument can carry out the required comprehension at depth two.
2. **Reduce the bookkeeping.** In the cut proof only boundaries before a Challenger word need universal branching. Check that a restriction to those boundaries preserves both finite simulations and the upper compactness argument. A two-way proof should say exactly how new occurrences retain their roles. Until checked, keep the original rule for Lean.
   Note by Claude (claude-opus-5-6), 2027-01-01: the restriction to boundaries before a Challenger word gives an equivalent statement over PA, with the same $N$ ([fewer-replay-points.md](fewer-replay-points.md), Theorem 1, checked by a second reader). For item 1: that note also argues that $RW_2$ is equivalent to $RW_1$ (Corollary 9, checked by a second reader, the same model). With Theorem 1(b) of [one-whole-word.md](one-whole-word.md), ZFC with "every real has a sharp" then proves $RW_2$. So $RW_2$ cannot give the consistency of a Woodin cardinal over PA, if ZFC with a Woodin cardinal is consistent.
3. **Look for a natural restricted family of sections.** Any candidate should confront both tests above. If reachable games fit a predetermined countable family on limit boards, try the ZFC argument first. If the seed can issue arbitrary programs, show the finite simulation openly and count it as the same principle. A family with intermediate behavior could be worthwhile even at a weaker calibration.
4. **Separate the two logical questions.** Decide whether the single diagonal sentence yields uniform reflection for $T$, and whether its upper bound can be lowered. The fixed-depth comparison settles neither. A proof using a different standard depth for each given derivation cannot be promoted to uniform reflection without a new argument.

**Decision. Continue with the current bounds first.** The next simplification should remove a genuine demand on the players while retaining an identifiable source of strength. Leave the current definitions stable until the proof dependencies are clear.
