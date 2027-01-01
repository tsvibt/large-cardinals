> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/lean-handoff.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped; working-process remarks restated or cut, one dated note added. Not peer reviewed.

# Formalizing the Replay Windows bounds

27 December 2026 · [Exact finite rules](README.md#the-finite-question) · [Mathematical proof for the registration game](numerical-finitization.md) · [Finite translations](replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys)

**First target.** Prove the finite four-round lemma in the registration game $Q$. It tests the timing of commitments, fresh registrations, common inspections and permanent strategies without requiring descriptive set theory. In parallel with that mathematical development, specify how a finite strategy tree is coded in arithmetic. The lower proof will run the tree inside a possibly nonstandard model. Standard-input tests alone cannot justify this step.

> **Note added at import (Claude, claude-opus-5-6, 2026-12-31).** This roadmap was written before the Lean work. See the [Lean guide](../../../lean/replay-windows/README.md) for what has been checked since.

This is a roadmap for a Lean formalization. The statements below are proposed interfaces and proof obligations. At the time of writing none of the Replay Windows bounds was reported as kernel-checked.

## 1. The exact targets

Use the arithmetic language of PA with a fixed proof calculus and effective axiom predicates. Let $W_1=\mathrm{ZFC}+$ “there is a Woodin cardinal” and $W_\omega=\mathrm{ZFC}+$ “there are infinitely many Woodin cardinals”, with the latter expressed **inside** set theory. Let $T$ be the two-sorted first-order presentation of full second-order arithmetic $Z_2$ plus determinacy of bit games for each formula with number and set parameters. Use the comprehension and induction schemes, extensionality and usual arithmetic. The set sort can be a proper subcollection of the subsets of the number sort.

| Goal | Desired conclusion | Main dependencies |
| --- | --- | --- |
| F | For every standard $d$, PA proves $Q_d\leftrightarrow RW_d$. PA also proves $Q\leftrightarrow RW$. | Explicit bounded simulations. |
| U | $W_\omega\vdash RW$ under the interpretation on $\omega$. | Formal upper argument for variable finite depth plus Martin–Steel. |
| U-fixed | For each standard $d$, $T\vdash Q_d$. | One fixed formula for the payoff, finite history coding, induction and weak König's lemma. |
| L | Given $T\vdash\theta$ with $\theta$ arithmetic $\Pi^0_2$, there is a standard $d$ with $\mathrm{PA}+Q_d\vdash\theta$. | Finite proof support, a countable nonstandard countermodel, a fair history and a cut. |
| W | $\mathrm{PA}\vdash RW\to\mathrm{Con}(W_1)$. | L applied to a particular theorem of $T$, the finite reductions, and Koellner–Woodin. |

U-fixed and L give equality of $\Pi^0_2$ consequences for the fixed-depth scheme. For U-fixed use also the ordinary inclusion of PA in $T$. L is an **external** implication concerning proofs, one specified standard proof at a time. It supplies no internally quantified proof transformation for nonstandard proof codes. The diagonal sentence entails every fixed standard instance, so L passes down to the diagonal without a converse reflection theorem.

For W one can keep the outside result as the explicit premise $T\vdash\mathrm{Con}(W_1)$ until the proof has been imported or built. An external theorem saying that consistency of $T$ implies consistency of $W_1$ would be insufficient. A conditional formalization should display precisely which premise remains.

### Existing foundation

The [Lean foundations snapshot](../../../lean/cardinals/README.md) provides relevant distinctions.

* [Finite.lean](../../../lean/cardinals/Cardinals/Finite.lean) handles numerical problems and primitive recursive witness predicates. [Arithmetic.lean](../../../lean/cardinals/Cardinals/Arithmetic.lean) distinguishes the sentence from the predicate on standard inputs.
* [Peano.lean](../../../lean/cardinals/Cardinals/Peano.lean) supplies `Omega.transfer` from PA to ZFC. The nonstandard-model direction needs additional work. An appeal to standard $\omega$ would lose the counterexample in L.
* [Schemes.lean](../../../lean/cardinals/Cardinals/Schemes.lean) and [Bounds.lean](../../../lean/cardinals/Cardinals/Bounds.lean) illustrate finite support and the distinction between a proof of a uniform sentence and individual proofs. The payoff schemes here need their own syntax or interpretation.

In particular, proving a semantic implication between Lean propositions about $\mathbb N$ does not supply F, U or W. Nor does an external consistency field give the arithmetic formula $\mathrm{Con}(W_1)$. Track proof codes and the agreement of the chosen presentations inside the relevant theories.

## 2. Finite data and the first lemmas

One representation uses a list of permanent registrations and a list of completed rows. For a row store the registration index, public play, tail vector and output. A resume move is a pair consisting of a row index and the next tail index. This retains every actual prefix automatically. Recompute the role and the label from the registration used. For $RW$ also keep the new start's **separate** registration. Equality of words must never identify occurrences.

A causal table is a bit at each nonempty prefix of a vector of columns. A bit policy for A sees $i-1$ completed pairs at step $i$. A policy for B also sees $x_i$. One free opponent word determines a compatible play by recursion. This coordinate makes restriction to a shorter horizon commute with public play. A tail policy can depend on the entire contest so far. In particular the rule imposes no uniform continuation after returning to a saved boundary.

Define winning recursively at every phase, including an unfinished tail and a pending inspection. A failed test is absorbing. A Keeper node takes a disjunction over legal moves and a Challenger node a conjunction. Represent a cut by a legal value or use an explicit guard. Keeper loses when no larger cut fits. At $d=0$ the list of resumable boundaries is empty.

**Coding.** Bound the numbers of words, labels, policies and histories by primitive recursion. Build a table of minimax values or an explicit strategy tree with verification data. Include the arithmetic computation record in the existential witness if the verifier needs it. Prove internally in PA that a positive verification supplies a legal response on each reachable history and preserves a winning continuation. Conversely prove finite backward induction validates the chosen verification predicate. A PA model's internal table of policies need not contain all externally defined functions on its numbers.

Useful acceptance tests are as follows.

* Every success implies $N\ge 2k$. At $k=1$ the only inspection sees no rows. One can win at $N=2$ for every board.
* For $k=3,N=6$ a first row forced to have its only 1 at position 5 defeats both designations. The tested intervals are $\{5\},\{6\}$.
* The [two examples](replay-windows.md#two-small-boards) test independent labels and the distinction between seed-only play and feedback.
* Winning persists under enlargement of the horizon for a fixed extended table, or for the universal problem. Project Challenger data, extend Keeper data, and retain old cuts and registration indices. This is a statement about the same truncated history, including the phase.
* Reducing $d$ uses unused final words. Reducing $k$ uses the first rounds of a longer contest. Moving the initial cut left affects only the empty first test. Taking the larger parameter $\max(k,d)$ proves the diagonal equivalence with internal universal quantification.

### The clock lemma

In $Q$, at a winning position with current cut $m$ and at least four rounds left, Challenger can advance the cut to at least $2^m-1$ within two rounds. Register a table outputting zero up to $m$ and then

$$
 [x_{m+1}=[i\le t]],\qquad i=\operatorname{val}(y_1\ldots y_m).
$$

B cannot be designated. Two plays with the same first $m$ A bits and opposite next bits give complementary rows after $m$, both tested in round three of the block. For A, a zero answer at $i=0$ loses when inspected. If $i>0$ is the first zero, the responses at $i-1,i$ require each of the third and fourth intervals to contain $i-1$. They are disjoint. Thus A answers one on all the canonical inputs. The largest input forces the jump on the next inspection. The contradictory continuations may use four rounds while the realized jump uses only two. Register dummy tables as required. This proof uses no tail choices.

### Finite translation to the original rule

Follow [audit §2](replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys). For $Q\Rightarrow RW$ register successive sections of $F$. Compute the preceding virtual cut before the next registration. Keeper can reveal the new designation before announcing that cut since Challenger has no intervening choice. The final unused start can be designated arbitrarily.

For $RW\Rightarrow Q$, restrict to the explicit board $U$ from the audit. One seed play issues an arbitrary program on odd bits, with fixed even hits. At fixed depth use $K=\max(12k,d,8)$ physical rounds and $D=d$ physical tail moves. On the diagonal use $K=D=12k$. For each simulated round spend one round issuing the table, one playing it or an older registration, and ten on two five-round clock blocks. Save the cut $b_j$ after the play, **before** the jumps. They ensure every matching slot of length at most $b_j$ has been passed by the end of this block.

The two polarities use different intervals. For an older live row a hit in the first physical inspection of the next block has length greater than $b_j$ and no greater than the next recorded cut. For a quiet row all slots in that range occur after $b_j$ and by the end of the next block, where the row was tested throughout. A simple rescaling of the clock would miss this distinction. Prove the simulation constructively on finite strategies and separately justify the PA derivation. The direct [proof for the original board](replay-windows.md) is an alternative to this translation.

## 3. Upper bound through nested finite failures

For an infinite table $P$, let A's payoff in the public bit game be

$$
 \exists z_1\ \forall z_2\ \exists z_3\cdots\mathcal Q_d z_d\
 \forall m\ \exists t>m\ P(x,y,z_1,\ldots,z_d)_t=1 .
$$

For $d=0$ omit the word prefix. One can first assume determinacy for just this class, which is the game-theoretic input to the upper argument. Maintain truth of the residual formula in the designated polarity at **every** saved prefix. At Keeper's word moves the next quantifier in this polarity is existential. At Challenger's it is universal. At a cut, bound all flashes of the new and old quiet rows and include a fresh hit for each older live row. Quiet rows already on the record have no hits after the preceding cut.

The compactness argument needs a lemma for *partial* histories. Given infinite data at any phase and a horizon covering the existing cuts, evaluate failure of the truncated remaining game. Only finitely many input bits are consulted, and failure decreases as the horizon grows. Call a history bad if it fails at all admissible horizons.

1. At a bad Keeper node, every fixed legal extension is bad. For a cut consider only horizons covering that integer.
2. At a bad Challenger node, for each horizon some choice gives failure. The sets of infinite choices doing so are nested, nonempty and clopen. A choice is a finite menu item and possibly an infinite word or a tree labeling. Every legal finite choice extends. The free-word presentation of public plays deals with the compatibility constraint. Compactness supplies a single bad extension.
3. If the root were bad one could retain badness and the residual invariant to the end. A successful completed history has a horizon covering all cuts and cannot be bad.

This never requires a continuous choice of winning whole words. For U-fixed, a history of internally finite length is coded by columns of one real. At fixed standard $d$ there are finitely many residual formulas. Induct in $T$ on the **existence of a coded history** with the invariant, uniformly in $k$. Avoid a function choosing a strategy for every real table. For U one instead works in set theory and constructs the projected sets uniformly by finite recursion. A proof for each standard depth alone would not give U.

The external input for U is [Martin, *Determinacy of Infinitely Long Games*, chapter 8, p. 420](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=420), presenting the Martin–Steel result. The public game tree here is countable. Verify the projective coding with parameters and the passage from the cited theorem to the uniform assertion on the internal naturals.

## 4. Lower bound by finite proof support

Here is a way to organize [the cut proof](numerical-finitization.md#4-from-finite-inspections-back-to-projective-games) around **one given derivation**. It avoids a final compactness application assembling a model of all of $T$.

**Choose the finite fragment first.** Write the arithmetic conclusion as $\theta=\forall a\,\exists b\,D(a,b)$ with $D$ bounded. Include proof-checking records in $b$ if needed. From a finite $T$ proof take the finite set of axioms used. Add the comprehension instances needed for induction and the auxiliary payoffs below. Compile this finite list to some standard depth $d$ before choosing a countermodel. Parameters are still universally allowed.

**Preserve the bad input.** If PA plus $Q_d$ does not prove $\theta$, use first-order completeness and compactness to get a countable model $M$ of PA plus $Q_d$ with $a$ witnessing $\forall b\,\neg D(a,b)$ and $k>a$ larger than every standard numeral. Every finite collection of demands on $k$ is satisfiable in the starting countermodel. Take an internal $N$ and winning strategy from $Q_d$ at $k$. Both $a$ and $k$ can be nonstandard. Preserving just standard inputs would invalidate the argument.

**Run one external history.** Enumerate the internal tables and words. Fulfil the following obligations in a fair sequence.

* Every internal causal table gets registered.
* At every registration run every internal opponent word through its permanent bit strategy.
* At every saved Challenger tail move replay each internal word at that exact prefix.

One implementation enumerates requests by a tuple of natural indices for birth round, kind, boundary and word, revisiting each tuple infinitely often. Service it when defined, otherwise make a dummy move. Complete pending plays with arbitrary legal Challenger words. Insert two jump rounds after each service and include the resulting records in all future obligations. Every standard finite segment is internal with a winning continuation. The whole fair history need not be coded in $M$.

**Take one common cut.** If $t_j$ are the cuts of this run put $I=\{u\in M:\exists j\in\mathbb N\ (u\le t_j)\}$, with $j$ external. It contains $a,k$, is strictly below $N$ and has no greatest element. After any $u\in I$ a jump starting at $m\ge u$ gives $2^m-1$ or more, and a subsequent strict increase covers $2^u$. Derive closure under the required elementary coding operations. The same inspection sequence makes every live row unboundedly often 1 in $I$ and every quiet row eventually 0 there.

**Interpret the two sorts.** Take numbers in $I$ and sets given by restrictions of all internal $N$-bit words, with $u+1$ coding membership of $u$. Use extensional equality on restrictions. Prove bounded absoluteness with representatives, bounded comprehension, and set induction by first failure below a given counterexample. At any length in $I$, fixed-arity prefix addresses fit in $I$ by exponential closure. Hence strategies and table codes restrict, and internal simulations realize the corresponding plays. Prove agreement up to any specified internal index in $I$ by bounded minimization in $M$. External induction on standard positions would miss the other indices.

**Recover the tail.** Use backward induction on the standard number of remaining words for each actual prefix. At a Keeper move use the word actually sent. At a Challenger move every representative of every set was tried at that prefix. At the leaf use the common-cut polarity. This order prevents a witness picked before a universal challenge from changing with the challenge. No extensionality of Keeper's choices across unrelated occurrences is needed.

**Compile the finite list without assuming comprehension.** Expand set equality. Replace a number quantifier by a set quantifier using the least member with default zero. Singletons suffice for surjectivity. Put the set quantifiers in prenex form, padding with unused variables to alternate beginning existentially. Evaluate the remaining finite matrix on length-$t$ prefixes with defaults for unavailable bits. For each fixed tuple in the cut all finitely many probes stabilize by some time in $I$. The resulting causal table is constructed on representatives in $M$ without referring to $I$. Recurrence in the cut therefore expresses the desired payoff. The number of added quantifiers depends on syntax, independently of parameter values.

**Recover comprehension.** For a chosen formula $\psi(n)$, B announces $n$ by $0^n1$ and A must give its truth bit on the next turn. Stalling loses for B. To defeat any B policy, simulate against zeros. If it announces, switch the next bit to the correct one. Either continuation has an internal representative. Thus the determined side is A. Simulating its single permanent strategy against canonical announcements produces the comprehension set by internal finite calculation, with default bits outside the usable range. Apply set induction to the required comprehension instances.

The resulting two-sorted structure satisfies the finite support of the proof of $\theta$. Bounded absoluteness keeps $\forall b\,\neg D(a,b)$ true there. Soundness for this **one** proof gives the contradiction. This establishes the intended L implication if the preceding lemmas are verified. It does not produce a single cut satisfying all formulas at arbitrary depths.

## 5. External inputs and completion criteria

For W check [Koellner–Woodin, *Large Cardinals from Determinacy*, printed pp. 179 and 186, Theorem 7.10](https://bpb-us-e1.wpmucdn.com/websites.harvard.edu/dist/f/94/files/2022/07/LCFD.pdf#page=186). Their background is second-order arithmetic without AC. The hypothesis uses **boldface** $\boldsymbol{\Delta}^1_2$ determinacy. Match the game convention, parameter coding and the formal meaning of a coded model. Verify in $T$ that satisfaction for the coded model validates every coded $W_1$ axiom and supports soundness for internal finite proofs. This last step is what turns the model conclusion into $T\vdash\mathrm{Con}(W_1)$. The weaker external consistency comparisons nearby would leave a gap.

A convenient order of milestones is finite play and jump, restriction and padding, compactness conditional on payoff determinacy, the common-cut transfer for a supplied finite list, compilation and comprehension, and then the arithmetized derivations. The finite translation F can be developed independently. The direct $RW$ upper argument can skip it.

For each milestone record which theory is interpreted, which parameters are external, the exact theorem type and its axiom dependencies. Keep results depending on Martin–Steel, Koellner–Woodin or the internal soundness bridge visibly conditional until discharged. Hu's theorem is needed only for the separate LT comparison. A Lean verification of small instances, of a conditional game argument, or of a standard-model consistency implication should be labeled at precisely that level.
