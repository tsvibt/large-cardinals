> **Provenance.** Imported 2026-12-31. Source: branch cardinals/supercompactness, commit e8f03508d268, path jobs/2026-12-26-supercompactness/README.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped, two headings reworded. Not peer reviewed.

# Supercompactness and finite operations

Research summary · 26 December 2026 · [Project criteria](../../../method/criteria.md) · [Original questions](../../program/questions-by-cardinal/README.md#supercompact)

**The open problem is to make a finite operation force the reconciliation of choices made on overlapping samples.** We found exact infinite tests for supercompactness and several finite phenomena worth keeping. No finite statement here has both a demonstrated independence mechanism distinct from Friedman's and a demonstrated need for supercompactness.

Start with [matching histories](matching-histories.md) for the latest finite candidate, [crossing two maps](supercompact-lift-tables.md) for the simplest algebra, or [the comparison with Friedman](replay-friedman-comparison.md) for the most important reason to change direction. [Finite checks and run record](CHECKS.md) covers all ten programs.

These are mathematical drafts. Statements of bounds below summarize the arguments in the notes. The finite checks do not verify consistency proofs, infinite representation theorems or claims of priority. The decisions here supersede earlier recommendations inside the dated notes.

## What the cardinal supplies

Suppose $j:V\to M$ has critical point $\kappa$ and $j(\kappa)>\lambda$. The useful feature is that the **exact** set of points $j''\lambda$ belongs to $M$. It can be used as an input in the target. For $A\subseteq P_\kappa(\lambda)$ put
$$
A\in U \quad\Longleftrightarrow\quad j''\lambda\in j(A).
$$
This is a fine normal $\kappa$-complete ultrafilter. Every selector $f(s)\in s$ has $j(f)(j''\lambda)=j(\xi)$ for some old $\xi$. Thus the same actual choice occurs almost everywhere. An internal small cover of $j''\lambda$ can contain additional points, which breaks this argument.

This explains the phrase **unbounded widths** in [§7 of the lift tables](supercompact-lift-tables.md). In the two-stage construction $\theta=j_1(\kappa)$. The second target contains the whole indicated restriction of $j_2$, so it can read off $j_2''\lambda$ whenever $\kappa\le\lambda\le\theta<j_2(\kappa)$. Having such realizations for unbounded $\theta$ at the same $\kappa$ gives the measures for every $\lambda$. This is an infinitary converse. Even two stages suffice. Increasing the length of a finite word gives no such arbitrary width.

## Where the finite experiments led

| Read in this order | What survived | Decision |
|---|---|---|
| [1. Pair agreement](supercompact-pair-agreement.md) | Each player choosing from their own small bag gives strong compactness at the infinite level. Allowing tokens from any participant's bag gives supercompactness. With singleton bags the cutoff only ensures some supercompact at or below it. | Keep the infinite benchmark. Exact finite versions have counterexamples, while loose agreement has a PA proof. |
| [2. Lift tables](supercompact-lift-tables.md) | Crossing a restriction and a graph copy acts on words. A one-letter permutation determines the eventual period. Two-letter tests determine the delay. | Retain the crossing operation. Length alone cannot produce unbounded periods at fixed alphabet. |
| [3. Copy trees](supercompact-copy-trees.md) | At one fixed point, nested copies act like a finite rooted tree. A second history can supply the test point. The common-source realization in §5 is a relative consistency argument using forcing. | Stop with one fixed point. The two-history problem with fixed copiers in §6 remains open here. |
| [4. Moving points](supercompact-moving-points.md) and [5. Width](mp-width.md) | A move acts on moves and points. The stronger construction still permits a proof from finite orders of subtlety, even with distinct paths and new tested starts in gaps. | The width note replaces the original upper bound. The lower argument uses the auxiliary recursive score. |
| [6. Arithmetic shifts](arithmetic-shifts.md) | A single product on arrows gives Path and Shift. The draft identifies both over PA with $1$-consistency of PA. Fixed primitive recursive operations have a general upper bound for this form of shift. | Keep the arithmetic example. ZFC already proves it and the simultaneous version considered there. |
| [7. Two jumps](two-jumps.md) and [8. Replay and restrictions](replay-and-restrictions.md) | A skipped argument can return an old table. Requiring the image to contain restrictions changes the proposed strength dramatically. | Archive as model-fragment case studies. Their increasing rounds already support a rich calculus of predicates and witnesses. |
| [9. Stabilized replay](replay-after-stabilization.md) and [10. Friedman comparison](replay-friedman-comparison.md) | The underlying finite transformation monoid is elementary. Every prescribed number of powers has a ZFC argument. Stabilization lets the operators run a decreasing recursion. | The comparison compiles the operators into a single Friedman-style rule. The stronger shift conclusion is still a separate question. |
| [11. Matching histories](matching-histories.md) | Following partners in both directions gives a finite history on any well-order. Competition can force large gaps. A different fixed preference rule represents every choice function already at finite sizes. | Keep as a secondary finite problem. The upper proof uses only finite orders of subtlety. No lower bound against ZFC for this finite assertion is known here. |

### Three small examples

**Crossing.** Simultaneously replace all $i$ by $i+1$ and each $i+1$ after the last old $i$ by $i$. If there was no $i$, replace all $i+1$ by $i$. Thus $21212$ becomes $22221$ for $i=1$. A program $P$ of such steps permutes single letters. If this permutation has order $q$, the draft proves $P^{2q}=P^q$ and exact eventual period $q$ on every positive word length. This rules out the direct analogue of Laver period growth for this family.

**A score-free path.** Put $x\star y=2^x+y$ for $y\le x$ and $x\star y=y\bmod x$ otherwise, with $y\bmod0=y$. Multiply arrows coordinatewise. Can a chain of $n$ increasing arrows generate no backward arrow in $n$ rounds of arbitrary products? The chain $1\to2\to3$ produces $1\to0$ in two rounds. The chain $2\to4\to8$ survives. The quantifier over $n$ matters for the arithmetic calibration.

**A history.** At each date $h$, mixed words $gh,hg$ with $g<h$ compete, in increasing $g$ and then lexicographic order, for earlier doubles $jj$ in increasing $j$. With marks $0,2,4$ take their full two-letter cube and add $11,33$. At date 2 the words $02,20$ win $00,11$. At date 4 the words $04,40,24,42$ win $00,11,22,33$. The two-mark histories repeat. The sharp minimum is five letters. For the corresponding $k$-letter rule it is $1+(2^k-2)(n-1)$ for $k\ge2$, $n\ge3$. Any full board fails for three marks. This sharp bound applies to that particular rule.

## Which implications were actually argued?

Let $S$ be the single assertion that for every positive integer $j$ there is a $j$-subtle cardinal. Let $T$ be ZFC with a separate existence axiom for each standard $j$. The following arrows are proposed over ZFC unless marked otherwise.

| Principle | Upper and lower arguments | Limitation |
|---|---|---|
| Moving points | $S\Rightarrow\mathrm{MP}^+\Rightarrow\mathrm{MP}\Rightarrow\mathrm{Con}(T)$ | The last step uses [Friedman's finite functions](https://arxiv.org/pdf/math/9811187), especially Lemma 5.3. |
| Two jumps | One measurable $\Rightarrow\mathsf{TwoJumps}\Rightarrow\mathrm{Con}(\mathsf{ZFC})$ | The [incomplete precursor](archive/two-jumps-precursor.md) used a different hypothesis. Its lower argument stops at a missing comparison. |
| Replay | ZFC proves plain replay. One measurable implies closed replay. The proposed lower bound for closed replay is consistency of ZFC with a super Ramsey cardinal. | The stronger lower argument in §8 needs particular scrutiny. A super Ramsey cardinal and a supercompact cardinal are different hypotheses. |
| Stabilized replay $R$ | $S\Rightarrow R\Rightarrow\mathrm{Con}(T)$ | The proposed equivalence is with a single rule **with a replay conclusion**. Equivalence to Friedman's original regressive regularity conclusion remains unresolved here. |
| Matching histories | $S$ implies matching histories. Dropping literal fixation of earlier letters yields a ZFC proof. | A lower bound for thinning arbitrary preselected infinite outcomes does not transfer to a finite statement allowing the outcomes to be chosen. |

In particular, the moving-point and stabilized-replay bounds do not give an equivalence with $\mathrm{Con}(T)$. The consistency lower bounds do not assert the existence of the indicated cardinals in the ambient universe. No argument here establishes an equivalence to arithmetic soundness for supercompactness or a formal strict comparison with LT over PA.

## What changed after each apparent success?

**The two-copy gap.** A row with ordinal name $z$ can have different values in two tables. The first draft needed the target to see the old row before the image of its first occurrence. Revised Two Jumps explicitly stores the old copy and gives a separate replay row $r=s[L][k]$ with $r[f][x]\simeq f[x]$ on old inputs. The added comparison is substantial. The eventual ability to express bounded quantification and collect restrictions is exactly why this route fails the project's model-fragment test.

**Friedman's mechanism.** In the stabilized algebra, an answer at a word depends on finitely many strictly lower words. Taking minima over all small supports and encoding the finite list of rules with markers leaves the same decreasing recursion used in the finite-functions argument. A large transformation monoid does not by itself explain the lower bound. The remaining difference is transporting the entire answer graph along prefix shifts. The compilation increases arity and does not settle width two.

**The latest obstruction.** In the matching example of §5, a principal can insert itself at any of $m$ positions by displacing earlier occupants along an initial segment. With $m$ independent principals the stable outcomes encode exactly $m^m$ functions. At the infinite level, normality reconciles independently assigned outcomes on overlapping small samples. On a finite full board, always choosing the first position makes repeated histories easy. Always choosing the last defeats every triple. Two extra early places per market without their usual applicants can force the easy outcome even when the choice is adversarial. This explains why merely counting local choices misses the issue.

## Open next steps

**First unresolved finite question.** Can ZFC prove the pinned matching-history assertion of [§1](matching-histories.md) by choosing the board and outcomes together? Start with common priorities on each side, so matching consists of zipping ordered lists. Simple first-order thinning already misses the ordinal comparison $x\cdot2<h$ in §4. A proof with wider spacing would be a useful negative result. The lower argument of §6 only obstructs a proof that works for every infinite assignment.

**For supercompactness itself**, seek an operation on overlapping samples that forces earlier decisions to constrain later choices. Test first whether a fixed default or a few unused places can absorb every conflict. Supplying an arbitrary table of desired decisions revives the functional-list characterization. Adding universal application or rounds of closure revives the model-fragment problem. Check the [criteria](../../../method/criteria.md) before pursuing either change.

**Decision — redirect.** Preserve the finite operations, exact infinite comparisons and failed reductions as benchmarks. The program still needs a finite reason that reconciliation is compulsory.
