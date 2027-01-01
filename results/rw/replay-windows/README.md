> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 11 links remapped, 1 file name updated; working-process remarks restated or cut. Not peer reviewed.

# Replay Windows

27 December 2026 · [Proof guide for Lean](lean-handoff.md) · [Assessment and prior art](research-status.md) · [Earlier experiments](precursors/README.md) · [Project criteria](../../../method/criteria.md)

**Can you predict which outputs will keep flashing when your opponent can replay earlier decisions and you must inspect every output on the same schedule?**

The candidate is a single numerical sentence $RW$. The [new Lean upper bound](../../../lean/replay-windows/steel/README.md) assumes infinitely many Woodin cardinals in Mathlib’s universe of sets and proves $RW$ for ordinary natural numbers. The proposed lower bound is consistency of ZFC with one Woodin. [Lean results and verification instructions](../../../lean/replay-windows/README.md) are in this repository. Lean proves the implication from projective determinacy and both finite simulations. It also derives [external consistency and arithmetic reflection](../../../lean/replay-windows/README.md#the-deductive-system) for an explicit two-sorted calculus from $RW$. The [horizon bound](../../../lean/replay-windows/README.md#how-large-must-a-winning-horizon-be) applies to individual successful tests even without assuming $RW$. The [direct feedback proof](../../../lean/replay-windows/README.md#direct-feedback-in-pa) gives finite derivations in [ordinary PA](../../../lean/replay-windows/README.md#ordinary-pa) from one closed arithmetic sentence for the game below. Its verifier agrees with the original feedback game at the same standard budgets and horizons $N\ge k$. One win at a nonstandard budget yields a [cut for each standard fragment](../../../lean/replay-windows/README.md#what-happens-to-a-nonstandard-counterexample). Even cofinally many wins suffice to transfer each arithmetic $\Pi^0_2$ theorem of the source calculus. The [one-Woodin lower bound](../../../lean/replay-windows/ONE-WOODIN.md) is now checked in Lean conditional on the Koellner–Woodin coded-model input. In PA the conclusion excludes refutations of a fixed first-order presentation of ZFC with one Woodin, using embeddings on rank segments. The proof handles nonstandard formula and proof codes. The same input yields an external countable model from $RW$. If the supporting source fragment has depth $d$, then depth $\max(d,50)$ suffices for the PA implication. The guide separates the formal proof from the paper comparison with class embeddings. The upstream proof of projective determinacy is now a checked dependency. The [internal derivation](../../../lean/replay-windows/steel/README.md#what-remains-for-target-u) in the table below is still open. The rest of this page was written before that Lean work.

## The finite question

Fix $k\ge1$, $N>k$ and $d\ge0$. All words have $N$ bits numbered from 1. A board is any function

$$
 F(s,x,y,z_1,\ldots,z_d)\in\{0,1\}^N
$$

of $d+3$ words. Equal input prefixes on all tracks through time $t$ must give equal output prefixes through $t$. The board is public and fixed throughout the contest.

A play from a start $s$ has two parts. A and B write $x,y$ in the order $x_1,y_1,\ldots,x_N,y_N$. They then alternate writing the $d$ words $z_1,\ldots,z_d$, **one whole word per move**, starting again with A. All earlier moves are visible. Only $F$ has the prefix restriction.

The contest is between Keeper and Challenger. Whenever a start is created, Keeper publicly chooses A or B and a strategy for that side's bit moves. The choices are permanent for that occurrence. Equal words may have different occurrences. Begin with the sole start $0^N$, make its designation, and put $t_0=k$.

In round $j=1,\ldots,k$ do the following.

1. **Play or resume.** Challenger picks any start and any bit play compatible with its strategy. Keeper plays the designated side on the whole-word moves, Challenger the other. Alternatively Challenger can resume any earlier play just before any whole-word move, retaining the same occurrence, roles, bit play and preceding words. Finish that play. All earlier prefixes stay available, including those reached on replays.
2. **Record.** Append the output of $F$ as a row. Mark it live if the start's side was A and quiet if B. Make the output a new start and designate it independently.
3. **Inspect.** Keeper chooses $t_{j-1}<t_j\le N$. In $(t_{j-1},t_j]$ every row born **before** round $j$ must contain a 1 if live and no 1 if quiet.

Keeper wins by completing the rounds. There is no obligation to repeat a word choice that lies after the point of resumption. A newborn row skips exactly its birth inspection. The seed is never scored.

Write $R(d,k,N)$ when Keeper can win on **every** such board, with a strategy allowed to depend on the board. The target sets $d=k$.

$$
 \boxed{RW\equiv\forall k\ge1\ \exists N>k\ R(k,k,N).}
$$

Finite backward induction makes the test primitive recursive. The separate fixed-depth sentence $RW_d$ uses $R(d,k,N)$. Padding unused tail moves and taking fewer rounds gives $RW\leftrightarrow\forall d\,RW_d$ over the naturals. The proposed PA comparison for numerical encodings is a separate claim. A *scheme* with one axiom for each standard numeral $d$ is a different theory.

**Example.** At $k=3,N=6,d=1$ let every bit of the output be $(1-s_1)[x_1=(z_1)_1]$. At a start beginning with zero choose A, use any fixed A bit strategy and copy $x_1$ in the first bit of $z_1$. The output is all ones. At a start beginning with one choose B, since every output there is zero. Use cuts $4,5,6$. The first row is live while its designation as a start is B. The same example works on the diagonal by ignoring $z_2,z_3$.

## An equivalent way to state the problem

Remove $s$ and the seed. At the start of **each** round Challenger registers an arbitrary causal table $P(x,y,z_1,\ldots,z_d)$ after seeing the history. Keeper immediately designates it as above. Play on any registration, including the new one, or resume a saved play. Score the resulting row as before and stop using it as an input. Call the fixed-depth and diagonal questions $Q_d$ and $Q$.

This formulation is shorter and has the most direct proofs. [The finite simulations](replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys) propose equivalence over PA at each fixed depth and on the diagonal. A third presentation $U$ uses one explicit board at each size and only starts issued by the seed. Even one generation can encode the new tables. Allowing **only the seed** to be played gives a different result, provable in ZFC by the [one-game argument](one-game-investigation.md).

## Claims to check

Let $W_1$ be ZFC with a Woodin cardinal, $W_\omega$ ZFC with infinitely many Woodins in one axiom, and $T$ full two-sorted second-order arithmetic with boldface projective determinacy as a formula scheme.

| Proposed conclusion | What the argument uses |
| --- | --- |
| $W_\omega\vdash RW$ | Projective determinacy for the infinite bit game, then compactness of possible finite obstructions. |
| $\mathrm{PA}+RW\vdash\mathrm{Con}(W_1)$ | Recover games on one exponentially closed cut, transfer a finite proof in $T$, and use Koellner–Woodin. Some fixed standard depth suffices on this argument. No numerical depth has been extracted. |
| $\mathrm{Th}_{\Pi^0_2}(\mathrm{PA}+\{RW_d:d\in\mathbb N\})=\mathrm{Th}_{\Pi^0_2}(T)$ | Two directions for the **scheme**. This does not give the matching upper inclusion for the diagonal sentence. |
| $\mathrm{PA}\vdash LT\to RW$ and, if $W_\omega$ is consistent, $\mathrm{PA}\nvdash RW\to LT$ | The uniform upper proof and Hu's reflection theorem suffice for this comparison. See the [LT correction](replay-windows-audit.md#5-strength-and-its-limitations). |

These are different proof obligations. In particular the lower bound is a consistency statement. It does not assert the existence of a Woodin cardinal from arithmetic. See [the proof guide](lean-handoff.md) for the exact external inputs and the distinction between a Lean theorem about the standard naturals and a derivation in a formal theory.

## Reading order

| Document | Use |
| --- | --- |
| [Numerical finitization](numerical-finitization.md) | Cleanest proofs for $Q$. Four-round growth lemma, compactness, common cut, and recovery of arbitrary finite lists of payoffs. |
| [Original draft](replay-windows.md) | Direct proofs for $RW$, the explicit operation, and bounds on memory states. |
| [Criteria audit](replay-windows-audit.md) | Twelve-round simulation, one-bit control, prior art and LT. Its one-game question has since been resolved. |
| [One public game](one-game-investigation.md) and [feedback boundary](section-count-boundary.md) | The ZFC argument for a common countable family and the counterpoint for a horizon-dependent cap. |
| [Research assessment](research-status.md) | Why this could be new, the model-construction objection, simplifications and unresolved claims. |
| [Precursor archive](precursors/README.md) | Nine earlier drafts and their checkers, including failed routes and the unresolved diagonal tree problem. |

## Reproduce the finite checks

Use Python 3.10 or later with assertions enabled from this directory.

```sh
python3 check-replay-windows.py
python3 check-section-count-boundary.py
for f in precursors/check-*.py; do python3 "$f" || exit 1; done
```

The two main scripts test small minimax examples, address and clock calculations, finite-state implementations, and bounds on distinct successor games. The precursor checkers test their own constructions. Passing these tests does not settle the quantified statements.

**Decision. Continue with verification.** The bounds are to be verified for $RW$ and $Q$ as stated. Simpler variants come later, and a somewhat weaker principle would be acceptable. The main objection to the present form is that Challenger can bring in any game at all, which is close to what the [project criteria](../../../method/criteria.md) exclude.
