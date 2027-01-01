> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/NUMERICAL-ORDER.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 link remapped, 1 remark on working copies cut. Not peer reviewed.

# What F supplies to the numerical part of reflection

The [current handoff](CHOICE-FREE.md) extends this construction to positive cells and shows that the weaker [one-column hypothesis](ONE-COLUMN.md) suffices for the numerical part.

**The numerical order is constructed. The lower bound remains open.** Work in any model $M$ of PA with $M\models F$. The new construction gives a discrete order $N$ of numerical names and an initial embedding of the order of $M$ into $N$, preserving zero and successor. It works even if the proof, the table and the requested initial segments are externally nonstandard. The construction of this order uses no set model.

For the exact [finite problem, four-mark example and failure of the marked-only test](TRIPLES.md#the-finite-question), see the main proof inventory.

| Claim | Status |
| --- | --- |
| $I\Sigma_1\vdash Q\to F$ | Checked in [Reduction](Cardinals/Triples/Reduction.lean) and [Statements](Cardinals/Triples/Statements.lean). |
| $\mathrm{ZFC}+H(2)\vdash F^\omega$ | Checked in [TwoHuge](Cardinals/Triples/TwoHuge.lean) for the project's order-two measure sentence and the translation into internal arithmetic. |
| $M\models\mathrm{PA}+F$ gives the order and simultaneous trials below | Checked in [RiseRealization](Cardinals/Triples/RiseRealization.lean) and [BottomOrderCut](Cardinals/Triples/BottomOrderCut.lean). |
| $\mathrm{PA}\vdash F\to\mathrm{rfn}$ | [Rise.lower](Cardinals/Triples/RiseReflection.lean) proves this **given** `Rise.Interprets`. Constructing that interpretation remains open. |

The [reflection sentence](REFLECTION.md) concerns arithmetic $\Sigma_1$ reflection for ZFC with, for every standard positive $r$, a proper class of inaccessibles positive for $\omega\cdot r$ iterations of the list operation. The lower implication would be uniform in internal proof codes. A proof for each standard code separately would leave a gap.

## One order and one history

Import `Cardinals.Triples.RiseReflection` and open `Cardinals.Triples.Selection.Bounded.Store`. The expression `Rise.numerical_order Q f n` takes a residual request program, a proof of F in the model, and a numerical reserve. It uses the concrete `pureNumbers` decoder. There is also a version `Rise.order` with extra trial instructions. Those instructions must be arithmetic, local in the numerical array and preserved by `Guard.Advance`. The declaration tag is zero and declarations use `Guard.both`. These are hypotheses on the chosen decoder.

1. [Guard](Cardinals/Triples/Guard.lean) and [GuardPair](Cardinals/Triples/GuardPair.lean) decode the current column, its two incoming copies and a future of the advertised length. Spending one edge keeps the pair and all numerical values, and makes $v+1$ present for **every** previously present $v$. [GuardRange](Cardinals/Triples/GuardRange.lean) iterates this by PA induction. For any internal $k$ fixed before realization, start with $k$ extra edges.
2. [RiseProgram](Cardinals/Triples/RiseProgram.lean) and [Rise](Cardinals/Triples/Rise.lean) force a declaration at slot zero in the first step. This says nothing about its value. Given a declaration at $i$, the request for a larger value can use slot $g$, where $g$ codes the old condition. Every old token is smaller than $g$. One extra edge permits writing $v(i)+1$ there without disturbing the old tokens. Fair selection gives a strictly larger name. The selected answer can have a bigger gap.
3. [NumericSyntax](Cardinals/Triples/NumericSyntax.lean) and [Numeric](Cardinals/Triples/Numeric.lean) decide both signs of equality, order, addition and multiplication on declared arguments. [BottomOrder](Cardinals/Triples/BottomOrder.lean) takes the quotient by supported equality. Bounded searches below larger names supply zero, successors and predecessors. Existence of a name for every sum or product has **not** been inferred from deciding the equations.
4. A [support](Cardinals/Triples/RowTrialFacts.lean) fixes an internally finite set of chosen tokens and two thresholds. Its assertion must hold on every sufficiently tall and long trial fitting those tokens. If a name has a supported bound in $M$, take its least such bound $m$ by PA minimization. Comparison with a name for $m$ forces equality, since a strict upper bound would lower $m$. Hence `Order.initial`. By `Order.dichotomy` a name with no supported source value exceeds each element of $M$ on a support that may depend on that element.

**Simultaneity.** In `Rise.simultaneous` choose $m$ first. A single array $A$ of slots works for all subsequent choices of a supported property, a slot bound $b$, height $h$, length $\ell$ and margin $k$. There is one paired one-column trial satisfying the property, reading $A[i]$ as $i$ for every $i<m$, matching every selected positive and negative test in the numerical diagram through $b$, and making $v(j)+k$ present for all declared $j\le b$. All five numerical parameters may be nonstandard. The theorem does not permit choosing $k$ as a function of that trial.

## From raw codes to names

[Tagged names](Cardinals/Triples/RiseNames.lean) use $\langle 0,i\rangle$ in the set language for numerical slot $i$. Positive codes can use $\langle 1,j\rangle$ even if every numerical slot is declared. The proof transports the original search packages and equation tests through this coding.

[Raw](Cardinals/Triples/RiseLabels.lean) takes a qualification predicate, cell order and placement, an arithmetic ternary test with the trial as an extra argument, and a check on the cells of supported readings. At a numerical argument the test sees the value on this trial. At positive arguments it sees a code. Intersecting supports gives interchangeability in each of the three argument positions. `Raw.cells` constructs the quotient and its bottom operations.

[Raw.domain_def](Cardinals/Triples/RiseDomain.lean) pulls the test for a coded serial row back through the surjection onto labels. [Raw.atomic_def](Cardinals/Triples/RiseAtoms.lean) does the same for coded bisimulation and membership. This proves definability in source arithmetic. It gives no external well-foundedness assertion. `Raw.naming` constructs the naming map. Under the row checks `Raw.identifies` proves it has exactly the expected numerical part.

## How to use the conditional results

**Arithmetic.** Fix the second argument $j$. Request one unary record of those bottom labels with a representative $i$ and some bottom $k$ for which both the compiled positive result formula on $(k,i,j)$ and the numerical equation token are selected. Use this request once for each operation and each $j$. The output $k$ is existential. [UnaryTokens](Cardinals/Triples/UnaryTokens.lean) spells out the tokens. [UnaryAgreement](Cardinals/Triples/UnaryAgreement.lean) and [BoundedGraphs](Cardinals/Triples/BoundedGraphs.lean) use induction inside the interpreted $\omega$, first for addition and then for multiplication. These requests avoid a separate record of pairs in $\omega\times\omega$. [Filters.downward](Cardinals/Triples/RiseLower.lean) then transfers each fixed unary $\Sigma_1$ predicate to $M$ under the stated presentation and reading hypotheses.

**Descent.** [RiseBlock](Cardinals/Triples/RiseBlock.lean) starts from a supported implication for a negative token. It can use a bounded part of the numerical diagram. At most $a+2$ edges may be spent entering a state with the outer limit command, retained data and the failure sign, where $a$ is the cost parameter. The block index is present by the numerical reserve and stays present along this prefix. `Entry.active` reconstructs the pair after the prefix. [Block.rules](Cardinals/Triples/LimitCommand.lean) supplies limit and restart from this state. The successor rule still has to respect cost $2a+5$, and the terminal case must rule out failure at zero. `Launch.start` uses height $\mathrm{base}+d$ and length $a+4$ for proof code $d$.

## First unresolved implication

[PhysicalCell](Cardinals/Triples/PhysicalCell.lean) and [PhysicalReserve](Cardinals/Triples/PhysicalReserve.lean) now supply eligible positive cells and preserve the marker tests across fresh writes and advances. Construct a qualified label with the required readings inside any one of these cells. [PhysicalSigns](Cardinals/Triples/PhysicalSigns.lean) specifies the checks for its signs.


Then supply `RowChecks`, the compiler and its reading laws for these names, the two unary arithmetic requests, separation and range records, the two-cutoff comparison, Choice for this route, and the entry and two transitions for negative blocks. All must use the **same** history. The existing [assignment](ASSIGNMENTS.md), [row](ROWS.md) and [bounded search](BOUNDED.md) proofs then apply. `Raw.atomic_def` alone does not select a token for each internal formula.

## Verification

The [combined check](TRIPLES.md#verification-and-decision) passed with `LEAN_NUM_THREADS=3 bash check.sh --replay`. The [build wrapper](reflection-lake.sh) retains the two proof-only changes to the pinned Foundation dependency.

## Project decision

**Continue.** The finite input stays the table and its marks. The two-copy argument uses left distributivity together with interval survival. The labels, trial instructions, supported tests and interpreted sets occur only in the proof. The [four-mark obstruction](TRIPLES.md#two-tests-worth-keeping) and the [elementary variant without interval survival](TRIPLES.md#verification-and-decision) remain the relevant tests for simplification. Hu's comparison argument is the nearest method in the project audit. No new claim of priority, independence from ZFC, or strict separation from LT is made. Recheck the [project criteria](../../method/criteria.md) before changing F.
