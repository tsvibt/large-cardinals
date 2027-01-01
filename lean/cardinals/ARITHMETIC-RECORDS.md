> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/ARITHMETIC-RECORDS.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut. Not peer reviewed.

# An arithmetic formula record from F

Given a model of PA satisfying F, a binary arithmetically definable predicate $R$, a height $h\ge 6$ and a number $n$, [in_model](Cardinals/Triples/ArithModel.lean) constructs a trial, a column $T$ and one positive, fully qualified label $a$. All numbers through $n$ have fully qualified bottom representatives there. The height and numerical support may be nonstandard. There is no assumption of a table, a header, a saved past, or a label in the conclusion's domain.

On **all valid pairs** the positive reading is exactly

$$
\operatorname{bottom}(u)\land\operatorname{bottom}(v)\land R(\operatorname{value}(u),\operatorname{value}(v)).
$$

The negative reading is its complement. On two bottom representatives [evaluate](Cardinals/Triples/ArithInstance.lean) reduces this to $R(m,n)$ and $\neg R(m,n)$. In [equality](Cardinals/Triples/ArithModel.lean) the same label has a positive reading at $(0,0)$ and a negative reading at $(0,1)$. Lean also rules out the opposite sign on each query. The predicate here is numerical equality.

[Realized](Cardinals/Triples/ArithInstance.lean) includes both strict inequalities above the base, for the top and the boundary, as well as full qualification. [Exact](Cardinals/Triples/ArithQuery.lean) gives both direct readings and the equivalences of the two rank-three rejections with those of the primitive signs. The same four equivalences hold on every valid pair at every permitted image whose column reaches index two. These image statements assert agreement of tests. Qualification of the original label is a separate conclusion.

## How the proof works

1. [Choose a header](Cardinals/Triples/ArithCut.lean) consisting of a boundary and a six-point column. Require the boundary strictly above the base and below the column, and the last point below the observation time. Moving these data only determines quotient levels. Choose the [least code](Cardinals/Triples/ArithLeast.lean) among the tied representatives. The [movement laws](Cardinals/Triples/ArithMotion.lean) turn agreement on levels into literal equality of headers, as required for composition of the index maps.
2. [Write the observations](Cardinals/Triples/ArithTable.lean). Tags 4, 5 and 6 hold the boundary, origin and clipped column. For every pair of carrier coordinates and valid arguments strictly below the boundary, write tag 2 or 3 according to the displayed predicate. [Finite separation](Cardinals/Triples/ArithObservations.lean) uses the label enumeration as a bound. The code of the column is a set of pairs. [LabelPool](Cardinals/Triples/LabelPool.lean) now reserves an explicit bound for that code even at the first stage. This enlarges the internal search bound. The finite problem F and the screening rules are unchanged.
3. [Outside the boundary](Cardinals/Triples/ArithTruth.lean) the default negative answer is correct, since the boundary is strictly above every bottom argument. The predicate survives transport because actions preserve bottom status and numerical values. [Inclusion](Cardinals/Triples/ArithOrder.lean) preserves the top and the numerical field. Fixing below the origin fixes the boundary level, which gives rollback. These proofs discharge [all the field conditions](Cardinals/Triples/ArithFields.lean) and yield the arithmetically defined index in the screened domain.
4. [Exclude both conflicts](Cardinals/Triples/ArithExact.lean). The direct tests are complementary. A simultaneous rejection would exclude both direct answers at the current pair. Thus the first conflict cannot occur, and one edge after eligibility suffices to [write the second qualification bit](Cardinals/Triples/ArithBits.lean).
5. [Supply actual columns](Cardinals/Triples/ArithSeed.lean). From [seed_in_model](Cardinals/Triples/InternalSeeds.lean) take a path $X\to A\to S\to T$ above the base. The first point of $X$ gives the boundary. Clip $A$ at index 5 and normalize. The last two edges give eligibility at $S$ and $T$ and the bit transfer. Numerical support at $S$ persists to $T$.

## Relation to the compiler

[with_program](Cardinals/Triples/ArithProgram.lean) chooses a height large enough for a given internal syntax bound before asking F for the trial. The same trial then carries both the record and a compiled bank with the arithmetic and predecessor primitives. The scheduling argument adapts [compile_domains](Cardinals/Triples/TupleTrial.lean) by moving the trial parameters inside the uniform height bound.

[Trial.literal and Trial.negative_literal](Cardinals/Triples/ArithLiteral.lean) relate the compiler's output bits 11 and 12 on accepted assignments to the record on the two extracted arguments. The relation-zero literal uses the positive and negative rows in that order. Its negation reverses the order.

## Scope

This realizes the supplied arithmetic primitive of the auxiliary language. The predicate is given by an arithmetic definition in the model. There is no use of a truth predicate for arbitrary arithmetic syntax. Even when a bank compiles larger formulas, its presence alone gives no record for those formulas. For a quantified formula the two direct tests can have gaps. The [saved-parameter construction](SAVED-RECORDS.md) implements the longer calculation and gives a two-sided quantified example with one record per parameter. The [common array](PRIOR.md) extends the construction to arbitrary in-range formulas of both primitives, with conditional answers when there are gaps. The [remaining reflection argument](ONE-PAIR.md) is open.

## Checking

After project setup run `bash check-arithmetic.sh --replay` in this directory. [ArithmeticAudit.lean](ArithmeticAudit.lean) checks project dependencies against `propext`, `Classical.choice` and `Quot.sound`. The declarations above are in `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord`.

The source reports one build run on the proof revision. All 20 new modules passed replay. The full project build and examples passed. The focused audit covered 5,371 declarations and the project audit covered 10,228.
