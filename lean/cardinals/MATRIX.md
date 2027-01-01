> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/MATRIX.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Evaluating signed tests on an F trial

**What this proves.** In every model of PA there is one arithmetically definable finite table for an internally finite list of test instructions. A locally typed list yields rank tests at every row, even for nonstandard lengths. The construction works on the [enumerated label sorts](LABELS.md) and their products. Given stored operands, the signed constructors can add their answers and both rejections to a common table without adding new primitive truth tables. A locally decoded directory of such rows suffices for the [two exclusions](SIGN-BOUNDS.md) used by selection.

**What remains.** The [syntax compiler](SYNTAX.md) now constructs the list and directory uniformly for internal formulas given primitive trial data. [Assignments](TUPLES.md) supply the fields given label-level tests, including the screened-domain predecessor relation. The remaining label and request checks are listed below. The PA implications from $F$ to arithmetic reflection for $Z$ or $ZF$ are still conditional on `Rise.Builds`.

## Relation to Hu

This is a new implementation in the project's Lean encoding. The reference is Boyang Hu's [Laver reflection formalization](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b).

| Argument in Hu | Use for F |
| --- | --- |
| [MatrixAppend](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixAppend.lean) stores the two answers at bounded addresses and extends the list. | One test per instruction. Table uniqueness proves that restriction to the old rows gives exactly the old computation. |
| [MatrixProduce](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixProduce.lean) bounds the address space and inducts through the internal codes. | Bound each row by the rank, carrier and assignment frame. Use arithmetic bounded collection and [stratified recursion](Cardinals/Triples/LabelStages.lean) on the list. A separate induction proves the rank laws. [SyntaxCorrect](Cardinals/Triples/SyntaxCorrect.lean) supplies a further induction on the internal syntax. |
| [MatrixClash](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixClash.lean) inducts on numerical observations. | Induct on the two conflict exclusions at six numeric fields per signed entry. Include availability from the base and the actual edge cost. |

No Laver-table hypothesis or external source code is imported. The [finite problem](ONE-PAIR.md#1-the-unchanged-problem-and-the-geometric-input) is unchanged. The matrix, terms and trial interpretations occur only in the proof. The full interval requirement of F is still used in the underlying geometric argument, where intermediate images have to stay visible during compression. There is no new separation from LT or lower bound against ZFC here.

## What the table computes

Write $p$ for the triple of trial, length and row array. A row gives rank, frame, operation and two operands. A frame lists valid time/assignment pairs and the results of transporting an assignment. [MatrixFrame](Cardinals/Triples/MatrixFrame.lean) proves existence from a numerical bound on valid assignments. Every label system from a filter has this bound and products preserve it. Two allowed words with identical action graphs transport a valid assignment to the same result. Compose with the identity at the destination and use the slot laws. Thus a graph suffices as a transport key.

A positive answer is a bit at $\langle i, C, a\rangle$, where $C$ is the [clipped column](Cardinals/Triples/MatrixPrefix.lean) through the rank of row $i$ and $a$ is an assignment. Keep the literal carrier values, including any distinct representatives of a tied level. All used points are preserved. The carrier bounds column values, and the first field of the frame bounds the assignment code. Even on an invalid program the [table](Cardinals/Triples/MatrixTable.lean) is total. Each row consults exactly the earlier part of the table. Forward references always read false.

| Tag | On a correctly typed row |
| --- | --- |
| 0 | Look up a primitive test on this clipped column and assignment. |
| 1 | Reuse an earlier test at the same or a larger rank. |
| 2 | Require both earlier answers. |
| 3 | Reject the earlier test at every permitted image of the whole column. |
| 4 | At the current column, find a valid value for a new argument and consult the earlier test on the enlarged tuple. |

The [instruction rules](Cardinals/Triples/MatrixRead.lean) promise agreement only on legal columns and valid assignments. For [rejection](Cardinals/Triples/MatrixReject.lean), preserve the entire rank-$r+1$ column in the search. Only the call to the operand truncates to $r$. An arbitrary failure can be clipped at $r+1$ without changing the action, the transported tuple or the premise. This argument covers images that have lost availability at a higher rank. In a bound command the row for current existence runs **at the image**. Its witness need not come from the original column.

The [arithmetic invariant](Cardinals/Triples/MatrixLaw.lean) `Good p i` expresses covariance and persistence under last-coordinate growth. Under a correct frame it is equivalent to realization by a rank test. [Typed.good](Cardinals/Triples/MatrixInduction.lean) uses PA induction on this predicate. It needs the matching frame at each row and a local typing rule, including the correctness of each primitive leaf. It does not induct on an external syntax tree.

## Constructing and using outputs

[Extends.restrict](Cardinals/Triples/MatrixAppend.lean) gives literal table equality on the old rows, even for malformed programs. [Produce](Cardinals/Triples/MatrixProduce.lean) allows the starting list to have already grown. A second operand can therefore be produced after the first, with both still accessible. `Added.derived` rules out new tag-0 rows throughout such an extension.

[MatrixSigns](Cardinals/Triples/MatrixSigns.lean) implements flipping, padding, conjunction, guarding and qualified existential quantification. For example, to derive the positive existential from a guard $G$ and a sign $A^+$, first require $G$ and $A^+$ in the product sort, project the new argument, then reject twice. The negative constructor uses the raised guard with $K A^-$, projects, then rejects once. `compile_low` loads the two actual bits and derives low qualification. `load_readings` loads both actual rank-two readings. These do not establish the conflict filters on all proposed positive labels.

The [directory](Cardinals/Triples/MatrixDirectory.lean) stores a cost and indices for context, positive sign, negative sign and both rejections. `record` extends it and the program given producible operands. `Packet.keep` preserves old records. The rank hypothesis on a packet puts both rejections within the available height. [Packet.iff_clear](Cardinals/Triples/MatrixSafety.lean) proves that absence of both kinds of conflict at these addresses is precisely safety for the decoded entry.

[LocalCheck.clear](Cardinals/Triples/MatrixSelect.lean) permits each use of an earlier packet to supply its own equivalent tests. All uses share its numerical observations. This avoids equality of Lean tests outside their intended domains. `opposite` supplies the sign opposition needed by [Selection.Compiler](Cardinals/Triples/SelectionCompiler.lean) given the two request rejection checks, chosen guards and a decoded run at each sufficiently large fitting trial.

## One bound for the height and the number of edges

[MatrixBudget](Cardinals/Triples/MatrixBudget.lean) gives a conservative allowance before choosing a trial. Starting with $x=0$, take
$$
c(x)=\operatorname{binary}(1+x)=2x+5.
$$
This covers raising an operand of cost at most $x$ to rank $x$, then taking a conjunction with another such operand. The rank becomes $x+2$. For an existential the cost after padding is at most $\operatorname{unary}(1+x)=x+3$. The guard must already be available at rank $x$ and the premise must be safe in the extended context. The proofs `join_at` and `bind_at` track both production and safety.

`scale_exists` constructs allowances for any internal number of signed entries. At each position there is an input allowance covering **all** earlier positions. `Scale.room` states what fits when the trial height exceeds the final bound. The construction starts with 5, then 15, then 35. It gives a sufficient height and cost schedule for this part of the proof. [SyntaxAllowances](Cardinals/Triples/SyntaxAllowances.lean) now applies this bound to formula codes. Other trial costs remain separate.

## Next proof obligations

1. Complete the auxiliary-language and quotient interpretation on the [screened label domain](TUPLES.md). The arithmetic induction uses a numerical predicate for each formula at all depths, as explained in [SYNTAX.md](SYNTAX.md).
2. For every admitted positive label prove the two filters on qualified triples, construct the one-pair header and verify its source laws, old-range rollback and bit decoders. The current filter parameter need not enforce these requirements.
3. Interpret the tokens of one request on a common assignment. Supply the rejection, conjunction and fresh-name request rules, then the equality, membership and arithmetic interpretations on the same selected history. The comparison for Replacement is a further step. See the [handoff](ONE-PAIR.md#8-formalization-handoff).

## Verification

After the pinned dependency setup in `check.sh`, run `bash check-matrix.sh --replay`. [MatrixAudit.lean](MatrixAudit.lean) scans all imported project declarations and prints the dependencies of the main results. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The source reports one build run on the proof revision, which passed. All 15 matrix modules built with warnings treated as errors and passed leanchecker replay. The focused axiom audit covered 3,586 declarations including dependencies. The aggregate build and examples passed. The full audit covered 8,667 project declarations.
