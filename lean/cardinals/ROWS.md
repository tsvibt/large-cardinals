> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/ROWS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 3 links remapped, 6 private links removed, remarks on build runs and branches restated or cut. Not peer reviewed.

# From selected labels to sets and arithmetic witnesses

[RowChecks.zf](Cardinals/Triples/RowSelection.lean) derives ZF on the quotient of well-founded labels from explicit command, recording and comparison hypotheses. [Selection.lower_of_trials](Cardinals/Triples/RowLower.lean) proves that `InterpretsTrials` suffices for $\mathrm{PA}\vdash F\to\mathrm{rfn}$. **Both implications are conditional.** The actual interpretation from F, the passage to Choice and the block argument remain open.

Import `Cardinals.Triples.RowLower` and use the namespace `Cardinals.Triples.Selection`. The main references are the [two-copies draft, §§4–6](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), the [lower audit](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md), [selection](SELECTION.md) and [assignments](ASSIGNMENTS.md).

## The quotient

[RowLabels](Cardinals/Triples/RowLabels.lean) starts with the label quotient by interchangeability in a ternary reading $R$. Put $x\mathrel E y$ if $R(y,0,x)$, or both labels are bottom numbers with $x<y$. A positive label codes a binary relation via $R$. The row below a cutoff is closed under $E$ by the range of the reading and transitivity of the cell order.

[RowCodes](Cardinals/Triples/RowCodes.lean) lists nine unary and four binary tests with parameters. Only these records are used for the basic axioms. A label is internally well-founded if it belongs to no coded row in which every element has a member in the row. Bisimilarity requires an actual binary code matching members in both directions.

- [RowBisimulation](Cardinals/Triples/RowBisimulation.lean) restricts the diagonal, inverse and composite to transitive regions. Adding one proposed pair to bisimilarity on a bounded square shows that matching member classes suffice for equality. Projecting a bad row along a bisimulation proves invariance of well-foundedness.
- [RowQuotient](Cardinals/Triples/RowQuotient.lean) forms the second quotient, this time on the well-founded labels. Membership means agreement with a literal member of the chosen parent. For Foundation one first includes all matching representatives below a common cutoff.
- [RowPower](Cardinals/Triples/RowPower.lean) proves Pairing, Union and Power Set. For a given $x$, choose one cell $c$ above its label **before** considering a subset $y$. Record at $c$ the literal members of $x$ whose classes belong to $y$. Every subset therefore has a representative in the same cell. At a higher cell record all well-founded subset representatives at $c$.
- [RowInduction](Cardinals/Triples/RowInduction.lean) derives bottom induction from the command for a failed successor step and a simultaneous decoder for a base, command and rejection. The contradiction uses [Bottom.no_rejection](Cardinals/Triples/InternalCommandsBottom.lean) on that very trial. [RowBottom](Cardinals/Triples/RowBottom.lean) uses induction on positive records for Infinity, proves all the basic axioms and identifies the bottom with the internal $\omega$ once Separation is available.

## Internal matrices and the two cutoffs

[RowExchange](Cardinals/Triples/RowExchange.lean) uses PA induction on internal syntax codes. Two assignments with the same free vector may differ at every bound slot if their values agree in the quotient. This lets [RowNames](Cardinals/Triples/RowNames.lean) use any name for a literal label in the translation of a unary or binary matrix.

[RowSchemes](Cardinals/Triples/RowSchemes.lean) proves both internal scheme tests. Separation records the members satisfying the matrix. Collection need only give one output per input on a common row. The row may contain unrelated elements and may fail to be well-founded. A second bounded record filters it. Functionality modulo bisimilarity identifies the remaining classes with the required range.

[RowReflection](Cardinals/Triples/RowReflection.lean) proves Collection under a two-cutoff comparison. The old labels have to be exactly the region below the designated cutoff and this region must have a record in the larger segment. For each translated binary matrix $P$, assume agreement on old arguments in the language with two relations $E$ and $P$, allowing an extension of $P$ upstairs. The fixed formula reflected down is

$$
\exists r\ \forall x\bigl(x\mathrel E b\ \longrightarrow\ \exists y\,(y\mathrel E r\land P(x,y))\bigr).
$$

Upstairs the row of all old labels works. Every member of $b$ is old, so its old witness still works there. The larger segment need not itself be a set model. [RowModels](Cardinals/Triples/RowModels.lean) derives Zermelo theory with only the unary requests and ZF with the additional filtering and comparison.

## A single fixed bounded test for readback

Let $M$ be the source PA model, $N$ the internal arithmetic of the presented ZFC model, and $j:M\hookrightarrow N$ the [initial embedding](Cardinals/Triples/AssignmentEmbedding.lean). [RowKernel](Cardinals/Triples/RowKernel.lean) normalizes a fixed unary $\Sigma_1$ predicate $\varphi$ once. Its bounded matrix $B$ is standard even when the input $x$ is nonstandard. PA gives $\varphi(x)\leftrightarrow\exists y\ B(y,x)$. The main application uses `syntaxTests.partialTrue`.

[RowTrialFacts](Cardinals/Triples/RowTrialFacts.lean) says a trial property is supported when some internally finite set of selected tests forces it on every sufficiently tall and long trial. Supports combine by union. Existence of support for a definite numerical reading is arithmetic, so PA can induct on it.

[RowNumbers](Cardinals/Triples/RowNumbers.lean) proves that distinct linearly ordered bottom labels remain distinct in the set quotient. Each internal natural has a bottom representative. For an arithmetic decoder giving a value to a name at a trial, check the following.

1. A bottom name for zero reads as zero on supported trials.
2. Names related by literal successor read as successors on supported trials.
3. If $N$ accepts $B(y,x)$ on two represented arguments, a support ensures that $M$ accepts the same fixed matrix on the two values assigned by the trial. The [bounded comparison](BOUNDED.md) now proves this implication from arithmetic graph records and numerical search requests. It also implements the searches on a concrete trial payload.

[RowReadback](Cardinals/Triples/RowReadback.lean) uses the first two checks to pin the value of every name for $j(n)$ to $n$ on a supported trial. Combine that support with the third check and realize both at once. If $N$ has a witness at $j(n)$, the trial gives some witness in $M$. The original witness can lie outside the image of $j$. The earlier [witness criterion](ASSIGNMENTS.md#what-transfers) then discharges the bound in `Tasks`.

## Remaining work and integration

- Implement the actual decoder for qualified names, positive records and the failed-step tests. [RowSelection](Cardinals/Triples/RowSelection.lean) specifies the record requests. A useful first check is the diagonal record, including the fixed cost of preparing it and the two finite incompatibilities with its defining formula.
- Prove the cutoff comparison on the intended labels, including the lifted internal matrices. The direct route through `RowChecks.checked` assumes Choice separately. The draft instead passes to the constructible universe, which needs its own uniform interpretation of the internal schemes.
- Verify the numerical labels and graph records in [the extended language](BOUNDED.md) and the negative block start at the indicated internal count. [TrialChecks](Cardinals/Triples/RowLower.lean) applies to any suitable presentation, so the numerical theorem can also be used after changing the set interpretation.

This step builds on the [assignment proofs](ASSIGNMENTS.md). Its parts are the quotient, the schemes and comparison, and the trials. It uses the modules `InternalCommandsBound` and `InternalCommandsBottom` from the command work.

The Lean 4.37.1 warnings-as-errors build and examples passed with the pinned dependencies. The axiom audit checked 4,521 project declarations. Kernel replay covered the 145 project modules in the manifest and the two Foundation term modules. To repeat, run `bash check.sh --replay` using the [project build notes](REFLECTION.md#building).

**Continue.** The [finite statement and four-mark example](TRIPLES.md#the-finite-question) are unchanged. The table's interval condition supplies surviving images for retaining earlier columns. All records, formulas and model comparisons are proof constructions. Under the [project criteria](../../method/criteria.md), a direct construction, priority and strict comparison with LT remain separate questions.
