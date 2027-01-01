> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/ASSIGNMENTS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 link remapped, 2 private links removed, remarks on build runs and branches restated or cut. Not peer reviewed.

# Assignments and arithmetic readback for F

[lower_of_names](Cardinals/Triples/AssignmentLower.lean) proves that `InterpretsNames` suffices for $\mathrm{PA}\vdash F\to\mathrm{rfn}$. The implication is **conditional**. The main new result is a way to recognize precisely which witnesses transfer from the set interpretation to the arithmetic model, even when the sentence code and the block index are nonstandard.

Import `Cardinals.Triples.AssignmentLower`. The namespace is `Cardinals.Triples.Selection`. The inputs are the [selection construction](SELECTION.md) and the [specific lower-bound sentence](REFLECTION.md).

[Rows](ROWS.md) continues this work. It proves the quotient axioms from recording and comparison conditions and reduces the witness argument to a single fixed bounded arithmetic test. The list below describes the inputs of the earlier assignment interface.

## What transfers

Write $M$ for a model of PA, $V$ for the structure presented by selected names, and $N$ for its internal arithmetic on $\omega^V$. With the hypotheses below, [embedding](Cardinals/Triples/AssignmentEmbedding.lean) gives an initial arithmetic embedding $j:M\hookrightarrow N$. It is defined by the actual numeral codes used in the proof test.

Let $W(x,y)$ mean that there is a matrix code $\theta\le x$ such that $x$ codes $\exists\theta$ and bounded satisfaction holds at $\theta$ with the one-entry assignment $[y]$. Then [AssignmentReadback](Cardinals/Triples/AssignmentReadback.lean) proves

$$
\begin{aligned}
\operatorname{sat}(e,\operatorname{application}(\mathrm{assertion},x))
 &\iff \exists y\in N\ W_N(j(x),y),\\
M\models\operatorname{partialTrue}(x)
 &\iff \exists b\in M\ \exists y\le j(b)\ W_N(j(x),y).
\end{aligned}
$$

The second line follows because the matrix code is below or equal to $j(x)$ and hence is itself an image. The same reasoning applies to $y$ once we have its bound. The proof uses bounded absoluteness for coding the existential and the vector, then $\Delta_1$ absoluteness for the bounded satisfaction predicate. It never unfolds a nonstandard matrix by external recursion.

**The witness argument** must show that when the first line holds, some witness has a bound of the indicated kind. One can replace the original witness. One does not have to show that all of $N$ is covered. Initiality by itself gives no such bound on an arbitrary existential witness. [RowReadback](Cardinals/Triples/RowReadback.lean) obtains the required bound by reading a possibly different witness on a trial.

## How Lean obtains the embedding

1. [AssignmentCodes](Cardinals/Triples/AssignmentCodes.lean) uses two vectors for bound variables and parameters. A definable retraction sends invalid entries to a fixed name. A binder prepends a name to the bound vector. The membership language has no other term constructors besides the two variable kinds, including in $M$.
2. [AssignmentLaws](Cardinals/Triples/AssignmentLaws.lean) asks for `Names.Reads` on the compiler's logic. Every assignment is allowed, the names and binder agree, and a positive atom reads the indicated relation on its two evaluated arguments. This supplies `Environments`, simultaneous and single-term substitution, shift and the fresh-variable rule.
3. [AssignmentStandard](Cardinals/Triples/AssignmentStandard.lean) takes a surjection from names onto $V$ respecting equality and membership in both directions. Several names can represent one set. External formula induction establishes agreement with satisfaction on **standard** formulas.
4. [AssignmentClosure](Cardinals/Triples/AssignmentClosure.lean) removes a whole free vector from a closed formula by arithmetic induction on its length. A second induction removes the internal number of universal binders. [AssignmentMatrices](Cardinals/Triples/AssignmentMatrices.lean) and [AssignmentSchemes](Cardinals/Triples/AssignmentSchemes.lean) then evaluate the exact substitutions in the two schemes. For Replacement the matrix reads $[x,y]$ and its competitor reads $[x,z]$. The equality test compares the sets represented by $z$ and $y$.
5. [AssignmentAxioms](Cardinals/Triples/AssignmentAxioms.lean) checks every internal ZFC axiom from the fixed basic axioms and Choice in $V$, and semantic Separation and range formation for every internal matrix and parameter vector. This yields the ordinary ZFC model instance as well.
6. [AssignmentNumerals](Cardinals/Triples/AssignmentNumerals.lean) proves that each internal numeral denotes precisely one represented object. [AssignmentCut](Cardinals/Triples/AssignmentCut.lean) shows that its elements are exactly the values at smaller indices, and verifies addition and multiplication. The induction predicates are definable in $M$ by using representatives, so no recursion on the external order of $M$ is required.

## Remaining construction

- Implement the arithmetic trial decoder, qualified names, membership reading and constructor commands for the intended interpretation. The [compiler](Cardinals/Triples/SelectionCompiler.lean) assumes its laws at every internal code. An interpretation limited to a proof bound would need an additional argument.
- Produce the surjection and prove the fixed axioms and the two semantic scheme conditions. Merely giving an external ZFC model leaves the two internal conditions open.
- Prove `Tasks.block`. A negative block at $i+1$ now gives an ordinal $z$ with no inaccessible $k$ above it satisfying $k\in\operatorname{blocks}(j(i+1),k)$. Use the trial realizing the negative token and its supporting facts to start the [descent](Cardinals/Triples/Descent.lean) at that count.
- Prove `Tasks.bound` for the proof's target, using the witness criterion above. These data give `InterpretsNames`, then `InterpretsSelection`.

## Integration

The twelve proof files of this step only add to the [selection](SELECTION.md) files. Run `bash check.sh --replay` here with the [patched Foundation build](REFLECTION.md#building).

Verified with Lean 4.37.1 using the pinned dependencies. The warnings-as-errors build, examples and axiom audit passed. The audit checked 3,974 declarations against `propext`, `Classical.choice` and `Quot.sound`. Kernel replay covered all 125 project modules and the two Foundation term modules used by the wrapper.

The [finite question](TRIPLES.md#the-finite-question) is unchanged. Names, assignments, model comparisons and truth predicates enter only in the proof. The [project criteria](../../method/criteria.md) still leave priority, direct constructions and strictness below LT open.
