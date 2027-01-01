> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/REFLECTION.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 links remapped, 1 private link removed, remarks on build runs and branches restated or cut, one mention of parallel work reworded. Not peer reviewed.

# A concrete reflection sentence for F

For the [choice-free versions](CHOICE-FREE.md), the proof checker and arithmetic interpretation work over Zermelo set theory. The additional Choice and block steps below concern the iterated ineffability target.

The Lean declarations of this step live in `Cardinals.Triples.Reflection`. The finite problem, the U1 tree construction, L2 command compression and the adaptive restart work stay in their own modules.

**Checked unconditionally.** There is a particular closed $\Pi_2$ sentence `rfn` with

$$
\mathbb N\models\mathrm{rfn}
\quad\Longleftrightarrow\quad
\forall i\in\mathbb N,\ \mathrm{ArithmeticReflection}(\mathrm{Iteration.single}(i)).
$$

Here index $i$ specifies $i+1$ blocks. `ArithmeticReflection` says that every arithmetic $\Sigma_1$ sentence whose direct $\omega$-translation the theory proves is true in the standard naturals. See [rfn_piTwo and rfn_iff](Cardinals/Triples/ConcreteReflection.lean). [LocalReflection](Cardinals/Triples/LocalReflection.lean) also proves in $I\Sigma_1$ both the following implications for $T=\mathrm{Iteration.theory}$.

* For each arithmetic $\Sigma_1$ sentence $\sigma$, $\mathrm{rfn}\to(\mathrm{Pr}_T(\ulcorner\sigma^\omega\urcorner)\to\sigma)$.
* $\mathrm{rfn}\to\neg\mathrm{Pr}_T(\ulcorner\bot\urcorner)$.

**Still conditional.** [lower_of_seeds](Cardinals/Triples/ProofSeeds.lean) derives $\mathrm{PA}\vdash F\to\mathrm{rfn}$ from `ReadsSeeds`. Constructing the interpretation in that hypothesis is open. Neither soundness of $T$ nor the lower bound is assumed in the unconditional results.

## The choice of proof predicate

Let $A(v)$ be the set-theoretic $\omega$-translation of the fixed arithmetic partial truth predicate for prenex $\Sigma_1$ sentences. Let $N_n(v)$ be the graph saying that $v$ is the numeral $n$. Use the following assertion as the conclusion of a coded proof.

$$
B_n = \exists v\,(N_n(v)\land A(v)).
$$

The sentence `rfn` says that if $x$ codes an arithmetic sentence of prenex $\Sigma_1$ form and $T$ proves $B_x$, the partial truth predicate holds of $x$. The proof predicate uses Foundation's actual sequent proofs of $B_x$. Only the numeral varies with the input. This makes the same numeral operation available for block axioms and for the conclusion.

For each standard prenex $\sigma$, `translates` proves in Zermelo set theory that $B_{\ulcorner\sigma\urcorner}\leftrightarrow\sigma^\omega$. The proof works in models whose internal $\omega$ is nonstandard. `tests_equivalent` internalizes the equivalence of the two provability tests in $I\Sigma_1$ at each such input, even for nonstandard alleged proofs. Prenex normalization and the existing single-stage reduction give `rfn_iff`. This argument needs correctness on the guarded prenex inputs only. It leaves open the stronger comparison to a direct recursive syntax translator on arbitrary nonstandard formula codes.

| Module | Reusable result |
| --- | --- |
| [Truth](Cardinals/Triples/Truth.lean) | `syntax_quotes` in every model of $I\Sigma_1$, `syntax_correct` on the standard naturals and `truth_witness` for internal matrix codes. |
| [SetSyntax](Cardinals/Triples/SetSyntax.lean) | Arithmetic definitions for the membership language and the operation $n\mapsto\ulcorner B_n\urcorner$. `application_quote` identifies the code on standard numerals. |
| [SchemaClosure](Cardinals/Triples/SchemaClosure.lean) | `closure_iff` recognizes universal closure. Rebinding in a common larger context identifies the matrix, and its bound-variable supremum determines the required width. |
| [SchemaBodies](Cardinals/Triples/SchemaBodies.lean) | `sep_quote` and `repl_quote` check substitutions against the actual schemata, including uniqueness for replacement. |
| [AxiomTests](Cardinals/Triples/AxiomTests.lean) and [ZFCInstances](Cardinals/Triples/ZFCInstances.lean) | A $\Sigma_1$ presentation of $T$. In every $I\Sigma_1$ model, `target_iff` splits off an internal positive block count and `zfc_iff` reduces ZFC to standard basic axioms, choice and two possibly nonstandard schema matrices. |

## From proof codes to one supported pair

[ProofLines](Cardinals/Triples/ProofLines.lean) treats a candidate proof code $D$ as a bound. At each $j\le D$ test whether, if $j$ is a derivation, its end sequent is valid at every allowed assignment. Immediate subderivations have smaller codes. `Evaluation.logical` handles all ten constructors, with an explicit obligation at theory axioms. `line_definable` lets the existing PA induction apply. The argument works even when the proof tree is externally ill-founded.

[ProofDescent](Cardinals/Triples/ProofDescent.lean) reduces a failing initial sequent to a false block axiom once ZFC has been handled. `Comparison.trial` then feeds the existing [descent](Cardinals/Triples/Descent.lean) and [trial](Cardinals/Triples/Trials.lean) theorems. The comparison can depend on the whole table. It must give a common arithmetically definable evaluation for the proof.

[ProofSeeds](Cardinals/Triples/ProofSeeds.lean) gives one concrete request. Given $D$, choose an agreement cost $a$, base height $b$ and extra allowance $k$ before seeing the table. Put $h=b+D$, $l=a+4$. Ask F for

$$
h+1+(l+3+D+k)(2h+4)
$$

marks. `ProofSeed.of_data` obtains a paired configuration with support through $D+k$ via [paired_supported](Cardinals/Triples/InternalSeeds.lean). The input $x$ and every block count $i+1$ occurring in any end sequent with code at most $D$ have simultaneous support at the initial position. Indeed $n<\mathrm{application}(\varphi,n)$ and each formula code is smaller than the derivation containing it. See `ProofSeed.conclusion` and `ProofSeed.block`. The argument never bounds later lengths assigned at a limit by $D$.

## Where to continue

1. [Selection](SELECTION.md) now builds the evaluation from command checks and assignment operations. Implement the arithmetic tests for qualified names. [Assignments](ASSIGNMENTS.md) proves the shift, substitution and binder laws from a positive binary reading and an assignment convention. The new [lower_of_selection](Cardinals/Triples/SelectionLower.lean) allows the construction to use arbitrarily many tables from F. The earlier single-table route via `ReadsSeeds` remains available.
2. For `Comparison.zfc`, use `zfc_iff`. A separate standard proof for each fixed axiom suffices for the finite part. [AssignmentAxioms](Cardinals/Triples/AssignmentAxioms.lean) proves this step from semantic Separation and range formation. [RowSchemes](Cardinals/Triples/RowSchemes.lean) derives them from cuts, filtering and collection in the label language. The concrete recording, comparison and Choice arguments remain open.
3. For `Comparison.block`, initialize the four [descent rules](Cardinals/Triples/Descent.lean) at the actual count. The initial numeral has support. Restart requires new support in the transformed configuration. The bottom induction work addresses that issue.
4. For `Comparison.readback`, bound some witness of the translated assertion by a numeral image. [bounded_readback](Cardinals/Triples/AssignmentReadback.lean) transfers any such witness, including at nonstandard inputs. [RowReadback](Cardinals/Triples/RowReadback.lean) derives this condition from local numerical tests, including one fixed bounded formula.

**Continue.** The [finite question and four-mark example](TRIPLES.md#the-finite-question) are unchanged. The interval requirement still supplies the two images of an earlier chain. All syntax, truth and proof operations above occur on the proof side. The [iterated draft, §§5–6](../../results/f/full-domain-triples/drafts/F-iterated-ineffability.md) explains the intended interpretation. See [the project criteria](../../method/criteria.md) before changing the question.

## Building

Run `bash check.sh --replay` here. For just these modules after fetching dependencies, run

```bash
bash reflection-lake.sh --wfail build Cardinals.Triples.ProofSeeds Cardinals.Triples.LocalReflection
```

The unmodified pinned Foundation import ran out of memory in the source builds even with one worker. [reflection-lake.sh](reflection-lake.sh) uses a private copy of the pinned Git tree under `.lake/`. In `Syntax/Term/Basic.lean` and `Syntax/Term/Functions.lean` it splits two simplifications into an explicit projection step followed by ordinary simplification. It checks the original proof lines and pin, changes no definitions or theorem statements, and passes the copy to Lake only for that invocation. The manifest and dependency checkout stay intact. The replay includes both changed Foundation modules and the entire Cardinals library. [Audit.lean](Audit.lean) checks transitive dependencies.
