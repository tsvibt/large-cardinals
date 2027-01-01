> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/SELECTION.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 3 links remapped, 2 private links removed, remarks on build runs and branches restated or cut. Not peer reviewed.

# Selection and common realizations for F

**What Lean proves.** In every model of PA satisfying the [one-column principle](ONE-COLUMN.md), and hence in every model of PA satisfying F, any arithmetic test relation and arithmetic request language admit a single definable selection meeting every locally extendible request whose prerequisites are selected. Every internally finite list of selected tests holds on one trial with arbitrarily large height and future length. For a command with the finite decoding and extension properties below, selection is equivalent to the absence of a named tuple satisfying all its premises.

Start with [Ground.solution](Cardinals/Triples/Selection.lean) and [Plan.common_array](Cardinals/Triples/SelectionCommon.lean). Import `Cardinals.Triples.Selection`. All new declarations are in the namespace `Cardinals.Triples.Selection`.

**An unconditional instance.** [Selected truth for numerical relations](CUT-TRUTH.md) constructs the tests and both open extensions from F. One selection decides a standard finite formula and its subformulas at all assignments. A true existential has a named witness above any prescribed name bound. The successor example separates selected truth from ordinary satisfaction on each trial cut.

**What remains open.** [lower_of_selection](Cardinals/Triples/SelectionLower.lean) proves that `InterpretsSelection` suffices for $\mathrm{PA}\vdash F\to\mathrm{rfn}$. The hypothesis is substantial. We still need the intended arithmetic tests for qualified labels, the set interpretation, the block argument and the unary filters for [arithmetic readback](CHOICE-FREE.md). The [reflection sentence](REFLECTION.md) expresses the proposed lower bound based on all standard finite iterations of ineffability. These modules give no unconditional large-cardinal lower bound.

[Assignments and readback](ASSIGNMENTS.md) implements the environment laws for one concrete two-vector encoding, checks both scheme templates and derives the initial arithmetic embedding. The new conditional theorem is [lower_of_names](Cardinals/Triples/AssignmentLower.lean).

## How the selection works

The mathematical references are [the two-copies draft, §4](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) and [the lower audit, L2 and L3](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md). The audit's discussion of internally coded satisfaction explains why external induction on ordinary formulas would be insufficient.

A token is a number. A condition $u$ is an arithmetic bit set of tokens. For an arithmetic relation $T(w,p)$ and trial predicate $\mathrm{room}(h,l,w)$ define

$$
\mathrm{Open}(u)\quad\Longleftrightarrow\quad
\forall h,l\;\exists w\;\big(\mathrm{room}(h,l,w)\land\forall p\in u\ T(w,p)\big).
$$

Every test in a realization shares **one** $w$. In [SelectionGround](Cardinals/Triples/SelectionGround.lean), $w$ contains $H\ge h$, $L\ge l$, a table admitting a one-column play of length $H+1+(L+3+n)$, and one auxiliary code $y$. The parameter $n$ reserves numerical support. The auxiliary code can hold a configuration, assignment and earlier records. `Ground.open_iff` proves that the empty condition is open exactly when C holds. The reverse direction replays an initial part of the play with a shorter list and a smaller starting bound. The original full-triple version is [Ground.Marked.open_iff](Cardinals/Triples/SelectionMarked.lean), with the corresponding selection theorem `Ground.Marked.solution_iff` for F. `Ground.seed` supplies a supported pair in that same table. A concrete test must still check that its assignment refers to the intended configuration.

1. [SelectionIteration](Cardinals/Triples/SelectionIteration.lean) constructs arithmetic histories for a definable update and proves existence and uniqueness through every internal stage. [SelectionSchedule](Cardinals/Triples/SelectionSchedule.lean) uses the least code of an open extension solving the current request, keeping the old condition if none exists. This is arithmetic minimization. No algorithm for deciding openness is assumed.
2. [SelectionFinite](Cardinals/Triples/SelectionFinite.lean) proves finite separation, bounded collection and existence of an internal range for an array. [SelectionCommon](Cardinals/Triples/SelectionCommon.lean) uses collection to bound all stages needed for the selected tokens below any internal $k$. The conditions grow by inclusion. At the bound, a single condition contains them all and is open.
3. Request $r$ recurs at every stage $\langle r,b\rangle$. Choose $b$ after all prerequisites have appeared. The stage then satisfies the request if every open extension containing those prerequisites admits a further solution. This works even if the prerequisites arrive arbitrarily late. For example, parameters for a formula may be named after its first request.
4. [SelectionRequests](Cardinals/Triples/SelectionRequests.lean) distinguishes a command request $\langle 0,c\rangle$ from a record request $\langle 1,r\rangle$. The former may add $c$ or one eligible tuple's entire package. The latter must add a package. The package can contain an internally finite number of declarations, tests and qualifications.

The converse in `Ground.solution_iff` uses only the empty prefix of the common realization clause. It says nothing about whether a particular command encoding works.

## The bridge to the finite commands

[SelectionCompression](Cardinals/Triples/SelectionCompression.lean) uses the existing finite command calculus. For a fresh package fixed in advance, suppose extension fails at height $h$ and length $l$. To leave $j$ edges for a command, start with $l+1+j$ edges. Advance by $l+1$ with retained tests. Failure of the command there would compress the first part to a witness with $l$ edges. The failed extension excludes that possibility. The final $j$ edges can be arbitrarily long.

[Requests.command](Cardinals/Triples/SelectionCommands.lean) combines this alternative with fairness. A selected command cannot coexist with a selected premise package because one trial realizes both and the identity action is allowed. Conversely, if no named package is selected, fairness forces the command. For each command two explicit requirements remain.

- `Layout.Sound` decodes a trial of the prerequisites and a named premise package into a simultaneous assignment with an actual instance. The command token, when present, must read as the finite command there.
- `Rule.fresh` chooses a tuple of names for each open condition containing the prerequisites. `Layout.Encodes` decodes an adequately long trial and writes both possible outputs back as trials retaining the old requirements. The **name codes** must be fixed before the four height and length bounds. The **values** of those names may vary between tables.

[SelectionUpperCell](Cardinals/Triples/SelectionUpperCell.lean) proves the two-edge calculation. Given $U\to X\to W$, take $U_0$ as the boundary and $X_0,\ldots,X_5$ as the six entries. The second edge supplies the position $(5,6)$ witness at $W$. Any old top below $U_0$ is below this boundary. The general lemma allows a prefix through any $b$ with $b+1\le h$. `Requests.upper` rules out a denial when the actual premise decoder accepts this cell at the extended assignment. Constructing that decoder remains open.

## From tests to formulas and proof lines

| Checked result | Required input |
| --- | --- |
| [SelectedSigns](Cardinals/Triples/SelectedSigns.lean) and [SelectionConnectives](Cardinals/Triples/SelectionConnectives.lean) give opposite signs, conjunction and existential quantification, with the dual clauses in the compiler. | Present the corresponding commands, including full qualifications for bound names. Prove the required finite exclusions for opposing tests and for their two rejections. |
| [SelectedLabels](Cardinals/Triples/SelectedLabels.lean) proves equality by interchangeability in all three slots of the relation, at equal cell and equal numerical value at bottom. [SelectionRepresentatives](Cardinals/Triples/SelectionRepresentatives.lean) picks the least named representative, with an arithmetic graph and idempotence. | Give definable named domains, cells, numbers and ternary readings. Identifying equal bottom numbers also requires interchangeability of their readings. |
| [Requests.comprehension](Cardinals/Triples/SelectionRecords.lean) produces the desired record on the quotient, including later named arguments. | Verify finite preparation with a fixed cost, the range and meaning of readings, both rejections, and the two guarded incompatibilities on each pair of inputs. |
| [SelectionCompiler](Cardinals/Triples/SelectionCompiler.lean) builds a definable satisfaction predicate and [SelectionEvaluation](Cardinals/Triples/SelectionEvaluation.lean) yields the evaluation for all ten proof rules. | Supply the translation, constructor checks and [atomic readings](Cardinals/Triples/AssignmentLaws.lean). These now give the environment laws for the two-vector assignments. |

The laws for [negation](Cardinals/Triples/SelectionNegation.lean), [shift](Cardinals/Triples/SelectionShift.lean) and [simultaneous substitution](Cardinals/Triples/SelectionSubstitution.lean) use definable induction on internal syntax codes. The compiler asks for the checks for all well-formed internal codes. This is stronger than the evaluation limited to a single proof bound in [ProofLines](Cardinals/Triples/ProofLines.lean). If a translation only works below a bound, its closure under the syntactic operations will need a separate argument.

[Rows](ROWS.md) gives the next reduction after this selection interface. It connects the numerical descent to induction for positive records and the recording requests to a quotient satisfying the basic axioms. It also separates out the additional matrix requests and comparison needed for ZF.

## What to implement next

1. Start with a concrete token for a declared cell, its arithmetic trial decoder and its upper-cell command. Test the entire path through `Requests.upper`. Include the cell's full qualification, preserve earlier records and control malformed tokens. Extend the implementation to label readings and recording. These checks belong to the finite interpretation in the proof.
2. Use the decoded commands to implement `Compiler` and `Names.Reads`. The [assignment proofs](ASSIGNMENTS.md) handle the atomic moves, term substitutions and fresh free variable for the universal rule.
3. Build the presentation of sets by names, verify the basic axioms and choice, and prove semantic Separation and range formation on the internal predicates. Discharge the [two remaining tasks](Cardinals/Triples/AssignmentLower.lean) by turning a negative block trial into descent rules and finding a small witness whenever the translated assertion holds.
4. Combine these to prove `InterpretsNames`, which implies `InterpretsSelection`. This route can use the whole unbounded family of tables from F. It avoids the stronger demand of constructing the entire selection from one particular supplied table in the earlier [seed interface](Cardinals/Triples/ProofSeeds.lean).

## Integration and criteria

The selection proofs use the three modules `InternalCommands`, `InternalCommandsRank` and `InternalCommandsCompression` of the command work and only add to them. Run `bash check.sh --replay` in this directory, with the [build details](REFLECTION.md#building) for the two proof-only simplifications in a local copy of Foundation.

**Continue.** The [finite question and small example](TRIPLES.md#the-finite-question) are unchanged. The table's simultaneous interval control supplies both surviving images used to retain earlier columns. All histories, assignments and truth tests above belong to the proof. The finite witness supplies no model diagram or certificate. The [project criteria](../../method/criteria.md) still leave direct constructions, priority and strict separation from LT open.
