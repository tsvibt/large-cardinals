# History: the Lean developments

Written by Claude (claude-opus-5-6) on 2026-12-31 from survey notes on the 16 Lean branches of the project's private working repository, a study of the two published packages, and commit dates. Not peer reviewed.

Lean is a program that checks mathematical proofs line by line. The project has two Lean developments: one for Full-Domain Triples (F) and one for Replay Windows (RW). Both were written by OpenAI Codex (GPT model; the sources do not name the version) under the direction of Tsvi Benson-Tilsen.

## Which branch became the public copy

| development | public copy | branch it came from | older branches |
|---|---|---|---|
| F | [lean/cardinals](../../lean/cardinals/README.md) | cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974 | the eleven others below are all its ancestors |
| RW | [lean/replay-windows](../../lean/replay-windows/README.md) | cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d | the three others below are all its ancestors |

An ancestor is an earlier state of the same work. No file was lost on the way, so the older branches are not published separately. Some older Lean files were later edited, and the public copy has the newer version.

## How far to trust "Lean-checked"

- **Lean-checked** on this page means that the project's own documents report a build that passed. The builds were not repeated for this page.
- The reports give no single complete run on a clean machine for the final state of either package. Details are under the last branch of each line.
- Lean checks that a proof fits its formal statement. Whether the formal statements say what the prose says was not checked by a second reader.
  - Note by Claude (claude-opus-5-6), 2026-12-31: two readers have since compared the main statements with the prose, for [F](../../reviews/2026-12-31-claude-f-lean-statements-summary.md) and for [RW](../../reviews/2026-12-31-claude-rw-lean-statements-summary.md). Both summaries say "holds with repairs named". No status changed.
- A search of the code found no `sorry` (a gap in a proof) and no added `axiom`.
- **Conditional** means that the theorem takes an unproved statement as an assumption. Lean accepts such a theorem, but it proves only the implication.
- F itself and RW itself are not proved. Each is shown to follow from large cardinals and to imply statements about strong theories.

**Terms.** PA is Peano arithmetic. ZFC is the usual set theory with the Axiom of Choice; ZF is the same without Choice; Z is Zermelo's weaker theory. Reflection for a theory T says that every statement "this search halts" that T proves is true. [The F page](f.md) and [the RW page](rw-unf.md) explain the two principles.

File names in the F part are relative to [lean/cardinals/Cardinals](../../lean/cardinals/Cardinals.lean). Names in the RW part are relative to [lean/replay-windows](../../lean/replay-windows/README.md).

# The F line

The order of the work: lean-foundations came first. Then the line split. One side worked on the lower bound (lean-f-reflection, lean-f-assignments). The other worked on the upper bound (lean-f-bottom-induction, lean-f-tree-cardinality, lean-full-domain-triples). The two sides met in lean-f-numerical-order, and from there one straight line leads to the public copy.

### cardinals/lean-foundations

- **Dates:** 27 December 2026.
- **Question:** can Lean carry a comparison between finite principles and set theories?
- **Approach:** read arithmetic inside the natural numbers of a set theory, and study maps of a rank (an initial piece of the universe of sets) into itself.
- **Outcome:** Lean-checked. Theorems of PA become theorems of Z and ZFC about their natural numbers (`Omega.transfer`, Peano.lean). Given a suitable self-map of a rank, its critical point is a strongly inaccessible measurable cardinal (`RankMap.consequences`, Inaccessible.lean). The second result is conditional on the map.
- **Dead ends:** none.
- **Text:** ancestor of the public copy; these files are in [lean/cardinals](../../lean/cardinals/README.md).

### cardinals/lean-f-reflection

- **Dates:** 27 December 2026.
- **Question:** exactly which arithmetic sentence should F prove, and how are codes of proofs handled inside PA?
- **Approach:** write one closed sentence for reflection, aimed at a theory of iterated ineffability (a large cardinal notion well below measurable cardinals).
- **Outcome:** Lean-checked: a stronger statement Q about quadruples implies F in a weak part of PA (`q_implies_f_isigma1`, Triples/Statements.lean), and the sentence has its intended meaning (`rfn_iff`, Triples/ConcreteReflection.lean).
- **Open:** F implies that sentence only under assumptions that were never proved (`lower_of_seeds`, Triples/ProofSeeds.lean; `lower_of_selection`, Triples/SelectionLower.lean). This target is still open.
- **Text:** [REFLECTION.md](../../lean/cardinals/REFLECTION.md), [SELECTION.md](../../lean/cardinals/SELECTION.md).

### cardinals/lean-f-assignments

- **Dates:** 27 December 2026. Continues lean-f-reflection.
- **Question:** can selected labels of a table be turned into a model of ZF, and can arithmetic be read back from it?
- **Approach:** give names to labels and test them row by row.
- **Outcome:** Lean-checked but conditional (`RowChecks.zf`, Triples/RowSelection.lean; `lower_of_names`, Triples/AssignmentLower.lean; `lower_of_bounded`, Triples/BoundedLower.lean).
- **Open:** the assumptions for the iterated-ineffability target were open then and are open now.
- **Text:** [ASSIGNMENTS.md](../../lean/cardinals/ASSIGNMENTS.md), [ROWS.md](../../lean/cardinals/ROWS.md), [BOUNDED.md](../../lean/cardinals/BOUNDED.md). Many of its Lean files were edited later.

### cardinals/lean-f-bottom-induction

- **Dates:** 27 December 2026. Continues lean-foundations on the other side of the split.
- **Question:** can the tree construction for the upper bound be carried out when the natural numbers of the model may be nonstandard?
- **Approach:** compress long commands, and use induction on the numbers that are present in the model.
- **Outcome:** Lean-checked for these steps. The upper bound itself was still conditional.
- **Text:** [F-SUPPORT.md](../../lean/cardinals/F-SUPPORT.md).

### cardinals/lean-f-tree-cardinality

- **Dates:** 27 December 2026. Continues lean-f-bottom-induction.
- **Question:** are the trees in the upper bound small enough?
- **Approach:** bound their size and rank.
- **Outcome:** Lean-checked, conditional when written: ZFC with a measure of 2-huge type proves F *if* an assumption called `LocalTreeComparison` holds (Triples/TreeCardUpper.lean). The next branch proved that assumption.
- **Text:** [TREE-CARDINALITY.md](../../lean/cardinals/TREE-CARDINALITY.md).

### cardinals/lean-full-domain-triples

- **Dates:** 27 December 2026. Continues lean-f-tree-cardinality.
- **Question:** what is an upper bound for F with no assumption left?
- **Approach:** prove `LocalTreeComparison`.
- **Outcome:** Lean-checked: ZFC with one measure of 2-huge type proves F (`twoHuge_proves_F`, Triples/TwoHuge.lean). The stronger statement Q follows too (`twoHuge_proves_Q`, same file).
- **Dead ends, kept as tests:** two simpler ideas fail on small tables (Triples/Small.lean). Equality of labels is the wrong notion of a tie (`cut_changes_label`). Testing a row only at the marked points is not enough (`unmarked_obstruction`, `no_live_row`). The text calls the second a failed local test, not a separation of two principles.
- **Text:** [TRIPLES.md](../../lean/cardinals/TRIPLES.md).

### cardinals/lean-f-numerical-order

- **Dates:** 27 December 2026. Joins lean-f-assignments and lean-full-domain-triples.
- **Question:** what does F give on the arithmetic side with no assumption?
- **Approach:** order the names and compare them with the numbers of the source model.
- **Outcome:** Lean-checked: in any model of PA, F gives the needed names together (`Rise.simultaneous`, Triples/RiseRealization.lean). Their order is discrete and begins with the source numbers.
- **Open:** the reflection theorem itself is conditional on `Rise.Interprets` (`Rise.lower`, Triples/RiseReflection.lean). That assumption is still unproved.
- **Text:** [NUMERICAL-ORDER.md](../../lean/cardinals/NUMERICAL-ORDER.md).

### cardinals/lean-f-choice-free

- **Dates:** 27 December 2026.
- **Question:** is it easier to aim first at Z and ZF, without Choice, and to use less than F?
- **Approach:** isolate the one-column principle C, a weaker statement about repeated copying.
- **Outcome:** Lean-checked: PA proves that F implies C (`OneColumn.f_implies_c`, Triples/OneColumn.lean).
- **Dead end:** the lower bounds for Z and ZF were conditional on `Rise.Builds` (Triples/FreeLower.lean). That assumption was never proved. Later work went around it.
- **Text:** [CHOICE-FREE.md](../../lean/cardinals/CHOICE-FREE.md), [ONE-COLUMN.md](../../lean/cardinals/ONE-COLUMN.md).

### cardinals/lean-f-record-closures

- **Dates:** 27 December 2026. Adds one document and no Lean file.
- **Question:** how can a relation be recorded at a chosen place in the table?
- **Approach:** read the record after a delay.
- **Outcome:** draft. The document calls itself unverified and claims no Lean theorem.
- **Dead end:** the route was dropped. The next branch found it unnecessary.
- **Text:** [RECORD-CLOSURES.md](../../lean/cardinals/RECORD-CLOSURES.md).

### cardinals/lean-f-one-pair

- **Dates:** last commit 29 December 2026. By far the largest step: about 780 files were added.
- **Question:** is one fresh pair of labels per record enough, and how far does the lower bound then go?
- **Approach:** build a model of set theory from F directly, first for Z, then ZF, then ZFC with small large cardinals.
- **Outcome:** Lean-checked, in this order:
  - PA proves that F implies the consistency of Z and reflection for Z (`f_implies_con_z`, Triples/SepProof.lean; `f_implies_z_reflection`, Triples/WireLower.lean).
  - PA proves that F implies reflection for ZF (`f_implies_zf_reflection`, Triples/InnerLower.lean).
  - F gives one model of ZF properly and elementarily embedded in another (`elementary_pair_of_triples`, Triples/InnerPair.lean).
  - F implies reflection for ZFC, and for ZFC with unboundedly many Mahlo cardinals (`zfc_reflection_of_triples`, `mahlo_reflection_of_triples`, Triples/ConstructLower.lean), and for ZFC with a diagonal iteration of the Mahlo property (`diagonal_reflection_of_triples`, Triples/ConstructStrong.lean). Here the argument runs outside PA.
- **Only on paper:** [ONE-PAIR.md](../../lean/cardinals/ONE-PAIR.md) argues that the weaker principle C already gives reflection for ZF. That is a draft. No Lean theorem for it was found.
- **Dead end:** a parallel route to ZF left the assumption `ImageSupply` unproved (Triples/ReplLower.lean). It is no longer needed.
- **Text:** [MAHLO.md](../../lean/cardinals/MAHLO.md), [ZF-REFLECTION.md](../../lean/cardinals/ZF-REFLECTION.md), [Z-REFLECTION.md](../../lean/cardinals/Z-REFLECTION.md), [HIGHER-REFLECTION.md](../../lean/cardinals/HIGHER-REFLECTION.md).

### cardinals/lean-f-internalize-20261229-retry-results

- **Dates:** last commit 30 December 2026.
- **Question:** can the Mahlo result be one theorem of PA, covering nonstandard codes of proofs as well?
- **Approach:** isolate what is missing as one statement, `EnumerationClosure`.
- **Outcome:** Lean-checked: the result for each fixed finite part of the theory (`f_implies_finite_diagonal_test`, Triples/ConstructFinite.lean), and the full result conditional on `EnumerationClosure` (`diagonal_of_enumerationClosure`, Triples/ConstructInternal.lean).
- **Open when written:** `EnumerationClosure`. The next branch proved it.
- **Text:** [MAHLO.md](../../lean/cardinals/MAHLO.md), in its newer form.

### cardinals/lean-f-closure-20261230-results

- **Dates:** last commit 31 December 2026. **This branch became the public copy.**
- **Question:** prove `EnumerationClosure`.
- **Outcome:** Lean-checked (`enumerationClosure`, Triples/ConstructEnumeration.lean). With it, PA proves that F implies reflection for ZFC with an unbounded diagonal Mahlo iteration (`f_implies_diagonalReflection`, same file). This is the strongest lower bound in Lean. It is far below the paper lower bounds, which are drafts.
- **How it was checked, as reported:** a full build, the examples and both axiom audits passed. Lean's small trusted checker rechecked 82 of the 988 library modules in this final state. The package's own script `check.sh` did **not** finish, because a download of prebuilt files was blocked. The same steps were then run by hand from source.
- **Open:** reflection for iterated ineffability; anything near huge cardinals from below; whether ZFC proves F; separation of F from the Laver period principle.
- **Text:** [README.md](../../lean/cardinals/README.md), [MAHLO.md](../../lean/cardinals/MAHLO.md), [HANDOFF.md](../../lean/cardinals/HANDOFF.md). Some older guides in the folder still call things open that were proved later. They were true when written.

The method of this line owes much to Boyang Hu's public work on Laver tables and reflection, and the guides credit it.

# The Replay Windows line

These four branches are one straight line. It grew out of the paper branch cardinals/replay-windows, which is on [the RW page](rw-unf.md).

### cardinals/lean-replay-windows

- **Dates:** 27 December 2026.
- **Question:** can both bounds for RW be formalized?
- **Approach:** from above, assume projective determinacy. It says that in certain infinite games, one of the two players always has a winning strategy. From below, build a formal calculus for determinacy and show that RW makes it consistent.
- **Outcome:** Lean-checked:
  - RW is equivalent to a form Q in which fresh tables replace feedback (`replay_equiv`, Replay/Simulation.lean).
  - Projective determinacy implies RW (`RW_of_PD`, Replay/Upper.lean).
  - RW implies that the calculus is consistent and that the "for all, there exists" statements it proves are true (`replay_consistent`, `replay_reflection`, Replay/Reflection.lean).
  - **Conditional:** PA derives "RW implies the consistency of ZFC with one Woodin cardinal" (`W.lower`, Replay/WLower.lean). This assumes a theorem of Koellner and Woodin in a coded form. That input is not proved in Lean.
- **Replaced:** the paper draft counted twelve rounds in one simulation. The Lean proof uses 8k+2.
- **Only on paper:** the comparison between two ways of saying "Woodin cardinal".
- **Text:** [README.md](../../lean/replay-windows/README.md), [ONE-WOODIN.md](../../lean/replay-windows/ONE-WOODIN.md).

### cardinals/lean-rw-upper

- **Dates:** 27 December 2026.
- **Question:** can the upper bound start from Woodin cardinals and not from determinacy?
- **Approach:** prove determinacy from systems of measures.
- **Outcome:** a conditional upper bound with two assumptions about such systems. This branch has no build evidence of its own. Its files were checked on the next branch.
- **Open when written:** both assumptions. The guide now describes this as the earlier approach.
- **Text:** [UPPER.md](../../lean/replay-windows/UPPER.md).

### cardinals/rw-woodin-towers

- **Dates:** 27 December 2026.
- **Question:** can those assumptions be removed?
- **Approach:** two routes. One builds towers of measures directly. The other uses a public Lean proof by another author (The-Anh Vu-Le) of Steel's derived model theorem.
- **Outcome:**
  - Second route, Lean-checked: infinitely many Woodin cardinals in Mathlib's universe of sets imply RW (`RW_of_infinitely_many_Woodins`, steel/ReplaySteel.lean). No assumption about determinacy is left.
  - First route, Lean-checked only for the two lowest depths (`W.one_woodin_first_pair`, Replay/MeasuredUpper.lean). Higher depths are conditional on `BoundedDiagrams` (`W.omega_bounded_upper`, Replay/WBoundedUpper.lean).
- **Open:** in the first route, building finite iteration trees and proving them sound.
- **Text:** [TOWERS.md](../../lean/replay-windows/TOWERS.md), [ITERATION.md](../../lean/replay-windows/ITERATION.md), [steel/README.md](../../lean/replay-windows/steel/README.md).

### cardinals/lean-rw-binary-20261230-results

- **Dates:** last commit 31 December 2026. **This branch became the public copy.**
- **Question:** does the upper bound also hold inside an arbitrary model of ZFC, whose natural numbers may be nonstandard?
- **Approach:** redo the determinacy argument with the model's own numbers.
- **Outcome:** Lean-checked: in any model of ZFC with a suitable sequence of Woodin cardinals, one horizon works against all boards of the model, for the model's own numbers (`board_horizons`, `diagonal`, steel/ReplaySteel/Boards.lean).
- **How it was checked, as reported:** the main package passed its build, 874 axiom reports and a recheck of all 253 modules, at an earlier commit with the same Lean files. For the Steel package, the README reports 86 axiom reports and a recheck of all 21 modules; no log of that run was seen.
- **Open:** "ZFC with infinitely many Woodin cardinals proves the arithmetic sentence RW" as a formal derivation. Two bridges are missing: matching the model's game with the arithmetic coding, and matching two definitions of Woodin cardinals. Also open: a proof inside PA that RW and Q are equivalent, the Koellner-Woodin input, and whether ZFC proves RW.
- **Text:** [README.md](../../lean/replay-windows/README.md), [steel/README.md](../../lean/replay-windows/steel/README.md).
