> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/SIGN-BOUNDS.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 link remapped, 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Sign bounds and fixed witnesses on F trials

**Status.** The new proofs address the sign induction in [§2](ONE-PAIR.md#2-tests-and-signs), its use in [§4](ONE-PAIR.md#4-admission-and-installation-of-a-record) and the finite realizations of [§5](ONE-PAIR.md#5-extracting-truth-inside-pa). In any model of PA a locally checked internal computation now gives both sign exclusions. Given a compiler and its assignment laws, one sufficiently large trial realizes all the corresponding positive answers up to an arbitrary internal cutoff, including the specified quantifier instances. The [evaluation matrix](MATRIX.md) now computes the test instructions, including the two bits and rank-two readings. The [syntax compiler](SYNTAX.md) proves both exclusions for all internal set formulas from primitive tests. The admission filters and the interpretation of the selected answers remain open.

The [finite statement and 31-element example](LABELS.md#the-finite-problem-is-unchanged) are unchanged. There is no condition on the algebra involving signs, truth, names or programs. These objects belong to the proof. The target is still PA proving the implication from F to uniform arithmetic reflection, first for Zermelo set theory without Choice and then for stronger theories. [FreeLower.lean](Cardinals/Triples/FreeLower.lean) specifies what remains in `Rise.Builds`.

## What comes from Hu

The source is Boyang Hu's [Lean proof of Laver-table reflection](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b). These are new Lean proofs in the project's Foundation encoding, with no imported Hu code and no hypothesis of Laver period growth.

| Source at the inspected revision | Adaptation |
| --- | --- |
| [Command.lean](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/Command.lean), especially `Reject.branch` | Compress on the actual columns, keep the base available and allow a nonzero delay before opposing signs clash. |
| [MatrixClash.lean](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixClash.lean) | Run arithmetic induction on numeric observations at each entry. Product slots and qualifications can change with the entry. |
| [TrialClauses.lean](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/DESCENT/TrialClauses.lean) and [TrialTrace.lean](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/DESCENT/TrialTrace.lean) | Keep one address across all cutoffs. Our history already selects names, so we use its least suitable name. The direction here is from the selected history to accurate finite trials. Hu also extracts a coherent reading from late trials. |

## Two different conflicts

Write $K$ for rejection at the next rank. A sign pair $A$ is safe at cost $m$ under a retained test $D$ if no available chain of $m$ edges starts with $D$ and either

* both $A^+$ and $A^-$, or
* both $K A^+$ and $K A^-$.

The old tuple must be valid. Safety says nothing about a column with too little future. Even at a good starting column the two signs need not exhaust the possibilities there.

The [compression proof](Cardinals/Triples/SignCompression.lean) keeps availability by applying the composite action to the prefix left after dropping the last edge. The action fixes the base, and the initial column of the shortened image is still available. This matters because the atomic filters may only apply at available columns. In particular, this step uses the existing F column geometry, with no cyclic generator or prescribed successor row.

Suppose $D$ with a further retained test $X$ rules out $A^+$ at cost $k$. To rule out $K A^-$ under the same conditions, spend $k+1$ edges obtaining $K A^+$ by compression. Pass the already held $K A^-$ along precisely that prefix. The remaining $m$ edges contradict safety. Total cost is $k+1+m$. This calculation is `Safe.replace`.

| Operation | Sufficient edge count when child costs are at most $m$ |
| --- | --- |
| Ordinary complementary atom | $0$ |
| Signed reading with both local filters | $1$ |
| Swap signs | $m$ |
| Pad the rank | $m+1$ |
| Guard or bind one tuple | $m+2$ |
| Conjoin two children at a common rank | $2m+3$ |

Rank padding has its own charge. Raising the rank of a test changes the prefix that must survive a rejection. A rejection at that larger rank conflicts locally with a positive instance, so one compression gives the old rejection. Both conversions use the same edge. Pad and equalize child costs before applying the binary rule.

The [two outer commands](Cardinals/Triples/SignRules.lean) have the form $(KKP,KN)$. For conjunction, $P=A^+\land C^+$ and $N=KA^-\land KC^-$. A retained $P$ gives $N$ after $m+1$ edges, using the same prefix for both children. That clashes with $KN$. One further compression gives $KP$ against $KKP$. For the dual conflict, $P$ immediately gives $KKP$ by covariance and instantiation at the identity in each image. Hence $KKKP$ rules out $P$ at cost zero. Two applications of the replacement calculation rule out $N$ at cost $2m+2$. One more edge produces $KN$ against $KKN$.

With a guard only one replacement is needed. For [binding](Cardinals/Triples/SignBinders.lean), projecting a matrix by current existence and then rejecting is equivalent to the original bound command. For the forward calculation carry the tuple along the prefix. In the opposite direction quantify over actual tuples at the image. No descent to a preimage is assumed.

## Using the proof at nonstandard codes

1. Lay out the [instructions](Cardinals/Triples/SignProgram.lean) in increasing order. A line stores the relevant domain, qualification, rank, signs and cost. A reference must be to an earlier entry. The join instruction requires equal costs and ranks, which can be obtained with explicit budget and padding instructions. Negation exchanges signs. Guard and bind may use the child only with the specified qualification.
2. Supply [uniform arithmetic definitions](Cardinals/Triples/SignInduction.lean) for cost, valid qualified arguments, the two tests and their rejections. Pointwise definability for each individual code does not suffice. The induction predicate `Program.good` only quantifies over columns and argument codes. Its equivalence to safety lets PA induction prove `Program.correct` at every index below the length. Local instruction legality is used from outside the induction predicate. There is no PA truth predicate for arbitrary external properties.
3. For each named formula and its two rejection commands, decode a joint trial of the selected guard as a [SignRun](Cardinals/Triples/SignSelection.lean). The run has a chain at least as long as needed, truncated to the computed cost. The four token implications are only in the direction from a raw test to its interpretation. `Opposite.of_runs` supplies the two clashes for the existing compiler.
4. For records, apply [Safe.excludes and Safe.costs](Cardinals/Triples/SignRecords.lean). The first applies on parameter and late-input slots. The second applies on header and late-input slots. A pair of recording rules at cost $m$ decodes the two saved edges given $m+1$ future edges. Those saved edges prove availability for the rejection case. The output is `Costs` at $m+1$, so the existing installation lemma can use $2(m+1)+4$ future edges here. The separate geometry and header decoding obligations remain.

[SignLeaves.lean](Cardinals/Triples/SignLeaves.lean) goes back in the other direction. The installation lemma gives both bits on the extended header while preserving the retained past. For a prepared header and a guard increasing in both directions, these bits yield the two checks for a reading instruction at a later pair. The test for two positive hits uses the first successor. The test for two rejections applies immediately. This checks the header representation. Transporting it through the admitted label index remains a separate step.

## Fixed witnesses and simultaneous trial answers

A [singleton rejection check](Cardinals/Triples/SignTrace.lean) implies there is a stage and size above which any realization of that stage answers the test exactly as the history does. If the test was selected, keep a stage containing it. Otherwise keep a stage with its rejection and the finite prerequisites. A raw hit would realize the rejected singleton package at the identity. For a definable family of tests, collect all these bounds internally. Use the arithmetic condition “if any bound works, this one works” so the external existence of compiler checks never occurs in the collection formula.

For a [quantified question](Cardinals/Triples/SignWitness.lean) the address contains the environment, body and desired polarity. Use the least name giving the desired answer in the selected interpretation. If none exists use the base name. This gives both an example for a true existential and a counterexample for a false universal, with the correct equivalence even for the other two outcomes. The name depends on the selected history and stays fixed as the cutoff and realization change.

[Compiler.uniform and Compiler.realize](Cardinals/Triples/SignUniform.lean) use three applications of collection. They cover the original environments, the example assignments, and the counterexample assignments. For any internal cutoff on pairs of environments and formulas, all sufficiently large realizations of one stage agree with selection on every well-formed entry below the cutoff. The quantifier equivalences hold when the parent and the original body pair are both below it. **The extended assignment need not fit below it.** The realization theorem also retains any specified stage, height and length. Both the compiler and its assignment interpretation remain hypotheses. This argument cannot supply the fresh name for a pending request by consulting future selected truth.

## From syntax to the checked computation

[Matrix evaluation](MATRIX.md) implements the bounded-column and extension arguments with one test per instruction. The directory collects both signs and both of their rejections. Agreement on admissible inputs suffices, including on images of the command column. [Inputs.packet](Cardinals/Triples/SyntaxSelect.lean) now supplies this directory for each formula and depth.

## Verification

From the directory with `lakefile.toml` use `bash check.sh`, then `bash check-signs.sh --replay`. [SignsAudit.lean](SignsAudit.lean) checks the imported project declarations and prints the dependencies of the main results. The allowlist is `propext`, `Classical.choice` and `Quot.sound`.

The source reports one build run on the proof revision, which passed. Lean built the 11 new modules with warnings treated as errors and replayed each with leanchecker. The focused audit covered 2,995 declarations including dependencies. The aggregate project build and examples passed, and the full audit covered 8,280 project declarations. The counts include earlier work.

## Remaining work

* Implement the positive cell format and the local tests on proposed payloads in [the actual label enumeration](LABELS.md). For arbitrary admitted readings one still needs both filter proofs. For a proposed header one needs its source laws, qualification, rollback and the two recording decoders from the one-pair proof.
* Realize the [primitive data](SYNTAX.md#what-is-uniform) on the enumerated domains, including the qualification for each new argument. Verify the intended meaning of atoms on assignments and any auxiliary language expansions used for the quotient.
* Interpret the four raw tokens on a common assignment. Build the request rules, row interpretation of equality and membership, graph filters and arithmetic readback on the same history. For ZF the relativized comparison and range argument are further obligations. No implication to uniform reflection is asserted by these files alone.

**Decision.** Continue with F under the [project criteria](../../method/criteria.md). Keeping the base available through compression is the F-specific step here. Testing just the marked points still leaves intermediate images uncontrolled. The construction introduces no new finite requirement, and the smaller edge counts improve proof bookkeeping only. The questions of ZFC provability and strict separation from LT remain open.
