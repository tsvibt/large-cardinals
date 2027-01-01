> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/PRIOR.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# A common array of formula records from F

[TrialOrder.uniform_in_model](Cardinals/Triples/PriorUniform.lean) constructs labels for all internally coded formulas up to a chosen cutoff. The record array, the array of numeral representatives and the compiler input are each single elements of the model of PA. This extends the [fixed existential example](SAVED-RECORDS.md) to unbounded syntactic complexity, including nonstandard codes and quantifier depths. [TrialOrder.twice_in_model](Cardinals/Triples/PriorAgain.lean) and [TrialOrder.reuse](Cardinals/Triples/PriorReuse.lean) let another formula use these records as parameters on the same trial. The [history theorem](HISTORY.md) now treats arbitrary internally long lists, including queries on earlier outputs.

## Statement

Work in any model of PA satisfying F. Fix an arithmetically definable binary relation $R$ and internal bounds $N,s$. The two relation symbols in the compiled syntax are interpreted by the arithmetic test for $R$ on bottom labels and the literal predecessor test. The theorem supplies one trial, one compiled program, an assignment width parameter $D$, columns $U,T,W$, and arrays $r,d$. The parameters are saved at $U$, the labels are installed at $T$, and the transported rows can be read at $W$.

For each semiformula code $c$ at depth $n+2$ with $c+(n+2)\le N$, let $q$ be any valid, fully qualified old assignment of width $D+1+n$ at $U$. The two newest places are reserved for a pair of query labels. Look up

$$a = r[\langle c,n,q\rangle].$$

The address uses the original $q$. Evaluation extends $q$ to $T$ and appends the two query labels. [Supported](Cardinals/Triples/PriorModel.lean) supplies a qualified old assignment at every width. [Catalog](Cardinals/Triples/PriorUniform.lean) gives the following guarantees.

* The record $a$ is valid and qualified at $T$. Its level and boundary are strictly above the base. Its extension stays valid and qualified at the reading column.
* Use any valid, fully qualified pair at $T$ with both levels strictly below the boundary of $a$. Every pair $d[i],d[j]$ with $i,j\le s$ meets this condition.
* The same entry works for **every** continuation from $T$ of the required length with enough further room. If $h$ is the trial height and $m=\operatorname{unary}(0+1+h)=h+3$, the two successive paths have $m+1$ edges each. The trial includes such a continuation. The [row specification](Cardinals/Triples/PriorReads.lean) gives these implications.

| Compiled test at $T$ | Exclusion at $T$ | Raw rows after the first path |
| --- | --- | --- |
| Positive, bit 11 | Rejection of the positive reading is impossible | Positive holds and negative fails |
| Negative, bit 12 | Positive reading is impossible | Negative holds and positive fails |

[TrialOrder.four](Cardinals/Triples/PriorFour.lean) rules out simultaneous bits 11 and 12 and simultaneous bits 13 and 14 on the actual assignment. The latter pair are the two rejection commands. [TrialOrder.lookup](Cardinals/Triples/PriorLookup.lean) combines both exclusions and delivery for an array lookup at two numerical inputs. These are implications conditional on the signs. Neither exhaustiveness of the two signs nor an immediate raw hit is assumed.

## Two successive installations

[TrialOrder.twice_in_model](Cardinals/Triples/PriorAgain.lean) constructs a second array on the same trial with the same program. It accepts an arbitrary lower bound on height and an arbitrary residual length. The first reading column $W$ becomes the second parameter column. The second labels are installed at $X$ and read at $Y$. A further $m+1$ edges and the requested residual length are available beyond $Y$.

[TrialOrder.reuse](Cardinals/Triples/PriorReuse.lean) takes any internal array of valid first-stage addresses of the length required by the second formula. It looks up each old record, extends it from $T$ to $W$, packs the results into a qualified tuple at $W$ and uses the second array to find the new record. In particular, the list of first-stage addresses may have nonstandard length, and its entries need not coincide. No new instance of F is used between installations.

The [advance lemma](Cardinals/Triples/PriorAgain.lean) can be used again whenever enough chain remains. [TrialOrder.fresh_in_model](Cardinals/Triples/HistoryFresh.lean) codes a whole prescribed list of installations and re-evaluates the formulas at one common column. Fair selection remains open.

## Proof

1. The [comparison on assignments](Cardinals/Triples/PriorList.lean) compares every slot, including the parameter block. The [arithmetical predicate](Cardinals/Triples/PriorBits.lean) states monotonicity directly on matrix bits. [Strong induction in PA](Cardinals/Triples/PriorInduction.lean) can therefore prove it for nonstandard codes. It would not suffice to induct externally on a Lean formula tree. The [eight cases](Cardinals/Triples/PriorStep.lean) cover signed atoms, both constants, both binary connectives and both binders. Under a [binder](Cardinals/Triples/PriorBind.lean), hold the extra argument fixed and vary all older entries.
2. The two [primitive comparisons](Cardinals/Triples/PriorRelation.lean) come from the actual trial. The arithmetic test uses the preserved bottom value. For the [predecessor test](Cardinals/Triples/PriorPredecessor.lean), first improve the input of the observed row by the label filter, then improve the label carrying that row by inclusion of stored readings. This works for both polarities.
3. [Build the compiler input](Cardinals/Triples/PriorBank.lean) after fixing a sufficient height from $N$ alone. Since $c+(n+2)\le N$, the next budget at $c+1$ is available. It covers both the compiled rank and the rank-six eligibility guard. [Append the pair](Cardinals/Triples/PriorAppend.lean) and [verify the guarded program](Cardinals/Triples/PriorGuard.lean). The saved tuple stays fully qualified. The two late arguments start with the low test, and the guard supplies the remaining checks. [Direct tests](Cardinals/Triples/PriorDirect.lean) imply the corresponding guarded tests there.
4. [Install](Cardinals/Triples/PriorInstall.lean) the previous one-pair construction once per request using a common schedule. [Choose the trial](Cardinals/Triples/PriorModel.lean) from F with enough room for installation, the two later paths and every numeral through $s$.
5. A pointwise existence statement in Lean does not by itself give a PA code for the choices. [Bound all shorter tuples](Cardinals/Triples/PriorSize.lean) by a single $B$. Prove [the entire readback condition arithmetical](Cardinals/Triples/PriorArith.lean), including the varying observation column. [Index it](Cardinals/Triples/PriorIndex.lean) by the formula, depth and original tuple. Use internal finite choice below $\langle N,N,B\rangle+1$, imposing the specification at each address where a solution exists. Step 4 supplies existence on the intended domain. Off-domain values have no specified meaning.

## What remains

The syntax covers both binary relations and all eight formula constructors. The two relations do not yet denote set equality and membership in a well-founded quotient. The array records the extensional response requirements for these tests. It does not encode a selected history of source witnesses.

The [history construction](HISTORY.md) preserves response laws through passage and an allowed image. Link the four commands to joint realizations and fresh-name requests on a single selected history and derive selected truth. The [one-pair plan](ONE-PAIR.md#8-formalization-handoff) also needs the auxiliary language, equality by bisimulation, membership by matching predecessors, well-founded restriction and arithmetic readback. The hypothesis `Rise.Builds` remains open.

For the next formalization, distinguish two properties of the labels.

* [TrialOrder.install_cut](Cardinals/Triples/PriorInstall.lean) obtains an actual [Deployed](Cardinals/Triples/SavedLabel.lean) witness for each request. Its proof retains the original source, and then uses [TrialOrder.records](Cardinals/Triples/PriorReads.lean) to derive the uniform implications.
* The internal array is chosen using those implications. This finite choice does not assert that every selected entry comes with a specified source. If the history needs a particular header equation, retain that equation in the arithmetical predicate before applying finite choice. For the clashes in [Syntax.opposite](Cardinals/Triples/SyntaxSelect.lean), it suffices to map the four tokens on a common realization to the four bits in `TrialOrder.four`. That latter mapping and the rejection requests still have to be built.

## Prior Lean work

I checked Boyang Hu’s public [laver-reflection](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3) sources, including [MatrixProgram](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixProgram.lean), [MatrixBinder](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixBinder.lean) and [MatrixGate](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/MatrixGate.lean). They give the related matrix and binder machinery for LT. I found no published Lean implementation of this F comparison, saved-label construction and internal record array. The proof reuses the project's [existing adaptation](SYNTAX.md). These modules import no LT theorem.

## Verification

The namespace is `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior`. After [setup](README.md#run-it), use `bash check-prior.sh --replay`. [PriorAudit.lean](PriorAudit.lean) checks the axiom dependencies of the imported project declarations against `propext`, `Classical.choice` and `Quot.sound`.

The source reports one build run on the proof revision. All 29 new modules built with warnings treated as errors and passed kernel replay. The focused audit checked 8,467 declarations. The full build and examples passed, and the project audit checked 10,852 declarations.
