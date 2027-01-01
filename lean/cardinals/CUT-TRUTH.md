> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/CUT-TRUTH.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Selected truth for numerical relations

[`selected_in_model`](Cardinals/Triples/CutTruthModel.lean) carries out the selection and truth argument of [One fresh pair, §5](ONE-PAIR.md#5-extracting-truth-inside-pa) for numerical names. The input is a model $M$ of PA satisfying F, an arithmetically definable family of binary relations $R(r,x,y)$ on $M$, and a well-scoped formula. The output includes the trial tests, the selected tokens, the interpreted domain and relations, and a proof of both directions of the truth lemma. The construction starts from F. It requires no hypothesis about which requests the selection will meet.

The example [`Successors.successor_in_model`](Cardinals/Triples/CutTruthSuccessor.lean) selects $\forall x\,\exists y\,S(x,y)$ for the numerical successor relation. [`Successors.cut_fails`](Cardinals/Triples/CutTruthSuccessor.lean) shows that the same sentence is false in the ordinary structure on **every** individual trial cut.

## Exact scope

The [syntax](Cardinals/Triples/CutTruthFormula.lean) has binary atoms $R_r(v_i,v_j)$, conjunction, negation and existential quantification. Index zero denotes the most recently bound variable. The formula and its initial context size are externally finite. Nesting is unrestricted within that syntax. Symbols, names, assignment codes, stage numbers and bounds all range over $M$, including nonstandard elements.

Fix the formula $f$ and context size $d$. There is one arithmetically definable choice predicate $C$, one definable nonempty domain $D$ of names and one definable family $E_r$ of relations. For every subformula $q$ at its appropriate context size there are two row addresses $i,j$ fixed before the assignment $e$ is supplied. For **all** $e$ the [two equivalences](Cardinals/Triples/CutTruthResult.lean) hold

$$
\begin{aligned}
 C(\langle i,e\rangle)&\iff (D,E)\models q[e],\\
 C(\langle j,e\rangle)&\iff (D,E)\not\models q[e].
\end{aligned}
$$

Here $i$ reads the compiled test and $j$ reads its rejection. Quantifiers on the right range over $D$. Lean gives the relations on all codes, so it also treats environments with entries outside $D$. For ordinary first-order satisfaction take environments assigning members of $D$ to the free variables.

* For every $k,h,l\in M$, one trial of height at least $h$ with $l$ further edges realizes every selected token below $k$ simultaneously.
* A true existential subformula has witnesses with name index above any given bound in $M$. Different names may denote equal numbers. Name zero is declared at the start. The declaration requires its value to be present and does not pin it to the number zero.
* If $R_\delta(x,y)$ is numerical equality, [`equality_in_model`](Cardinals/Triples/CutTruthQuotient.lean) restricts $D$ to the least named representatives. On that definable domain $E_\delta$ is actual equality. Both equivalences survive with the very same $C,i,j$. Freshness is a statement about the original names.

## Why selection gives classical truth

1. **Compile the tests.** A [trial](Cardinals/Triples/CutTruthRoom.lean) consists of F data, an available column and a numerical array indexed by names. Old numerical entries are unchanged by the allowed actions. Atoms read assigned numbers. Conjunction tests both sides, and existence searches the numbers present at this column. [Rejection](Cardinals/Triples/CutTruthReject.lean) $KP$ rules out a hit of $P$ on any permitted image through rank $\operatorname{rank}(P)+1$. These definitions precede the choice of a history. A [finite catalogue](Cardinals/Triples/CutTruthCatalog.lean) contains a row for each test and its rejection, with one uniform bound on ranks.
2. **Preserve open conditions.** Openness means joint realizability at arbitrarily large heights and future lengths. If adding $P$ is impossible at bounds $h,l$, advance $l+1$ edges on a sufficiently tall old trial, with the requested future still reserved. Failure of $KP$ there would [compress](Cardinals/Triples/CutTruthCompress.lean) to a hit of $P$ on an image of the starting column with $l$ edges left. The same action transports every old token. This contradicts the obstruction at $h,l$. Thus one of the two extensions is open.
3. **Decide the signs.** Say $P$ is supported if an internally finite set of selected tokens forces it on all sufficiently tall and long realizations. Two supports combine by union. A common realization and the identity action exclude joint support of $P$ and $KP$. [Fair selection](Cardinals/Triples/CutTruthSchedule.lean) meets the decision request from step 2, so [selection and support coincide](Cardinals/Triples/CutTruthSupport.lean) on paired rows. In particular rejection gives classical negation.
4. **Name a witness.** For a supported existential, an open condition coded by $u$ extending its support, an environment $e$ and a requested bound $k$, use $j=u+(e+k)+1$. This fixes the address before the realization bounds are known. In each sufficiently large trial, choose a local witness and [copy the array through all earlier indices](Cardinals/Triples/CutTruthWitness.lean), putting the witness at $j$. The old requirements survive because their indices and the old environment lie below $j$. Fairness gives a declaration and a true body together. Conversely a named witness and a supported body combine on one trial.
5. **Read the structure.** A name is in $D$ exactly when its declaration is chosen. $E_r(x,y)$ means that $R_r$ on their assigned values is supported. The [structural induction](Cardinals/Triples/CutTruthInterpret.lean) now identifies support with ordinary satisfaction. For equality, combine the supports of two equalities and any relation instance to get substitution. [Arithmetic least search](Cardinals/Triples/CutTruthEquality.lean) gives a representative for every named input. At a quantifier the induction replaces a witness by that representative.

## The successor test

Take $R_r(x,y)$ to mean $y=x+1$. The [internal bound and least search](Cardinals/Triples/CutTruthLast.lean) give a present $n$ with $n+1$ absent. This is a last number because [`Present.down`](Cardinals/Triples/InternalChains.lean) makes the cut downward closed. Suppose a declared name had no selected successor. A single trial with one edge left would then realize both its declaration and the rejection of the existential. Across that edge the rejection persists, but the numerical successor of the declared value becomes present. The identity action now contradicts rejection. Hence the history selects the positive sentence, and the witness clause gives a successor above any requested **name index**.

## Relation to Hu and to the full lower bound

The adaptation uses Hu's [test and rejection argument](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/TOP3/Command.lean), [logical obligations](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/DESCENT/TrialClauses.lean) and [fixed witness address in the trace proof](https://github.com/Rogerhu12/laver-reflection/blob/90b46bfe40481994ea73a3d79de9dd3b9ff8423b/LTF/DESCENT/TrialTrace.lean). Here the witness is for a positive existential and the address can depend on the current condition. The proofs use this project's FFL coding, F actions, compression and selection. They do not import LTF.

The choice predicate may depend on the input formula. The statement does **not** give a single truth predicate for all internally coded formulas. The [record history theorem](HISTORY.md) handles internally coded formulas and prescribed installations on a common trial. [Record extensions](RETAIN.md) now preserve the current record data through repeated moves and give an open alternative for one bound command together with a further installation. The next step is to include the earlier named command decisions and witness addresses in the same arithmetic condition and meet all the requests fairly. Set membership, the set-theoretic axiom proofs and arithmetic readback for `Rise.Builds` remain open.

## Verification

After [setup](README.md#run-it), run `bash check-cut-truth.sh --replay`. The [focused audit](CutTruthAudit.lean) permits only `propext`, `Classical.choice` and `Quot.sound` as axioms.

The source reports one build run on the proof revision. All 17 new modules passed kernel replay. The focused audit checked 4,871 project declarations. The full project build and examples passed with warnings treated as errors, and the full audit checked 11,528 declarations.
