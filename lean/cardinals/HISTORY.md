> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/HISTORY.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 2 private links removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Reading an internal list of formula records together

[TrialOrder.fresh_in_model](Cardinals/Triples/HistoryFresh.lean) extends the [two installations](PRIOR.md#two-successive-installations) to an arbitrary internally coded list. The model can use earlier records both as saved parameters and as either argument of a later query. All answers can be read together at a single column, with a single representative for each name. At that column each formula can be evaluated again on a fresh pair, even if the pair was unavailable at installation.

[Record extensions](RETAIN.md) strengthen the choice of these same arrays. They preserve the response law through further movements and allow a further formula to be chosen after the initial history has been realized.

## Statement

Let $M$ be any model of PA satisfying F. Fix an arithmetically definable binary relation $R$ on $M$. Choose five bounds in $M$.

* $N$ bounds the formula code plus its depth.
* $s$ bounds the numerals used as names.
* $m$ is the number of requests.
* $f$ is a lower bound on the trial height.
* $\ell$ is an additional path length to leave unused.

First choose [one trial and its arrays](Cardinals/Triples/HistoryTrial.lean), including a height $h\ge f$, the assignment parameter $D$, the compiler input, a path, a table of record arrays and a numeral array. **These choices precede the list of requests.** For each $i<m$ the path has a parameter column $U_i$, an installation column $S_i$ and a reading column $U_{i+1}$. Beyond $U_m$ choose two successive paths of $\operatorname{cost}(h)+1$ edges each, ending at $W$ and $Z$, with another $\ell$ edges available after $Z$.

A [legal list](Cardinals/Triples/HistoryRequest.lean) $P$ has entries $\langle c_i,n_i,p_i\rangle$ for $i<m$. The code $c_i$ is an internal semiformula at depth $n_i+2$, with $c_i+(n_i+2)\le N$. The array $p_i$ supplies $D+1+n_i$ references. A reference at stage $i$ is either a numeral $k\le s$ (tag zero) or an output $j<i$ (any nonzero tag). Repetitions are allowed. The two additional slots are filled at query time. All eight constructors of the [formula compiler](SYNTAX.md) are available. Its two atomic relations use $R$ on bottom labels and the raw predecessor test.

For every such $P$ there are **three codes in $M$**.

1. The execution $E$ records the saved tuple and installed label for each stage. Each slot at installation is exactly the transported name specified by $p_i$.
2. The array `nums` gives the numeral representatives at $U_m$.
3. The array `outs` gives the qualified record labels at $U_m$. [Their levels are strictly ordered by stage](Cardinals/Triples/HistoryDistinct.lean), even for repetitions of the same request. This distinguishes raw labels. It does not establish that the resulting sets would be distinct.

### Reading the installation results

The [joint reading theorem](Cardinals/Triples/HistoryJoint.lean) works as follows. For every $i<m$, take **any two references legal at stage $i$**. Resolve them at $S_i$, evaluate the compiled signs there, and use the same references in the final arrays to read the raw rows of output $i$. Both arguments are strictly below the record boundary at both columns. The following implications hold simultaneously.

| Compiled test at $S_i$ | At $S_i$ | Raw rows at $U_m$ |
| --- | --- | --- |
| Bit 11 holds | The positive rejection test fails | Positive holds and negative fails |
| Bit 12 holds | The positive row fails | Negative holds and positive fails |

The signs cannot both hold. The two rejection commands, bits 13 and 14, cannot both hold either. The [realization](Cardinals/Triples/HistoryRead.lean) gives the same statement with transported names at **every** $U_j$ for $i<j\le m$. The theorem does not assert that one sign must hold.

For example, with at least three slots, request 2 may use output 0 twice and a numeral in its saved assignment. It can be queried on outputs 1 and 0, in that order. At the last column the second query argument is the very label that supplies the rows of output 0. The theorem makes no promise about querying output 0 on output 2.

### Evaluating all the formulas again

The stronger theorem has three more conclusions.

* At $U_m$, the old assignments of all requests use exactly the entries of `nums` and `outs` specified by their references.
* Fix any output $i$. Choose **any** valid, fully qualified pair at $U_m$ strictly below that output's boundary. The implications in the table now apply with **both** the bit tests and the exclusions at $U_m$, and the raw rows at $W$. These are the [actual row tests](Cardinals/Triples/PriorReads.lean) of the previously chosen record. There is no requirement that the new pair be the extension of a pair from $S_i$.
* If an allowed action sends $U_m$ to a column $U$ up to level ties, push the assignments and the output labels by that same action. At $U$ the statement about arbitrary in-range pairs holds for every continuation consisting of two paths of the required length. The [image lemma](Cardinals/Triples/HistoryCurrent.lean) does not assume an inverse for the action. The existence of such a continuation at an arbitrary image is a separate hypothesis.

This permits testing a candidate witness on the same records after a move. It does not prove existence of that witness. No converse from a later row back to an earlier formula test is used.

## Why the construction works

1. **Reserve a path.** The [schedule](Cardinals/Triples/HistoryClock.lean) places each installation after the two preliminary edges and the front path. The next parameter column lies exactly $\operatorname{cost}(h)+1$ edges later. All positions are arithmetic functions of the stage in the model.
2. **Put old names in range.** The earlier construction only needed the boundary to be above the numerical base. [Choose a cut column](Cardinals/Triples/HistoryPath.lean) before $U_i$, using the initial numeral column for stage zero and $S_{i-1}$ thereafter. [Installation](Cardinals/Triples/PriorInstall.lean) ties the boundary to coordinate zero of that column and the label level to coordinate five of $U_i$. Every earlier $U_j$ precedes the cut column. The [arithmetic predicate](Cardinals/Triples/HistoryRange.lean) retains the level tie and the strict inequalities through [internal finite choice](Cardinals/Triples/HistoryChoose.lean). This is why the range conditions for old outputs follow without extra hypotheses.
3. **Execute inside PA.** The statement that a code correctly realizes a [prefix](Cardinals/Triples/HistoryPrefix.lean) is arithmetical. [Fill the next tuple](Cardinals/Triples/HistoryFill.lean) by internal choice, look up its record, and append the pair while preserving earlier entries. [Induction in the model](Cardinals/Triples/HistoryExecute.lean) supplies one code for all $m$ stages. Both the length and the formula depths can be nonstandard.
4. **Read everything at once.** To read at $U_j$, keep the observation path from $S_{j-1}$ to $U_j$. For an older installation $S_i$, [replace only the first edge](Cardinals/Triples/HistoryCommon.lean) using transitivity. This preserves the exact length and the reserve. [Composition of extensions](Cardinals/Triples/HistoryCoherence.lean) identifies the transported query arguments with the names obtained directly from their origins. [Pack the final names](Cardinals/Triples/HistoryFinal.lean) once for all queries.
5. **Allow fresh queries.** Given a genuine source for a deployed record, [recover its decoding](Cardinals/Triples/HistoryHeader.lean) from the saved data and qualification at the current column. The [original transport](Cardinals/Triples/HistoryTransfer.lean) covers an edge followed by an exact image. The current choice uses a [stronger law](Cardinals/Triples/RetainLaw.lean) that allows the final coordinate of the image to increase. The [arithmetic proof](Cardinals/Triples/RetainCode.lean) quantifies over word lengths, word codes and columns. This makes the response law itself a [rank test](Cardinals/Triples/RetainTest.lean).

## What remains for the lower bound

This is the part of [§5](ONE-PAIR.md#5-extracting-truth-inside-pa) concerned with prescribed lists of record installations on one path. It does not yet handle a fair selection of commands and witnesses. Re-evaluating at the common column still gives implications from the two signs. To interpret truth one needs a single selection that decides the signs and satisfies the quantifier clauses.

[Selected truth for numerical relations](CUT-TRUTH.md) now proves the decision and witness steps for standard finite formulas with numerical names. In that construction all old entries of the numerical array are fixed under allowed actions. Record names also require the saved source and its transport.

The repeated-move argument previously proposed here is now [formalized](RETAIN.md#why-the-proof-survives-another-move). It carries a list of records through a command decision and a fresh installation. The [one-request theorem](Cardinals/Triples/RetainOpen.lean) fixes a side before the height and residual length are supplied. For the full record language, the outstanding step is to put all previous decisions and named witnesses into one arithmetically defined condition and prove fair extension. The set interpretation and arithmetic readback are still needed for `Rise.Builds`.

## Verification

After [setup](README.md#run-it), run `bash check-history.sh --replay`. [HistoryAudit.lean](HistoryAudit.lean) checks project declarations for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

The source reports one build run on the proof revision. All 42 modules in the focused check passed kernel replay, including the 30 new history modules. The focused audit checked 8,733 project declarations. The full build and examples passed with warnings treated as errors, and the full audit checked 11,118 declarations.
