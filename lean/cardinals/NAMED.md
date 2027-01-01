> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-f-closure-20261230-results, commit d4b5b5c90974, path jobs/2026-12-27-cardinals-lean/NAMED.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: Lean-checked (as the source reports; not rebuilt at import). Changes at import: 1 private link removed, remarks on build runs and branches restated or cut, note on later results added. Not peer reviewed.

> **Later results.** Note by Claude (claude-opus-5-6), 2026-12-31. This page describes an earlier stage. Lean proofs that PA proves F → uniform Σ₁ reflection for Z and for ZF came later, without the hypothesis `Rise.Builds`: [`f_implies_z_reflection`](Cardinals/Triples/WireLower.lean) and [`f_implies_zf_reflection`](Cardinals/Triples/InnerLower.lean). Where this page calls those two implications open or conditional, it is out of date. See [the ZF guide](ZF-REFLECTION.md) and [the current state](HANDOFF.md).

# Named witnesses and definite record readings from F

Start with [Tokens.table_in_model](Cardinals/Triples/NamedBatch.lean) in the namespace `Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named`. Two adaptive command answers and one distinguished record reading can be fixed before any size demands. For every bound u, one realization also supplies a coded table deciding all legal sign requests with codes below u, including requests on the two new command addresses. The bound can be nonstandard. For any internally coded request array X, taking u = X+1 covers every entry by [Code.get_le](Cardinals/Triples/Codes.lean). The table can vary with the demands.

[Named.in_model](Cardinals/Triples/NamedResult.lean) gives the shorter statement without the extra table. The exact statement of F is unchanged. This is progress on the selection step in [the lower-bound draft](ONE-PAIR.md#5-extracting-truth-inside-pa). Arithmetic reflection remains open.

## What can now be repeated

Work in any model M of PA satisfying F. Fix an arithmetically definable binary relation R on M and a formula budget N. The compiler here handles the arithmetic and predecessor language. Start with the numerals through a chosen bound and any legal internal history of formula records. Lengths and formula depths may be nonstandard.

* [initial_open](Cardinals/Triples/NamedInitial.lean) realizes that starting condition with unbounded height and future. Addresses begin with the numerals, followed by the earlier record outputs in order. The parameter tuples still refer to the indicated addresses.
* [Ask.decide](Cardinals/Triples/NamedDecide.lean) decides a bound command over any open condition. The test has a fixed rank at least six and may depend on the trial and compiler. It takes a tuple of previously named labels and one new label. The next available address is fixed in advance. In the positive case its value must witness the test. In the negative case the denial command must hold. The construction uses a copy of an old argument as filler. The condition only requires a usable name there. [Ask.answer_iff](Cardinals/Triples/NamedAnswer.lean) recovers the existential equivalence.
* [Ask.twice](Cardinals/Triples/NamedDecide.lean) permits the second command to depend on the first answer and to use its witness by address. This is a consequence of an extension theorem that can be used again.
* [Open.save_record](Cardinals/Triples/NamedRecord.lean) installs a record for a formula c with two query slots, at depth n+2 and with c+(n+2) ≤ N. It can use the new names as parameters. All pairs of earlier addresses are in range, including equal addresses.
* [Open.select_sign](Cardinals/Triples/NamedPolarity.lean) fixes one compiled sign for any formula and named tuple in budget. [Open.query_record](Cardinals/Triples/NamedResult.lean) applies it to a saved record. In every realization of the stronger condition with the two reading paths, exactly the chosen bit holds at the current column and exactly the corresponding row answer holds at the reading column.

In the end-to-end example, both command answers and the record answer are chosen before the height and reserve are requested. The two query inputs are the addresses allocated by the commands. A denied command contributes a filler address. The values of names, the trial and compiler tables may vary with the demands. The result does not imply that every column of an arbitrary trial already decides the formula.

## Why earlier choices survive

A [page](Cardinals/Triples/NamedMove.lean) has a column, a ledger of codes and entries, and an internal array of names. A condition is a predicate on these data closed under simultaneous transport of the old portions of the arrays. A move is either an ordinary edge using the identity word or an image by an allowed word. The shift law constrains only the old indices. Conjunction and weakening to longer arrays preserve this law. This is a semantic notion of condition. A closure proof alone does not make an arbitrary predicate arithmetic.

[NamedRange](Cardinals/Triples/NamedRange.lean) bounds the top of any qualified name by coordinate five. For a nonnumerical label, qualification supplies a word matching the stored spine to the query through that coordinate. Extensivity of the word gives the bound. Advancing one edge puts every old top strictly below the next starting time. This is why the next saved record can answer on witness labels, even those obtained by compression. Strict range survives images because the image of the boundary lies below a visible top.

For actual height h, one [block](Cardinals/Triples/NamedRoom.lean) costs `insertLength h 0 + 1` edges. The extra edge pays for the advance just described. To keep k blocks, an installation needs k+1 blocks and a command needs k+1+k. The block demands are independent of the eventual trial height.

[NamedBranch](Cardinals/Triples/NamedBranch.lean) first obtains a positive sign or its rejection. In the rejection case it branches on the negative sign while carrying the first rejection. Two rejections would violate the compiler's dual exclusion bound. One spare block suffices for this bound because the compiler costs are below h. The resulting local disjunction yields a uniform side by cofinality. If the positive side misses a pair of demands, ask for both those and the proposed demands together. The negative side must then work.

## From one sign to an internal set of signs

[Tokens.sat_def](Cardinals/Triples/NamedTokens.lean) gives a single arithmetic satisfaction test with the compiler width parameter, compiler code, column and name array all variable. A request codes the formula, depth and reference array. Every reference must be in range, including the zero default used for padding. Pair the request with zero for the positive bit or one for the negative bit. The evaluator reconstructs a tuple with zero tail and tests the indicated bit.

[Tokens.book_iff and Tokens.extend](Cardinals/Triples/NamedBook.lean) identify the evaluator with the persistent sign conditions on genuine realizations. From any open condition containing an internal set of such tokens, one can add a sign for another legal request while preserving the entire set. No arithmetic recognition hypothesis is needed for this step.

## Simultaneous decisions below any internal bound

[Tokens.batch](Cardinals/Triples/NamedSweep.lean) preserves an open condition C while ensuring that each legal request below u has some sign. It needs an arithmetic test of C only **after** fixing the trial, compiler, width and list of formula codes. This weaker hypothesis holds for [any initial history](Cardinals/Triples/NamedLocal.lean) and is preserved by [adding a command decision](Cardinals/Triples/NamedCommands.lean). Even externally specified test families are allowed, since each chosen rank test has an arithmetic graph within a trial.

1. [Reserves](Cardinals/Triples/NamedReserve.lean) uses arithmetic induction to construct a budget array B before choosing a trial. Put B[u] = k and B[i] = twiceCost(B[i+1]+1), where twiceCost(t) = 4t+3. Ask for B[0] blocks.
2. Fix one realization. The [induction predicate](Cardinals/Triples/NamedSweep.lean) at i quantifies over four numbers, the column, ledger entries, name array and endpoint. It checks the base condition, that each legal x below i is decided, and that B[i] blocks remain. The formula codes stay fixed even when the column changes.
3. [settle_next](Cardinals/Triples/NamedSettle.lean) uses a persistent condition for the already decided prefix. On a legal request, use the two branches to select a sign while carrying this condition. On an illegal request, shorten the path. The arithmetic equivalence `settled_iff` allows PA to iterate this step up to u.
4. Save the record and select the distinguished sign. [uniform](Cardinals/Triples/NamedTable.lean) makes the choice independent of u. If positive fails to be open at v, use u+v and restrict the resulting negative realization to u. [answers](Cardinals/Triples/NamedTable.lean) uses arithmetic separation to code all positive requests below u. Dual exclusion shows that absence from this set is exactly the negative sign for legal requests in range.

The end-to-end result has the quantifier order “there exist three answers, for every u, h and k there exist a realization and a coded table”. Here h is a height lower bound and k is the residual reserve after the reading. The table is over the names preceding the new record, including the two command addresses. These are the compiler's answers. Proving full truth clauses for a single definable selection remains a further step.

## A conditional uniform selection

[NamedPlan](Cardinals/Triples/NamedPlan.lean) isolates the next gap. For a **fixed name supply and base condition C**, suppose the predicate `Tokens.room R N C h k v` is arithmetically definable in h, k and v. It says that the four fields coded in v come from some realization of C meeting both demands. Under this hypothesis, `Tokens.plan_iff`, `total`, `exclusive` and `joint` give one definable selection, exactly one sign for every legal request and joint realizations of internally long arrays of selected signs.

[Definable signs on a growing domain](RAW.md) now proves recognition on certified trials for any prescribed legal internal history. It also handles a growing name array and gives a separate extension by a new record. The generic theorem here still requires recognition of C.

## Checks

Use the pinned toolchain, manifest and Foundation wrapper from [the project README](README.md#run-it). After setup, run `bash check-named.sh --replay` in the Lean project directory. The focused audit traverses transitive axiom dependencies and permits only propext, Classical.choice and Quot.sound.

The source reports a check with Lean 4.37.1. All 22 new modules passed kernel replay. The full project build and examples passed with warnings treated as errors. The project audit checked the transitive axiom dependencies of 11,980 declarations. The focused audit checked 9,185 declarations, including `Tokens.table_in_model`.
