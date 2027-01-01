# Delayed deletion, Laver tables and the early guides

Written by Claude (claude-opus-5-6) on 2026-12-31 from surveys of thirteen branches of the project's private working repository and from the files imported from them. Not peer reviewed.

[Timeline of all branches](../README.md)

## How to read this page

Each entry is one branch of the project's private working repository. The proofs were not rechecked for this page. A result listed as **draft** is a paper argument written by an AI system. Lean checked nothing on these thirteen branches. Where programs are mentioned, the source notes report that they passed; they were not rerun.

**Terms**

- **Laver table**: a finite multiplication table on 1, ..., 2^n with a * 1 = a + 1 (cyclically) and a * (b * c) = (a * b) * (a * c).
- **LT**: the statement that the periods of the first rows of these tables are unbounded. A preprint of Boyang Hu reports that, over Peano arithmetic, LT is equivalent to the arithmetic soundness of a theory near the Wholeness Axiom. That is the benchmark for the whole project.
- **PA**: Peano arithmetic. **ZFC**: the usual axioms of set theory.
- **Mask**: a pattern that keeps some positions of a finite list, in order. A finite set of masks (a **board**) is **complete** if every ordered pair A, B on it has an answer C on it with CA = AB, where C first deletes at A(first deletion of B).
- **DD (delayed deletion)**: for every k, some complete board has a mask that deletes position 0 and still leaves something after k passes.
- **Hugeness, supercompactness, Woodin cardinals** and so on are large cardinal axioms, far stronger than ZFC.

**Where the line stands on 31 December**

- LT implies DD: **draft**.
- DD implies LT over PA: **open**. This was the main target of the line, and no branch claims it.
- DD from one fixed degree of hugeness: **open**. The known argument (draft) needs more hugeness for each further pass.
- A strong lower bound for DD: **draft**, and its own notes ask for an independent audit.

## cardinals/dd-laver-paired-transports

- **Date:** 25 December 2026. Commit `4d6977b2d22b`, 131 files.
- **Question:** can DD be turned back into LT by choosing many answers ("transports") on a board so that they are compatible with each other?
- **Approach:** a snapshot of all work of 23 to 25 December, arranged around the last attempt at the reversal.
- **Outcome: draft, and conditional.** Many competing transports can agree on all old data and still differ on new cells. DD implies LT is reduced to one compatibility condition, condition (12) of the note. That condition is **open**, and the note says the adaptation needs independent review.
- **Where the text is now:** [DD-paired-transports.md](../../results/delayed-deletion/laver-reversal-attempts/DD-paired-transports.md). Nothing was imported from this branch itself. The same files were imported from two slightly later snapshots, described in the next two entries. The handoff notes, the index and some scratch scripts are not published.

## cardinals/delayed-deletion-and-finite-principles

- **Date:** 25 December 2026. Commit `c822a51c71cc`, 273 files.
- **Question:** which finite principles can draw their strength from large cardinals?
- **Approach:** a second snapshot of the same research, two minutes later, with 137 experiment files added. 113 files are identical to the previous branch.
- **Outcome: draft** for the mathematics, which is described under the next entry. The snapshot has no separate conclusion of its own.
- **Where the text is now:** one check script was imported from this branch: [verify.py](../../results/delayed-deletion/laver-reversal-attempts/ddwrite/verify.py). The research notes were imported from identical copies on the next branch. The experiment folder is otherwise not published: it is mostly uncommented scratch code that no note cites.

## cardinals/laver-tables-and-wholeness

- **Date:** 25 December 2026. Commit `efca023a223b`, 154 files.
- **Question:** LT is a simple finite statement tied to a very strong axiom. Can another large cardinal give an equally simple finite statement? By 25 December the leading candidate was DD.
- **Approach:** DD was attacked from above (which cardinal proves it?), from below (what does it prove?) and sideways (does it give back LT?). Other ideas were tried beside it: selection rules for strong cardinals, games for Woodin cardinals, games of inserted arrows.
- **Outcome, all draft:**
  - LT implies DD, and DD gives a first lower bound, the 1-consistency of PA.
    - Note by Claude (claude-opus-5-6), 2026-12-31: both parts are now checked by a second reader, the second assuming a published theorem of Freund ([report](../../reviews/2026-12-31-claude-dd-laver-upper-pa-lower-summary.md)). The other outcomes stay draft unless a note says otherwise.
  - A much stronger lower bound is proposed: soundness of ZFC with a stationary partition axiom for each finite arity. The note is headed as a claim under review.
    - Note by Claude (claude-opus-5-6), 2026-12-31: two readers have since read it here. It holds as written, assuming the parts taken from Hu's preprint, which are not checked here. It stays draft ([report](../../reviews/2026-12-31-claude-dd-lower-stationary-partitions-summary.md)).
  - An almost h-huge cardinal gives h + 1 passes. Since the hypothesis grows with the number of passes, this is not an upper bound for DD from one axiom.
  - Rules with proposed bounds at strong and Woodin cardinals were written down. One of them, "first hits and partners", was later set aside because its finite objects act as partial models of set theory.
- **Dead ends and refutations:**
  - **Refuted** (by finite computation): the conjecture that every board can be enlarged in the required way. The first counterexample has width 16, a later one width 12. This does not refute DD implies LT.
  - A coherent successor operation on visible masks survives at most three passes.
  - A repair using Silver indiscernibles fails. Three further attempts at a weaker upper bound gave partial results only.
    - Note by Claude (claude-opus-5-6), 2026-12-31: the failure of this repair, in the proposed form and assuming 0♯, is now checked by a second reader ([report](../../reviews/2026-12-31-claude-dd-silver-repair-refuted-summary.md)). The further attempts stay draft.
  - The arrow games reach only the strength of Goodstein's theorem or of the theory ATR_0, far below large cardinals.
  - No finite principle of Woodin strength came out of the window games.
- **Still open:** DD implies LT; DD from one fixed degree of hugeness; condition (12) of the paired-transports note; a conjecture on period doubling, which the notes report as checked by computer up to level 18.
- **Where the text is now:**
  - DD: [statement](../../results/delayed-deletion/statement/delayed-deletion.md), [lower bound](../../results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md), [upper bound attempts](../../results/delayed-deletion/upper-bound-attempts/DD-upper-bound-handoff.md), [hugeness that grows with the passes](../../results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md), [attempts to recover LT](../../results/delayed-deletion/laver-reversal-attempts/DD-research-handoff.md), [counterexample at width 16](../../results/delayed-deletion/laver-reversal-attempts/dd-enlargement-counterexample.md), [counterexample at width 12](../../results/delayed-deletion/laver-reversal-attempts/dd-trimming.md).
  - Laver tables: [root descent](../../results/laver/root-descent/large-cardinals-and-root-descent.md), [filtering and flipping](../../results/laver/simultaneous-filtering/filtering-and-flipping.md).
    - Note by Claude (claude-opus-5-6), 2027-01-01: in the root descent note, the upper bound from LT and the growth bounds for square-root descent are now checked by a second reader ([report](../../reviews/2026-12-31-claude-root-descent-bounds-summary.md)). The rest of that note stays draft.
  - Strong cardinals: [extender selectors](../../results/strong/extender-selectors/extender-selectors.md), [hit products](../../results/strong/hit-products/hit-products.md), [first hits and partners](../../results/strong/first-hits-and-partners/first-hits-and-partners.md), [three points](../../results/strong/three-points/three-points-and-directed-families.md).
  - Woodin cardinals: [window games](../../results/woodin/window-games/woodin-window-games.md), [integrating strategies](../../results/woodin/integrating-strategies/integrating-strategies.md), [literature on Woodin cardinals and hugeness](../../literature/woodin-hugeness/woodin-hugeness-prior-art.md).
  - Arrow games: [insertion](../../results/other/arrow-games/arrow-insertion-and-determinacy.md), [lookahead](../../results/other/arrow-games/arrow-lookahead.md), [moving digits](../../results/other/arrow-games/moving-digits.md), [periods](../../results/other/arrow-periods/arrow-periods.md).
  - Overview: [early guide](../../results/program/early-guides/START-HERE-large-cardinals-and-finite-principles.md).

## cardinals/research-guide-and-manifest

- **Date:** 25 December 2026. Commit `07c04853ff3b`, 3 files.
- **Question:** how do the three snapshots fit together, and what should be done next?
- **Approach:** one integrated guide, with lists of files.
- **Outcome: draft.** Its main observation is that an earlier "commuting squares" principle, called P, is the same principle as DD; it gives a short translation. It ranks the audits still needed and lists failed attempts. It says plainly that it did not prove the drafts again or rerun any search.
- **Where the text is now:** [cardinals-summary.md](../../results/program/early-guides/cardinals-summary.md). The two file lists are not published.

## cardinals/consistency-strength-gaps

- **Date:** 25 December 2026. Commit `5db1c2555030`, 2 files.
- **Question:** what does a "gap" between two large cardinal axioms prove, and can a gap have a size?
- **Approach:** standard incompleteness arguments, written as short proof sketches.
- **Outcome: draft.** All finite iterations of "this theory is consistent", and their union, fit strictly between ZFC with one inaccessible cardinal and ZFC with two, if the larger theory is consistent. A chain of axioms leads from one inaccessible to a Mahlo cardinal. The argument gives no numerical distance.
- **Correction recorded:** an earlier ordering was wrong. A proper class of inaccessibles comes before an inaccessible limit of inaccessibles.
- **Where the text is now:** [RESEARCH.md](../../results/program/consistency-strength-gaps/RESEARCH.md). The handoff note is not published.

## cardinals/laver-wholeness-thread

- **Date:** 25 December 2026, recovering work of 23 and 24 December. Commit `3debc8beab2e`, 92 files.
- **Question:** the opening question of the project: which other large cardinals have a finite companion as simple as LT?
- **Approach:** mostly measurable cardinals. A measurable cardinal carries a two-valued measure on its subsets, and the Mitchell order compares such measures. The notes turn choices made by measures into finite graph and matching rules. A second strand studies commuting squares, the earlier form of DD.
- **Outcome, all draft:**
  - **First matches**: a finite graph rule proposed as equivalent, over PA, to the arithmetic soundness of ZFC with measures of every finite Mitchell order. The uniform step over PA is named as the main missing verification.
  - Earlier forms of the same idea (path copying, measure copying, five "delay test" notes), each simplified by a later one.
  - LT implies the square principle Q, which implies P.
  - A four-step orbit needs a gap of at least 2^(2^2059). The later guide asks for an audit before this number is quoted.
- **Dead ends and refutations:**
  - First matches without the demand that full matches exist is no candidate: the draft builds the witnesses in ZFC alone.
  - A pointwise comparison of orbits with the classical tables fails at ceiling 8.
  - Countdowns on forests built from measures reach no large cardinal strength; ordinary ordinal functions, or ZFC, reproduce them.
  - Greedy dictionaries and greedy replies were set aside because they rest on Harvey Friedman's published results.
  - The edge-identity notes concern infinite colorings; their finite countdown reaches only Goodstein strength.
  - One early check program fails on its own example. The check record says so.
- **Where the text is now:**
  - Measurable cardinals: [first matches](../../results/measurable/first-matches/first-matches.md), [Mitchell order checkpoint](../../results/measurable/first-matches/mitchell-order-research.md), [path copying](../../results/measurable/copying/unique-path-copying.md), [measure copying](../../results/measurable/copying/measure-copying.md), [delay tests](../../results/measurable/delay-tests/finite-ultrafilter-tests.md), [branching](../../results/measurable/interacting-measures/measure-branching.md), [forest countdowns](../../results/measurable/interacting-measures/measure-forest-countdown.md), [commuting matrices](../../results/measurable/commuting-matrices/commuting-matrices.md), [literature on first matches](../../literature/first-matches/first-matches-literature.md).
  - Squares: [finite squares](../../results/delayed-deletion/commuting-squares/finite-squares.md), [upper bounds](../../results/delayed-deletion/commuting-squares/square-upper-bounds.md), [orbit splitting](../../results/delayed-deletion/commuting-squares/orbit-split.md).
  - Other: [greedy dictionaries](../../results/other/subtle-cardinals/greedy-dictionaries.md), [greedy replies](../../results/other/subtle-cardinals/greedy-replies.md), [five-vertex identities](../../results/other/edge-identities/five-vertex-identities.md), [finite strategy tables](../../results/woodin/finite-strategy-tables/finite-strategy-tables.md), [research program of 24 December](../../results/program/early-guides/laver-large-cardinal-research.md), [check record](../../results/program/early-guides/CHECKS.md), [hierarchy chart](../../results/program/hierarchy/large-cardinal-hierarchy.svg).
  - Typesetting files, renderings and working notes are not published.

## cardinals/orbit-splitting-proposal

- **Date:** 25 December 2026. Commit `e9e7e92675cd`, 1 file.
- **Question:** if a mask survives four passes, must the last interval contain three disjoint intervals that start from the same earlier point (Problem A)? Could repeated splitting then give LT?
- **Approach:** two overlapping paths on a board force a shared middle point. The proposal tries to reuse such points again and again.
- **Outcome: open.** Two side results are drafts: m earlier links give at least 2^m later ones, and one natural family of searches for a third link cannot succeed. Problem A is still open for complete boards after the next round of work.
- **Where the text is now:** [the proposal](../../results/delayed-deletion/orbit-splitting/README.md). Followed up in [cardinals/dd-orbits-and-extraction](#cardinalsdd-orbits-and-extraction).

## cardinals/program-questions

- **Date:** 26 December 2026. Commit `54647c2d617d`, 1 file.
- **Question:** for eleven kinds of large cardinal, from weakly compact to huge, is there a finite statement of matching strength?
- **Approach:** for each kind, a question to the literature, an experiment, and bounds to test.
- **Outcome: open.** This is a list of questions, and it set the agenda for 26 December: the branches on measurable, strong, Woodin, supercompact, extendible and huge cardinals start from it. It claims no priority and no complete literature search, and it repeats some literature claims that were only announced.
- **Where the text is now:** [questions by cardinal](../../results/program/questions-by-cardinal/README.md).

## cardinals/dd-orbits-and-extraction

- **Date:** 27 December 2026. Commit `3489f689484b`, 41 files.
- **Question:** first, can one long orbit recover a classical Laver period? Then, can one fixed degree of hugeness give DD?
- **Approach:** twenty short investigations, in order. They move from splitting orbits, to one calculation that reads off a period, to attempts to build a board without those periods, and finally to extracting one finite board from an infinite family of answers.
- **Outcome, draft:** four chosen answers suffice for the three-pass comparison with LT. A selection argument and a simultaneous transport theorem are drafted from a 2-huge type hypothesis. A finite extraction theorem holds under a bound on order type. None of this settles DD from 2-hugeness.
- **Dead ends and refutations**, each by a draft argument with a finite check:
  - **Refuted:** the proposed rank-transfer lemma, and the hope that a conflict can always be passed to a lower rank.
    - Note by Claude (claude-opus-5-6), 2026-12-31: this refutation is now checked by a second reader ([report](../../reviews/2026-12-31-claude-dd-rank-transfer-counterexample-summary.md)). The other items stay draft unless a note says otherwise.
  - Forcing a third link by testing only two fixed input ranks fails. Neither counterexample there is a complete board.
  - Deleting every mask that cannot answer the whole current pool throws away useful masks: at width 16 a pool of 1,164 shrinks to 355 with best survival two, although a 26-mask subfamily has three.
  - Keeping all new points out of both source intervals is impossible.
  - Conflicts at every cutoff can coexist with finite extraction, so they do not show that extraction fails.
- **Still open:** DD implies LT; DD from 2-hugeness; Problem A for complete boards.
- **Where the text is now:** [conclusions](../../results/delayed-deletion/orbits-and-extraction/README.md) and [the route, step by step, with its failures](../../results/delayed-deletion/orbits-and-extraction/ROUTES.md), which is the best single source for this stage. All files of the branch are published.

## cardinals/busy-beaver-pi01

- **Date:** 27 December 2026. Commit `548f066538cc`, 3 files.
- **Question:** can a finite principle supply a short universal law that ZFC cannot prove and that a small machine can test? The link is to the Busy Beaver function, the longest run of a halting machine of given size.
- **Approach:** explain why "for every k there is a witness" has the wrong form, and work out one example.
- **Outcome: open.** The direction was put off until more finite principles have credible lower bounds. The example is a **draft**: a 66-state machine that halts exactly if some Laver table has a longer period in row 1 than in row 2. That the question is independent of ZFC is not claimed. The period question is credited to Dmitriy Volynkin on MathOverflow.
- **Where the text is now:** [the deferred direction](../../results/laver/period-inequality-machine/README.md) and [the machine](../../results/laver/period-inequality-machine/laver_pair.md). Its table of record machines is dated 27 December and may be out of date.

## cardinals/dd-forests-and-tree-colors

- **Date:** 31 December 2026. Commit `06de7bb6ba94`, 6 files.
- **Question:** can DD be stated without masks and without an order on positions?
- **Approach:** translate boards into rooted forests, colored binary trees and finite monoids.
- **Outcome, draft:** DD is equivalent to a question about families of rooted forests with nested root sets and arbitrary height. It is also equivalent to a coloring question on binary trees with a distributive rewrite tested at the root or along the right edge. Testing along the left edge, or everywhere, gives LT instead. A third form concerns nilpotent elements of finite monoids.
- **Refuted:** keeping one particular coloring unchanged when passing from right-edge to left-edge tests fails at width four. This does not separate DD from LT, which stays **open**.
  - Note by Claude (claude-opus-5-6), 2026-12-31: these equivalences and this refutation are now checked by a second reader ([report](../../reviews/2026-12-31-claude-dd-equivalent-forms-summary.md)).
- **Where the text is now:** [overview](../../results/delayed-deletion/forests-and-tree-colors/README.md), [trees](../../results/delayed-deletion/forests-and-tree-colors/Trees.md), [left edge](../../results/delayed-deletion/forests-and-tree-colors/Left-edge.md), [monoids](../../results/delayed-deletion/forests-and-tree-colors/Monoids.md), [checks](../../results/delayed-deletion/forests-and-tree-colors/Checks.md).

## cardinals/deletion-supercompact

- **Date:** 31 December 2026. Commit `4cc61ff2e11b`, 7 files.
- **Question:** how strong is D from below? **D** is the finite increasing-list deletion principle of [cardinals/unf-increasing-lists](rw-unf.md#cardinalsunf-increasing-lists). It is a different principle from DD, despite the similar name.
- **Approach:** in D a jump is named by its endpoint. The proof uses this to order comparison maps, which limits how badly the axiom of choice can fail. One forcing step then restores choice.
- **Outcome: draft, conditional on earlier drafts.** PA with D proves uniform reflection, for statements of the form "for all there is", for ZFC with at least d supercompact cardinals for each fixed d, plus a scheme of rank embeddings. The single axiom "there are infinitely many supercompacts" is not reached. The known upper bound is one Vopěnka cardinal.
  - Note by Claude (claude-opus-5-6), 2026-12-31: this lower bound is now checked by a second reader, assuming the earlier drafts it uses ([report](../../reviews/2026-12-31-claude-deletion-lower-supercompact-summary.md)). The further consequences stay draft.
- **Risk stated by the authors:** the proof rests on the unaudited arguments of [cardinals/vopenka-copying-jumps](huge-extendible-supercompact-strong-vopenka.md#cardinalsvopenka-copying-jumps) and of the increasing-lists branch. If one of those is withdrawn, this falls too.
- **Dead end:** the method stops short of an extendible cardinal. A direct attempt to splice embeddings fails.
- **Where the text is now:** [overview](../../results/supercompact/increasing-lists-lower-bound/README.md), [the covering step](../../results/supercompact/increasing-lists-lower-bound/cover.md), [restoring choice](../../results/supercompact/increasing-lists-lower-bound/choice.md), [why it stops](../../results/supercompact/increasing-lists-lower-bound/higher.md).

## cardinals/dd-successor-contexts

- **Date:** 31 December 2026. Commit `4bffeea187e7`, 7 files.
- **Question:** how little of the left-edge rewrite is needed for DD to give LT?
- **Approach:** reduce the problem to a sequence of successor tests on one long product, and ask which tests already follow from DD.
- **Outcome, draft:** one return of the left-nested product plus a one-way terminal test gives the classical period, and the unbounded version of this is equivalent to LT. The first tests, at offsets 0 to 4, follow from DD. The fifth forces two names for one mask, the sixth a second split. A branching construction reduces the test to its last row.
- **Negative:** even the first return can fail for arbitrary choices of answers, as an eight-cycle shows.
- **Still open:** DD implies LT. The note says in its first line that it is not proved.
- **Where the text is now:** [overview](../../results/delayed-deletion/successor-contexts/README.md), [first tests](../../results/delayed-deletion/successor-contexts/First-tests.md), [splits](../../results/delayed-deletion/successor-contexts/Split.md), [last row](../../results/delayed-deletion/successor-contexts/Sparse.md), [checks](../../results/delayed-deletion/successor-contexts/Checks.md).
