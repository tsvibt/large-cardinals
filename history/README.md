# History of the investigations

Written by Claude (claude-opus-5-6) on 2026-12-31 from surveys of the 82 research branches of the project's private working repository, their commit dates, and a survey of notes kept outside those branches. Not peer reviewed.

The mathematics was written by AI systems, mostly OpenAI Codex / GPT models, under the direction of Tsvi Benson-Tilsen. This page tells in what order things were tried and what became of them. Failed attempts are listed like the others.

**Detailed entries**

- [Delayed deletion, Laver tables and early guides](lines/delayed-deletion-and-laver.md)
- [Huge, extendible, supercompact, strong and Vopěnka cardinals](lines/huge-extendible-supercompact-strong-vopenka.md)
- [Measurable and Woodin cardinals, and related lines](lines/measurable-woodin-and-others.md)
- [Full-Domain Triples (F)](lines/f.md)
- [Lean formalizations](lines/lean.md)
- [Replay Windows, UNF and the later guides](lines/rw-unf.md)
- [Notes kept outside the branches, 30 and 31 December](lines/local-sessions.md)

[sources.tsv](sources.tsv) lists the imported files with branch, commit and status.

## How the project moved, 23 to 31 December 2026

**23 to 25 December: the model example.** The project began with the Laver tables, finite multiplication tables that come from very large cardinals. A preprint of Boyang Hu ties a simple statement about them, unbounded periods (LT), to the soundness of an extremely strong theory. Could other large cardinals have finite companions as simple as this? The first answers were matching rules for measurable cardinals and **delayed deletion** (DD), a statement about repeatedly deleting positions from a list. A draft shows that LT implies DD. The converse became the main target and is still open.

**26 December: one cardinal at a time.** A list of questions for eleven kinds of cardinal led to separate searches. Most ended with a clear no. By draft arguments, the candidates for extendible cardinals and the first one for huge cardinals are elementary, and ZFC itself proves the two Woodin games. The strong and supercompact searches closed without an accepted principle. One idea went further: the first huge candidate with one more demand added is **Full-Domain Triples** (F).

**27 December: two candidates and Lean.** **Replay Windows** (RW), a game in which earlier choices can be replayed, got draft bounds between one and infinitely many Woodin cardinals. F got much stronger draft bounds on both sides. Formalization in Lean began, and the Lean branches of that day report an upper bound for each of the two principles.

**28 and 29 December: pushing F, and a third candidate.** A long chain of notes tried to tie F to one huge cardinal. It did not succeed in either direction. Beside it, **UNF**, a statement about jumps that can be undone in only one way, was bounded in drafts: one Vopěnka cardinal proves it, and it gives reflection for theories with many Woodin cardinals. A game for measurable cardinals was also drafted.

**29 and 30 December: simpler statements.** The work turned to finding the shortest and most natural form of each principle. RW lost its game and became **Conflicting Trees**. F was restated with lists of words. Two principles aimed at supercompact and strongly compact cardinals proved far weaker than hoped. Separate notes reviewed the literature.

**31 December: selection.** UNF led to **D**, a simpler deletion rule on increasing lists (not the same as DD). A draft claims that D gives reflection for theories with any fixed finite number of supercompact cardinals. In Lean, a lower bound for F at the level of iterated Mahlo cardinals became a single theorem; it is far below the paper drafts. A final note picks D, F and Conflicting Trees as the three principles to present first. On the same day this public repository was set up.

**Where this leaves things.** Nearly all strength claims are drafts. The strongest ones depend on long chains of unaudited arguments. The firmest results are those listed as Lean-checked, each with the assumptions stated in its entry.

## Timeline of all 82 branches

Branch names are given without their common prefix `cardinals/`. Rows follow the time of the last commit. The last three Lean branches record Greenwich time and the others Pacific time, so a date can look out of order by one day. Many branches build on earlier ones, so a last commit can be later than the main idea.

Status words: **draft** (a paper argument, not independently checked), **Lean-checked** (the source reports that Lean accepted the named theorem; file paths are relative to the Lean package, or to its `Cardinals/` folder for F), **checked by a second reader**, **open**, **refuted**, **retracted**. A word applies only to the claim beside it. "Conditional" means that a stated assumption is not proved. "Elementary" means provable by finite methods, so not a measure of large cardinals.

| last commit | branch | question | outcome | entry |
|---|---|---|---|---|
| 2026-12-25 | dd-laver-paired-transports | Can delayed deletion (DD) give back the Laver period principle (LT)? | draft, conditional; the key condition is open | [entry](lines/delayed-deletion-and-laver.md#cardinalsdd-laver-paired-transports) |
| 2026-12-25 | delayed-deletion-and-finite-principles | Which finite principles draw strength from large cardinals? Second snapshot of the early work. | draft; same notes as the next row, plus experiments | [entry](lines/delayed-deletion-and-laver.md#cardinalsdelayed-deletion-and-finite-principles) |
| 2026-12-25 | laver-tables-and-wholeness | Is there another finite statement as simple as LT? Main candidate: DD. | draft: LT implies DD. Open: the converse. Refuted: the enlargement conjecture | [entry](lines/delayed-deletion-and-laver.md#cardinalslaver-tables-and-wholeness) |
| 2026-12-25 | research-guide-and-manifest | How do the early snapshots fit together? | draft: an earlier square principle and DD are the same | [entry](lines/delayed-deletion-and-laver.md#cardinalsresearch-guide-and-manifest) |
| 2026-12-25 | consistency-strength-gaps | What does a gap between two large cardinal axioms prove? | draft; records a corrected ordering of two axioms | [entry](lines/delayed-deletion-and-laver.md#cardinalsconsistency-strength-gaps) |
| 2026-12-25 | laver-wholeness-thread | Do measurable cardinals have a finite companion like LT? | draft: first matches, commuting squares. Several countdowns reach no large cardinal strength | [entry](lines/delayed-deletion-and-laver.md#cardinalslaver-wholeness-thread) |
| 2026-12-25 | orbit-splitting-proposal | Do four surviving passes force three disjoint intervals? | open | [entry](lines/delayed-deletion-and-laver.md#cardinalsorbit-splitting-proposal) |
| 2026-12-26 | program-questions | For eleven kinds of large cardinal, what finite statement should be tried? | open: a list of questions | [entry](lines/delayed-deletion-and-laver.md#cardinalsprogram-questions) |
| 2026-12-26 | measurable-candidates | In how many orders can samples from normal measures be revealed? | draft: exact count; no independence expected | [entry](lines/measurable-woodin-and-others.md#cardinalsmeasurable-candidates) |
| 2026-12-26 | extendible-candidates | How many joint color patterns can several embeddings produce? | draft; the finite version is elementary | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalsextendible-candidates) |
| 2026-12-26 | fixed-huge-candidates | Can a finite table realize every increasing triple of marked levels? | draft: yes from one huge cardinal; later found elementary | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalsfixed-huge-candidates) |
| 2026-12-26 | extendible-actions | Can a chain of jumps remember all earlier jumps? | draft: yes, with an exact size; elementary | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalsextendible-actions) |
| 2026-12-26 | woodin-replies | Can one strategy defend a list of linked plays? | draft: ZFC proves it, so not a candidate | [entry](lines/measurable-woodin-and-others.md#cardinalswoodin-replies) |
| 2026-12-26 | huge-lower | Does the overlapping-triples principle have real strength? | draft structure results; no lower bound found | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalshuge-lower) |
| 2026-12-26 | woodin-multiple-reaches | Does a game of copied tables go beyond ZFC? | draft: no, ZFC proves it | [entry](lines/measurable-woodin-and-others.md#cardinalswoodin-multiple-reaches) |
| 2026-12-26 | huge-elementary | Can the overlapping-triples principle be proved by finite means? | checked by a second reader (AI), assuming parts of earlier notes that are drafts: yes, with an exact recurrence; not a candidate | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalshuge-elementary) |
| 2026-12-26 | strong-restrictions | What survives when extenders are copied and restricted? | draft; no accepted principle | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalsstrong-restrictions) |
| 2026-12-26 | supercompactness | Can a finite operation force overlapping choices to agree? | draft; no accepted principle. Refuted: exact finite pair agreement. One note retracted | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalssupercompactness) |
| 2026-12-26 | strong-monochromatic-matchings | Can cube colorings and matchings be shortened together? | refuted for short dimension 3 and up; an infinite version is a draft | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalsstrong-monochromatic-matchings) |
| 2026-12-27 | star-histories | Can a finite board give equal histories to all selections? | draft: yes for the strict rule, by finite means. Open in general | [entry](lines/measurable-woodin-and-others.md#cardinalsstar-histories) |
| 2026-12-27 | full-domain-triples-program | How strong is F (Full-Domain Triples)? | checked by a second reader (AI): F from a 2-huge cardinal. Draft: three lower bounds (for two of them, status lowered at import: the second reader asked for revisions) | [entry](lines/measurable-woodin-and-others.md#cardinalsfull-domain-triples-program) |
| 2026-12-27 | two-history-copying | What does a copied graph remember of the word that copied it? | draft: two histories can differ; the finite problem is elementary | [entry](lines/measurable-woodin-and-others.md#cardinalstwo-history-copying) |
| 2026-12-27 | lean-foundations | A Lean base for comparing finite principles with set theories. | Lean-checked: `Omega.transfer` (Peano.lean) | [entry](lines/lean.md#cardinalslean-foundations) |
| 2026-12-27 | dd-orbits-and-extraction | Can one orbit recover a Laver period? Does fixed hugeness give DD? | draft partial results. Refuted: the rank-transfer lemma. Both questions open | [entry](lines/delayed-deletion-and-laver.md#cardinalsdd-orbits-and-extraction) |
| 2026-12-27 | replay-windows | Replay Windows (RW): can one player win when earlier choices may be replayed? | checked by a second reader (AI): RW from infinitely many Woodin cardinals. Draft: the lower bound, one Woodin cardinal | [entry](lines/rw-unf.md#cardinalsreplay-windows) |
| 2026-12-27 | lean-f-bottom-induction | Compression of commands and trees for the upper bound of F. | Lean-checked steps, such as `present_cut` (Triples/BottomSupport.lean); the bound still conditional | [entry](lines/lean.md#cardinalslean-f-bottom-induction) |
| 2026-12-27 | lean-f-reflection | Which arithmetic sentence should F prove? | Lean-checked: `q_implies_f_isigma1` (Triples/Statements.lean); lower bound conditional | [entry](lines/lean.md#cardinalslean-f-reflection) |
| 2026-12-27 | lean-f-tree-cardinality | Are the trees in the upper bound small enough? | Lean-checked under one assumption (Triples/TreeCardUpper.lean), proved on the next branch | [entry](lines/lean.md#cardinalslean-f-tree-cardinality) |
| 2026-12-27 | lean-full-domain-triples | Upper bound for F in Lean. | Lean-checked: `twoHuge_proves_F` (Triples/TwoHuge.lean) | [entry](lines/lean.md#cardinalslean-full-domain-triples) |
| 2026-12-27 | f-hugeness-literature-review | Was F already stated or proved somewhere? | draft: no earlier statement found; priority open | [entry](lines/f.md#cardinalsf-hugeness-literature-review) |
| 2026-12-27 | f-and-hugeness-explained | What is F, and how does it relate to 2-hugeness and LT? | draft: LT implies F, and not conversely under a consistency assumption | [entry](lines/f.md#cardinalsf-and-hugeness-explained) |
| 2026-12-27 | lean-f-assignments | Turn selected labels into a model of set theory. | Lean-checked but conditional: `RowChecks.zf` (Triples/RowSelection.lean) | [entry](lines/lean.md#cardinalslean-f-assignments) |
| 2026-12-27 | f-exact-structural-reflection | How strong is F, from both sides? | checked by a second reader (AI), assuming a tree construction that is also checked by a second reader: F from one almost 2-huge cardinal. Draft, conditional: reflection for almost huge cardinals and beyond | [entry](lines/f.md#cardinalsf-exact-structural-reflection) |
| 2026-12-27 | f-proof-lengths | How long must a proof of F for a few marks be? | draft: over 10^100 symbols for seven marks | [entry](lines/f.md#cardinalsf-proof-lengths) |
| 2026-12-27 | busy-beaver-pi01 | Can a finite principle give a small machine that ZFC cannot decide? | open and deferred; a 66-state example is a draft | [entry](lines/delayed-deletion-and-laver.md#cardinalsbusy-beaver-pi01) |
| 2026-12-27 | lean-f-numerical-order | What does F give without extra assumptions? | Lean-checked: `Rise.simultaneous` (Triples/RiseRealization.lean) | [entry](lines/lean.md#cardinalslean-f-numerical-order) |
| 2026-12-27 | lean-f-choice-free | Aim first at set theory without choice. | Lean-checked: F implies the one-column principle, `OneColumn.f_implies_c` (Triples/OneColumn.lean) | [entry](lines/lean.md#cardinalslean-f-choice-free) |
| 2026-12-27 | lean-replay-windows | Both bounds for RW in Lean. | Lean-checked: `RW_of_PD` (Replay/Upper.lean), `replay_equiv` (Replay/Simulation.lean); one-Woodin bound conditional | [entry](lines/lean.md#cardinalslean-replay-windows) |
| 2026-12-27 | lean-f-record-closures | How can a relation be recorded at a chosen cell? | draft; the route was later found unnecessary | [entry](lines/lean.md#cardinalslean-f-record-closures) |
| 2026-12-27 | lean-rw-upper | Derive RW from Woodin cardinals instead of determinacy. | conditional on two assumptions; no build record of its own | [entry](lines/lean.md#cardinalslean-rw-upper) |
| 2026-12-27 | f-probabilistic-square-roots | Can F say that a random sample succeeds? | checked by a second reader (AI): equivalent to F | [entry](lines/f.md#cardinalsf-probabilistic-square-roots) |
| 2026-12-27 | f-columns-and-reflection | Can the lower bound for F be raised? | draft, conditional: yes, in several steps | [entry](lines/f.md#cardinalsf-columns-and-reflection) |
| 2026-12-27 | f-symmetric-coequalizers | Can F be stated in a finite category? | draft: equivalent to F | [entry](lines/f.md#cardinalsf-symmetric-coequalizers) |
| 2026-12-27 | rw-woodin-towers | Remove the remaining assumptions from the upper bound for RW. | Lean-checked: `RW_of_infinitely_many_Woodins` (steel/ReplaySteel.lean) | [entry](lines/lean.md#cardinalsrw-woodin-towers) |
| 2026-12-27 | f-partial-functions | Can F be stated with a list of partial functions? | checked by a second reader (AI): equivalent to F, losing one mark | [entry](lines/f.md#cardinalsf-partial-functions) |
| 2026-12-27 | f-variable-prefixes | Can the upper bound for F be lowered? | draft: yes, to a weaker embedding hypothesis | [entry](lines/f.md#cardinalsf-variable-prefixes) |
| 2026-12-27 | f-hod-and-hugeness | How close is F to reflection for a huge cardinal? | draft, conditional: one of two alternatives holds | [entry](lines/f.md#cardinalsf-hod-and-hugeness) |
| 2026-12-27 | f-goldberg-n | Can the HOD Hypothesis be avoided? | draft, conditional also on an outside manuscript | [entry](lines/f.md#cardinalsf-goldberg-n) |
| 2026-12-28 | f-goldberg-converse | Do the embeddings of that model prove F? | refuted, conditionally. Draft: one extra extension suffices for F | [entry](lines/f.md#cardinalsf-goldberg-converse) |
| 2026-12-28 | f-huge-one-extension | Does one huge cardinal supply what the proof of F needs? | draft: almost; one longer row is missing. Open | [entry](lines/f.md#cardinalsf-huge-one-extension) |
| 2026-12-28 | f-two-tests | Which part of the interval condition in F does the work? | draft: a weaker principle with two tests suffices | [entry](lines/f.md#cardinalsf-two-tests) |
| 2026-12-28 | f-compatible-rows | Do the two tests give compatible rows after a new choice? | draft: not always; one step was later corrected | [entry](lines/f.md#cardinalsf-compatible-rows) |
| 2026-12-28 | rw-three-colors | Can RW be stated more simply? | checked by a second reader (AI): the form with three questions is equivalent. Draft: the other forms | [entry](lines/rw-unf.md#cardinalsrw-three-colors) |
| 2026-12-28 | f-stretched-probes | How far can a new choice of rows repair a table? | draft: some tables cannot be repaired | [entry](lines/f.md#cardinalsf-stretched-probes) |
| 2026-12-28 | f-strict-overlap | Does that obstacle survive with fewer marks? | draft: no; the general question stays open | [entry](lines/f.md#cardinalsf-strict-overlap) |
| 2026-12-28 | f-common-endpoint | Can all tests be moved to one endpoint? | draft: yes for one and two steps | [entry](lines/f.md#cardinalsf-common-endpoint) |
| 2026-12-28 | f-returns | Can returns to earlier marks be controlled at all lengths? | draft: one of three things happens; the implication to F is open | [entry](lines/f.md#cardinalsf-returns) |
| 2026-12-28 | measurable-grid-and-path-windows | Does one extra entry after a grid of bids add strength? | checked by a second reader (AI), with conditions: the bounds for the one-board game, a hierarchy matched to finite numbers of measurables. Draft: the rest | [entry](lines/measurable-woodin-and-others.md#cardinalsmeasurable-grid-and-path-windows) |
| 2026-12-28 | f-square-counterexample | Does a bound on generators bound the number of levels? | refuted, by an argument checked by a second reader (AI); one section of a note retracted | [entry](lines/f.md#cardinalsf-square-counterexample) |
| 2026-12-29 | unf-variants | Can UNF (jumps with unique normal forms) be one finite table? | draft: yes, with ties allowed | [entry](lines/rw-unf.md#cardinalsunf-variants) |
| 2026-12-29 | vopenka-copying-jumps | How strong are Greedy Words and UNF? | checked by a second reader (AI): one Vopěnka cardinal gives UNF, the small embeddings under the lower bounds, and, assuming a published theorem, that UNF gives reflection for many Woodin cardinals. Open: the gap | [entry](lines/huge-extendible-supercompact-strong-vopenka.md#cardinalsvopenka-copying-jumps) |
| 2026-12-29 | f-rank-and-extensions | Does F follow from one huge cardinal, or reach one? | draft partial results; both directions open | [entry](lines/f.md#cardinalsf-rank-and-extensions) |
| 2026-12-29 | lean-f-one-pair | How far does the lower bound for F go in Lean? | Lean-checked: `f_implies_zf_reflection` (Triples/InnerLower.lean), and further steps | [entry](lines/lean.md#cardinalslean-f-one-pair) |
| 2026-12-30 | lean-f-internalize-20261229-retry-results | Make the Mahlo bound a single theorem of arithmetic. | Lean-checked for each finite part: `f_implies_finite_diagonal_test` (Triples/ConstructFinite.lean) | [entry](lines/lean.md#cardinalslean-f-internalize-20261229-retry-results) |
| 2026-12-29 | simplification-guide | What makes a finite principle simple and natural? | a method note, no mathematical claim | [entry](lines/rw-unf.md#cardinalssimplification-guide) |
| 2026-12-30 | rank-exact-cover | Two finite principles aimed at supercompact and strongly compact cardinals. | checked by a second reader (AI), assuming published theorems: the main family follows from finite degrees of subtlety, so it is far weaker than hoped. Draft: the lower bound | [entry](lines/rw-unf.md#cardinalsrank-exact-cover) |
| 2026-12-30 | quantifiers-and-simple-matrices | What does one gain by allowing more quantifiers? | draft: simpler forms of F and RW. Refuted: RW with offers fixed in advance | [entry](lines/rw-unf.md#cardinalsquantifiers-and-simple-matrices) |
| 2026-12-30 | rw-choose-scale-last | Can the scale in RW be chosen at the end? | draft: yes, equivalent | [entry](lines/rw-unf.md#cardinalsrw-choose-scale-last) |
| 2026-12-30 | rw-finite-pile | Can the computability condition be dropped? | checked by a second reader (AI): yes, equivalent | [entry](lines/rw-unf.md#cardinalsrw-finite-pile) |
| 2026-12-30 | rw-extremal-trees | Can the game be removed from RW? | checked by a second reader (AI): yes, as Conflicting Trees. Two variants refuted (draft) | [entry](lines/rw-unf.md#cardinalsrw-extremal-trees) |
| 2026-12-30 | f-words-and-cuts | Is there a shorter statement of F? | draft: yes, with lists of words | [entry](lines/f.md#cardinalsf-words-and-cuts) |
| 2026-12-30 | measurable-prefixes | Can the one-board measurable principle be stated without a game? | draft: A Family of Arrows. Refuted: choosing from the same row | [entry](lines/measurable-woodin-and-others.md#cardinalsmeasurable-prefixes) |
| 2026-12-30 | greedy-words-swaps | Can Greedy Words use one list of tests and swaps? | draft: yes, equivalent for each number of intervals | [entry](lines/rw-unf.md#cardinalsgreedy-words-swaps) |
| 2026-12-31 | lean-rw-binary-20261230-results | Carry out the upper bound for RW inside any model of ZFC. | Lean-checked: `board_horizons` (steel/ReplaySteel/Boards.lean); two bridges open | [entry](lines/lean.md#cardinalslean-rw-binary-20261230-results) |
| 2026-12-31 | lean-f-closure-20261230-results | Prove the last assumption for the Mahlo bound. | Lean-checked: `f_implies_diagonalReflection` (Triples/ConstructEnumeration.lean) | [entry](lines/lean.md#cardinalslean-f-closure-20261230-results) |
| 2026-12-31 | finite-principles-shortlist | Which five principles are the best candidates? | draft ranking; replaced in part the same day | [entry](lines/rw-unf.md#cardinalsfinite-principles-shortlist) |
| 2026-12-31 | dd-forests-and-tree-colors | Can DD be stated without masks? | draft: yes, with forests, trees or monoids. DD implies LT still open | [entry](lines/delayed-deletion-and-laver.md#cardinalsdd-forests-and-tree-colors) |
| 2026-12-31 | unf-increasing-lists | Can UNF be stated as repeated deletion from lists (D)? | draft: D implies UNF; the converse is open | [entry](lines/rw-unf.md#cardinalsunf-increasing-lists) |
| 2026-12-31 | virtual-woodin-partial-swaps | Can letters be moved one request at a time in a greedy set? | draft: matched to virtually Woodin cardinals | [entry](lines/measurable-woodin-and-others.md#cardinalsvirtual-woodin-partial-swaps) |
| 2026-12-31 | deletion-supercompact | How strong is D from below? | draft, conditional on earlier drafts: reflection for finitely many supercompacts | [entry](lines/delayed-deletion-and-laver.md#cardinalsdeletion-supercompact) |
| 2026-12-31 | dd-successor-contexts | How little is needed for DD to give LT? | draft: reduced to a list of tests, the first of which hold. Open: the rest | [entry](lines/delayed-deletion-and-laver.md#cardinalsdd-successor-contexts) |
| 2026-12-31 | three-finite-principles | Which three principles should be presented first? | draft selection: D, F and Conflicting Trees | [entry](lines/rw-unf.md#cardinalsthree-finite-principles) |
