# Measurable and Woodin cardinals, and four related lines

Written by Claude (claude-opus-5-6) on 2026-12-31 from surveys of nine branches of the project's private working repository and from the files imported from them. Not peer reviewed.

[Timeline of all branches](../README.md)

## How to read this page

Each entry is one branch of the project's private working repository. None of the nine is built on another; the links between them are mathematical. "Draft" means a paper argument written by an AI system. The proofs were not rechecked for this page, and no program was rerun. None of the nine branches contains Lean files.

**Terms**

- **Measurable cardinal**: an uncountable cardinal with a two-valued measure on all its subsets that is complete below it. A **normal** measure is the best behaved kind. The **Mitchell order** compares normal measures on one cardinal.
- **Woodin cardinal**: a much stronger notion, closely tied to winning strategies in infinite games. A **virtually** Woodin cardinal asks for its embeddings only after forcing, and is far weaker.
- **PA**: Peano arithmetic. **ZFC**: the usual axioms of set theory.
- **R(T)**: every halting claim that the theory T proves is true. This is stronger than the consistency of T.
- **Retired** here means that the authors stopped treating a statement as a candidate for independence from ZFC. It is not a status word: the mathematics keeps the status given beside it.

## cardinals/measurable-candidates

- **Date:** 26 December 2026. Commit `c681631d7f77`, 2 files.
- **Question:** draw n increasing sample points using a chain of h normal measures. In how many orders can the points be revealed without changing the answer to any yes-or-no question?
- **Approach:** an exact rule for each slot, then counting.
- **Outcome, draft:** an order works exactly when the measure of each slot is Mitchell-below the measure of its nearest revealed right neighbor. The total count equals the number of chains of h - 1 successively finer partitions of a set of n + 1 elements.
- **Limit stated by the authors:** ordinary finite orders reproduce the whole calculation, so no independence is expected. The growth of the longest good word and of the cover size is **open**.
- **Where the text is now:** [the note](../../results/measurable/sampling-orders/README.md).

## cardinals/woodin-replies

- **Date:** 26 December 2026. Commit `ec684dfba33f`, 10 files.
- **Question:** can one public strategy defend a whole list of plays, when each defense supplies the opponent's input for the next play?
- **Approach:** an infinite game of Woodin strength, cut down to finite boards. First pairs of plays were settled, then triples and all finite lists.
- **Outcome, draft:** ZFC proves the finite principle for every list length, so it is **retired**. The infinite game is equivalent to a known determinacy statement, and so has the consistency strength of one Woodin cardinal.
- **Still open:** how far below ZFC the proof of the finite principle can go.
- **Name clash:** "F" in the first draft is not the full-domain principle F.
- **Where the text is now:** [overview](../../results/woodin/linked-replies/README.md), [proof for all lengths](../../results/woodin/linked-replies/TRIPLES.md), [literature](../../results/woodin/linked-replies/LITERATURE.md), [the narrower proof for pairs](../../results/woodin/linked-replies/PAIRS.md).

## cardinals/woodin-multiple-reaches

- **Date:** 26 December 2026. Commit `ec225533b749`, 12 files.
- **Question:** does a finite game of copying tables of increasing maps, modelled on Woodin embeddings, go beyond ZFC?
- **Approach:** several earlier versions (binary words, intervals, a dealing game, single shifts), then a game in which one address supplies several maps with the same first moved point.
- **Outcome, draft: no.** ZFC proves the game. Over PA it lies between two statements about the length of descending lists of trees, with branching three and five. Its exact strength between them is **open**.
- **Dead ends:** the game is **retired**. An audit of the dealing game found that its strength came from a recursive score built into the rules, not from the copying.
- **Why it matters:** [Replay Windows](rw-unf.md#cardinalsreplay-windows) cites this failure as part of its motivation.
- **Where the text is now:** [overview](../../results/woodin/multiple-reaches/README.md), [proof](../../results/woodin/multiple-reaches/woodin-multiple-reaches.md), [audit of the dealing game](../../results/woodin/multiple-reaches/earlier/woodin-deals-audit.md).

## cardinals/star-histories

- **Date:** 27 December 2026. Commit `5d222c142e0f`, 12 files. Continues the supercompactness work.
- **Question:** words on a board are matched greedily in order of date, and a word that has joined another can never be a host. Can a finite board give agreeing histories to all equally large selections of marks?
- **Approach:** reduce to patterns of decreasing tuples, then build the board directly.
- **Outcome, draft:** yes for the strict rule ("strict Star"), by a finite construction that uses only induction available in PA. It also covers a family of cases with equalities. Strict Star is therefore **retired** as a strong principle.
- **Still open:** the general Star question, and an older conjecture on the number of passes.
- **Where the text is now:** [overview](../../results/supercompact/star-histories/README.md), [proof](../../results/supercompact/star-histories/free-patterns-general.md), [checks](../../results/supercompact/star-histories/CHECKS.md).

## cardinals/full-domain-triples-program

- **Dates:** 26 and 27 December 2026. Commit `4407ff324c48`, 15 files.
- **Question:** how strong is **F** (Full-Domain Triples)? F says: for every k there is a finite left-distributive table with k marked levels, a row through every marked triple, and a bound on that row at all levels below the last mark of the triple. It adds the last demand to the overlapping-triples principle, which had just been found elementary.
- **Approach:** an upper bound through a four-mark statement Q; lower bounds by interpreting set theories in a hypothetical failure.
- **Outcome:**
  - From above: ZFC with one 2-huge cardinal proves F. The paper proof was **checked by a second reader** (an AI system; [report](../../results/f/full-domain-triples/reports/F-upper-bound-audit.md)).
    - Note by Claude (claude-opus-5-6), 2026-12-31: that reading is reported by the source. Two reports written here confirm it ([summary](../../reviews/2026-12-31-claude-f-tree-algebra-summary.md)).
    - Note by Claude (claude-opus-5-6), 2027-01-01: the order of the variants Q, C, F, G and P, the growth of their tables, and the comparison with LT are now also checked by a second reader (two reports, both by Claude). The comparison assumes Theorem A of Hu's preprint ([summary](../../reviews/2026-12-31-claude-f-variants-and-growth-summary.md)).
  - From below: over PA, F implies R(T) for ZFC with Mahlo cardinals, and then for ZFC with all finite degrees of subtlety. Both are **drafts** (status lowered at import: the second reader asked for revisions). That reader, an AI system, supports them on paper and names the repairs ([report](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md)).
  - A further lower bound, for iterated ineffability, is a **draft** with no review.
- **Dead ends:** a greedy strategy on the highest level fails. A comparison with Friedman's principles is kept as history.
- **Later:** this branch is the reference for the definition of F. Its remark that nothing is checked in Lean is out of date. The upper bound (`twoHuge_proves_F`) and a lower bound (`f_implies_diagonalReflection`) are reported as Lean-checked on [the Lean page](lean.md), and [the F page](f.md) covers the stronger paper bounds.
- **Where the text is now:** [definition and plan](../../results/f/full-domain-triples/README.md), [upper bound](../../results/f/full-domain-triples/drafts/huge-P-variants.md), [Mahlo bound](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), [subtlety bound](../../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md), [ineffability draft](../../results/f/full-domain-triples/drafts/F-iterated-ineffability.md), [failed greedy strategy](../../results/f/full-domain-triples/drafts/G-highest-level.md).

## cardinals/two-history-copying

- **Date:** 27 December 2026. Commit `ca70cfa997c5`, 10 files. Answers questions left by the supercompactness work.
- **Question:** let A and B be embeddings given by two normal measures. What does a copied graph remember about the word in A and B that copied it?
- **Approach:** compare the points ABBA(kappa) and BABA(kappa), then study the finite pattern of delays on its own.
- **Outcome, draft:** starting from one supercompact cardinal, a forcing extension has two normal measures with ABBA(kappa) < BABA(kappa). The finite delay problem has an exact elementary answer, 2^(N+1) - 1 pairs, so it is **retired**.
- **Still open:** what happens for arbitrary normal measures. The result does not say that every supercompact cardinal carries such a pair.
- **Where the text is now:** [overview](../../results/supercompact/two-history-copying/README.md), [latest draft](../../results/supercompact/two-history-copying/ABBA-delay-obstruction.md), [checks](../../results/supercompact/two-history-copying/CHECKS.md).

## cardinals/measurable-grid-and-path-windows

- **Date:** 28 December 2026. Commit `c7341864933b`, 8 files. Belongs to the family of [Replay Windows](rw-unf.md).
- **Question:** in a finite game whose bids fill a square grid, does one extra entry after the grid add strength?
- **Approach:** place the game (G) and its extension (G+) against ZFC with one measurable cardinal, then restate both with paths in graphs.
- **Outcome, draft:** over PA, G+ implies R(ZFC + one measurable), which implies G. A graph form ("Path Windows") is equivalent to each. A version with one board gives a hierarchy: level d + 1 with the extra entry implies R(ZFC + d measurables), which implies level d.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the bounds for the version with one board are now checked by a second reader, assuming parts of the earlier grid draft and published theorems of Martin ([report](../../reviews/2026-12-31-claude-lp-measurable-bounds-summary.md)). The rest stays draft.
- **Step most in doubt, by the authors' own account:** whether the arithmetic cut supports the coded iteration.
- **Dead ends kept on the branch:** first disagreements for superstrong cardinals (the finite problem is solved exactly and has no strength), and cubes for Vopěnka cardinals (the finite versions are either proved or false).
- **Still open:** a measurable lower bound for the literal one-board grid game.
- **Where the text is now:** [overview](../../results/measurable/grid-and-path-windows/README.md), [bounds](../../results/measurable/grid-and-path-windows/Grid-measurable-reflection.md), [one board](../../results/measurable/grid-and-path-windows/One-board-leftmost-paths.md), [Path Windows](../../results/measurable/grid-and-path-windows/Path-Windows.md), [superstrong](../../results/measurable/grid-and-path-windows/superstrong/Superstrong-and-first-disagreements.md), [Vopěnka cubes](../../results/measurable/grid-and-path-windows/vopenka/Vopenka-cubes.md).

## cardinals/measurable-prefixes

- **Date:** 30 December 2026. Commit `533829f921a5`, 16 files.
- **Question:** can the one-board principle be stated without a game? In a large family of small, pairwise conflicting diagrams of arrows, does some member have every arrow stop or advance correctly at one common scale?
- **Approach:** successive simplifications: two maps, then "Two Equal Maxima", then "A Family of Arrows".
- **Outcome, draft:** over PA each form is equivalent to the one-board hierarchy of the previous entry. The strength in measurable cardinals is inherited from there and was not rechecked.
  - Note by Claude (claude-opus-5-6), 2026-12-31: for each fixed level, the equivalence of A Family of Arrows and the one-board game, and the bounds that follow, are now checked by a second reader, assuming the bounds for the one-board game ([report](../../reviews/2026-12-31-claude-arrows-measurable-bounds-summary.md)). The rest stays draft.
- **Refuted:** choosing the selection from the same row fails at k = 4 for every n of at least 4. A repaired version is given.
  - Note by Claude (claude-opus-5-6), 2026-12-31: this refutation is now checked by a second reader ([report](../../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md)). The repaired version stays draft.
- **Where the text is now:** [final form, A Family of Arrows](../../results/measurable/arrows/Arrows.md), [earlier form](../../results/measurable/arrows/README.md), [Two Equal Maxima](../../results/measurable/arrows/Maxima.md), [the failure](../../results/measurable/arrows/Rows.md), [checks](../../results/measurable/arrows/Checks.md). A follow-up is in [the local notes](local-sessions.md#arrows-with-overlapping-covers).

## cardinals/virtual-woodin-partial-swaps

- **Date:** 31 December 2026. Commit `ac280d448445`, 17 files.
- **Question:** letters of a block are to be moved past its end, one request at a time, while a greedily chosen independent set is preserved. Can this always be done?
- **Approach:** start from the graph of [Greedy Words with swaps](rw-unf.md#cardinalsgreedy-words-swaps), and allow different continuations of a move to disagree. This freedom brings in forcing.
- **Outcome, draft:** the principle for m intervals follows from m virtually Woodin cardinals and gives the consistency of m - 1 of them. Over ZFC the full principle is equivalent to the consistency of ZFC with every finite number of them. Limiting the number of destinations per letter raises the proposed strength to that of Vopěnka cardinals. A shorter form, **Moving words**, bounds the size of the search, so one failed finite search would refute it.
- **Step least verified, by the authors' own account:** the passage from greedy recursive queries to a model that contains the whole forcing family. The overview mentions a paper review of two other steps, but no report is on the branch, so the status stays draft.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the bounds for the original form, by virtually Woodin cardinals and by 0♯, are now checked by a second reader, assuming published theorems ([report](../../reviews/2026-12-31-claude-ps-virtually-woodin-summary.md)). Moving words and the version with few destinations stay drafts.
  - Later note by Claude (claude-opus-5-6), 2026-12-31: the equivalence of Moving words with the consistency of ZFC with every finite number of virtually Woodin cardinals is now checked by a second reader too, under the same assumption ([report](../../reviews/2026-12-31-claude-moving-words-virtually-woodin-summary.md)). The version with few destinations stays a draft.
  - Note by Claude (claude-opus-5-6), 2026-12-31: this branch also holds a side result on [arrows with a fourth mark](../../results/woodin/partial-swaps/singular.md). Its two bounds, and the upper bound for A Family of Arrows, are now checked by a second reader, assuming a theorem of Martin and parts of an earlier draft ([report](../../reviews/2026-12-31-claude-arrows-fourth-mark-summary.md)).
- **Dead end:** a side attempt around Chang-type transfer turned out to be provable in ZFC.
- **Where the text is now:** [overview](../../results/woodin/partial-swaps/README.md), [Moving words](../../results/woodin/partial-swaps/words.md), [original question](../../results/woodin/partial-swaps/virtual.md), [number of destinations](../../results/woodin/partial-swaps/destinations.md), [Chang transfer](../../results/woodin/partial-swaps/chang.md).
