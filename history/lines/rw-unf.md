# History: Replay Windows, unique normal forms, and the selection notes

Written by Claude (claude-opus-5-6) on 2026-12-31 from survey notes on 14 branches of the project's private working repository, their commit dates, and the imported write-ups. Not peer reviewed.

This page covers three things: the finite game Replay Windows (RW) and its simpler forms; the principle UNF; and the notes that compare principles or try to simplify them. The write-ups were made by OpenAI Codex (GPT model; the sources do not name the version) under the direction of Tsvi Benson-Tilsen. The proofs were not checked for this page.

## Terms

- **RW, Replay Windows.** A family of finite games. Before play, a public board turns input words into output words. The opponent may go back and replay earlier decisions, and outputs become new starting points. All outputs are inspected on one shared schedule. RW says that for each k there is a length N at which the defending player, called Keeper, can always win.
- **UNF, copying jumps with unique normal forms.** A finite system of jumps, each an increasing map on part of a finite line. Jumps can copy one another. Undoing jumps must always lead to one unique root, and n roots are wanted, with enough jumps between them.
- **D, Deletion.** A finite family of sets obeying one identity. In each round, indices that lack certain witnesses are deleted. D says that something can survive any given number of rounds.
- **PA** is Peano arithmetic, **ZFC** the usual set theory. "Equivalent over PA" means that PA proves both directions.
- **Woodin**, **supercompact**, **strongly compact** and **Vopěnka** cardinals are large cardinal notions. **Subtle** cardinals, **ω-Erdős** cardinals and **measurable** cardinals are much weaker ones, in increasing strength.

**Status.** Everything here is a draft unless the entry says otherwise. No report by an independent second reader is recorded for any of these notes. One file of greedy-words-swaps says that two of its arguments were reviewed, without saying by whom.

Note by Claude (claude-opus-5-6), 2026-12-31: this describes the source notes. Reports by second readers have since been written in this repository. The dated notes in the entries below name them.

# Replay Windows

### cardinals/replay-windows

- **Dates:** 27 December 2026, two commits.
- **Question:** is there a finite game whose solution needs Woodin cardinals?
- **Approach:** turn infinite games with determinacy into finite games in which decisions can be replayed.
- **Outcome:** draft. ZFC with infinitely many Woodin cardinals proves RW. PA with RW proves the consistency of ZFC with one Woodin cardinal, using a theorem of Koellner and Woodin. RW lies strictly below the Laver period principle, given Hu's preprint and a consistency assumption.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the first claim, RW from infinitely many Woodin cardinals, is now checked by a second reader, assuming the published Martin–Steel theorem ([report](../../reviews/2026-12-31-claude-rw-upper-woodin-summary.md)). The other two stay draft.
  - Later note by Claude (claude-opus-5-6), 2026-12-31: the third claim, RW strictly below the Laver period principle, is now checked by a second reader too, assuming Hu's preprint, the Martin–Steel theorem and, for strictness, the consistency of ZFC with infinitely many Woodin cardinals ([report](../../reviews/2026-12-31-claude-rw-below-laver-periods-summary.md)). The lower bound from one Woodin cardinal stays draft.
  - Note by Claude (claude-opus-5-6), 2027-01-01: the write-up has one more claim, which is now checked by a second reader. PA with one axiom RW_d for each standard number d proves the same Π⁰₂ sentences as second-order arithmetic with projective determinacy ([report](../../reviews/2026-12-31-claude-rw-fixed-depths-projective-determinacy-summary.md)).
- **What is too weak:** ZFC already proves the versions with one game, with a fixed number of different following games, with one answer bit, or with bounded memory. So the strength must come from new games that enter during play. See [one game](../../results/rw/replay-windows/one-game-investigation.md) and [how many games](../../results/rw/replay-windows/section-count-boundary.md).
  - Note by Claude (claude-opus-5-6), 2026-12-31: the ZFC proof for one game is now checked by a second reader, assuming Martin's published Borel determinacy theorem ([report](../../reviews/2026-12-31-claude-s-zfc-proof-summary.md)). That report does not cover the other three versions.
- **Dead ends:** nine earlier attempts are kept in [precursors](../../results/rw/replay-windows/precursors/README.md).
  - Folding games were dropped as candidates: both versions turned out provable in a [weak theory](../../results/rw/replay-windows/precursors/folds-zfc.md).
  - [Copying matrices](../../results/rw/replay-windows/precursors/woodin-matrix-copies.md) was stopped by judgement, as too close to building a finite model of set theory. It was not refuted.
  - [Kernel shifts](../../results/rw/replay-windows/precursors/kernel-shifts.md) turned out to have the strength of finite subtle cardinals, so they say nothing special about Woodin cardinals.
  - The [diagonal tree game](../../results/rw/replay-windows/precursors/woodin-diagonal.md) has a finite counterexample to its naive version. Its main question stayed open.
- **A tension to know about:** the [audit](../../results/rw/replay-windows/replay-windows-audit.md) advised against the unrestricted game, because the opponent can ask arbitrary questions, and proposed a single game. The single game was then proved in ZFC, and the later [assessment](../../results/rw/replay-windows/research-status.md) returned to the unrestricted one.
- **Text:** [results/rw/replay-windows](../../results/rw/replay-windows/README.md), in the newest copy, taken from a later branch. Lean work followed; see [the Lean page](lean.md).

### cardinals/rw-woodin-towers

- **Dates:** 27 December 2026. Continues replay-windows, with 72 commits counted from that start.
- **Question:** can both bounds of RW be formalized in Lean?
- **Outcome:** this is mainly a Lean branch. Its most important result is Lean-checked: infinitely many Woodin cardinals imply RW (`RW_of_infinitely_many_Woodins`, [steel/ReplaySteel.lean](../../lean/replay-windows/steel/ReplaySteel.lean)). The one-Woodin lower bound is conditional. The full entry is on [the Lean page](lean.md).
- **Text:** the paper notes are the same as in the entry above. The Lean files were published from a later branch.

### cardinals/rw-three-colors

- **Dates:** 27 and 28 December 2026, 18 commits.
- **Question:** can RW be stated more simply?
- **Approach:** lower the number of colors, levels and questions step by step.
- **Outcome:** draft. RW is equivalent over PA to each of these: a version with [three colors and three levels](../../results/rw/three-questions/UNIFORM.md), a [four-coloring of 0-1 matrices](../../results/rw/three-questions/MATRIX.md) with one column, a version with [three yes-or-no questions](../../results/rw/three-questions/QUESTIONS.md), and [symmetric versions](../../results/rw/three-questions/SYMMETRY.md). Smaller parameters make the statement elementary.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the equivalence of the three-questions version with RW over PA is now checked by a second reader ([report](../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md)). The symmetric versions and the remarks on smaller parameters stay draft.
  - Note by Claude (claude-opus-5-6), 2027-01-01: the [Woodin note](../../results/rw/three-questions/WOODINS.md) also proves the three-questions version directly from infinitely many Woodin cardinals. This is now checked by a second reader, assuming the published Martin–Steel theorem ([report](../../reviews/2026-12-31-claude-three-questions-upper-woodin-summary.md)). The report covers the same bound for the finite pile and the extremal trees, through RW.
- **Dead end:** it did not work to [hide the published strategies for the rows](../../results/rw/three-questions/PRECISION.md).
- **Text:** start with [STATEMENTS.md](../../results/rw/three-questions/STATEMENTS.md). The [README](../../results/rw/three-questions/README.md) is the oldest and longest version.

### cardinals/rw-choose-scale-last

- **Dates:** 30 December 2026, two commits.
- **Question:** can the scale be chosen at the end, with any finite sets on offer, for computable colorings of lists of integers?
- **Approach:** reuse the earlier reductions and change the order of the choices.
- **Outcome:** draft. This form is equivalent to RW over PA.
- **Dead ends:** without the required splits, or with three colors, the statement is elementary. If every list in the pile must count, it is false.
  - Note by Claude (claude-opus-5-6), 2027-01-01: the equivalence, and the refutation of the version in which every list counts, are now checked by a second reader ([report](../../reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md)).
- **Text:** [results/rw/choose-scale-last](../../results/rw/choose-scale-last/README.md).

### cardinals/rw-finite-pile

- **Dates:** 30 December 2026, one commit.
- **Question:** can the word "computable" be removed from the previous form?
- **Approach:** one finite bound that serves all colorings.
- **Outcome:** draft. Yes: the result is still equivalent to RW over PA. It is a short corollary, and no checks are recorded.
  - Note by Claude (claude-opus-5-6), 2026-12-31: this equivalence is now checked by a second reader ([report](../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md)).
- **Text:** [results/rw/finite-pile](../../results/rw/finite-pile/README.md).

### cardinals/rw-extremal-trees

- **Dates:** 30 December 2026, three commits.
- **Question:** can the game be removed altogether?
- **Approach:** replace strategies by largest families of finite trees in which any two conflict.
- **Outcome:** draft. RW is equivalent over PA to such a statement. It is now called **Conflicting Trees**, and both selection notes below use it. The size of a largest family is known exactly.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the equivalence with RW over PA is now checked by a second reader ([report](../../reviews/2026-12-31-claude-rw-equivalent-forms-summary.md)). The other claims of the note stay draft.
- **Refuted variants:** a version that asks for covers fails if overlaps are not bounded. A stronger closure condition is false. Both are in [Alternatives.md](../../results/rw/conflicting-trees/Alternatives.md).
  - Note by Claude (claude-opus-5-6), 2026-12-31: both refutations are now checked by a second reader ([report](../../reviews/2026-12-31-claude-nearby-versions-refuted-summary.md)). The one on covers is at the end of the section [Stronger cover theorem](../../results/rw/conflicting-trees/README.md#stronger-cover-theorem), not in Alternatives.md.
- **Text:** [results/rw/conflicting-trees](../../results/rw/conflicting-trees/README.md).

# Unique normal forms and Deletion

UNF itself was introduced on an earlier branch; its notes are in [results/unf/copying-jumps](../../results/unf/copying-jumps/Normal-forms.md).

### cardinals/unf-variants

- **Dates:** 29 December 2026, one commit.
- **Question:** can UNF be stated as one finite multiplication table?
- **Approach:** put the jumps into a left-distributive table, with its labels ranked either with ties allowed or in a strict line.
- **Outcome:** draft. The table with ties is equivalent to UNF over PA. The table in a strict line implies UNF and follows from one Vopěnka cardinal.
- **Open:** whether UNF implies the strict version, and whether a shorter question about iteration gives all of UNF. The strict version needs larger examples: 18 points against 13 in the smallest comparable case. So a proof cannot keep the number of points.
- **Text:** [results/unf/table-variants](../../results/unf/table-variants/README.md) and the [LaTeX source](../../results/unf/table-variants/UNF-variants.tex). The PDF is not published.

### cardinals/unf-increasing-lists

- **Dates:** 31 December 2026, one commit.
- **Question:** given a finite family of sets obeying one identity, can indices survive arbitrarily many rounds of deletion? This is the principle D.
- **Approach:** replace the ordered table by the sets of lower neighbours in a graph.
- **Outcome:** draft. One Vopěnka cardinal gives one infinite family. That family gives D, and D gives UNF over PA. One axiom of UNF (left cancellation) [can be dropped](../../results/unf/increasing-lists/injectivity.md). A form with [square roots](../../results/unf/increasing-lists/squares.md) is equivalent to UNF.
- **Open:** whether UNF implies D.
- **Corrected:** [upper.md](../../results/unf/increasing-lists/upper.md) repairs a gap in an earlier note, [Jumps.md](../../results/program/quantifier-tradeoffs/Jumps.md), about maps with short domains.
- **Text:** [results/unf/increasing-lists](../../results/unf/increasing-lists/README.md).

# Attempts to simplify, and a principle that turned out weak

### cardinals/rank-exact-cover

- **Dates:** 29 and 30 December 2026, six commits.
- **Question:** can two finite principles, Exact and Cover, capture supercompact and strongly compact cardinals?
- **Approach:** finite colorings with a return condition, later restated with ordinary ranks.
- **Outcome:** the aim failed for the main family. A paper argument (draft) proves the main version at order n from an (n+1)-subtle cardinal. The family then lies between the consistency of ZFC with the finite subtlety scheme and a slightly stronger soundness statement for it. That is far below strongly compact cardinals. The lower bound is Friedman's published one.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the upper bound for the main family is now checked by a second reader, assuming published theorems of Baumgartner and of Erdős and Rado ([report](../../reviews/2026-12-31-claude-ec-xm-subtle-upper-summary.md)). So is the bound for Crossed Matchings with 2k+1 marks from one (2k+1)-ineffable cardinal. The lower bound stays draft.
- **Also found (draft):** versions with a common source follow from an Erdős-type property below a measurable cardinal.
  - Note by Claude (claude-opus-5-6), 2026-12-31: this bound is now checked by a second reader ([report](../../reviews/2026-12-31-claude-cs-erdos-upper-summary.md)).
- **Superseded:** the early upper bounds from strongly compact and supercompact cardinals, in [Return-maps.md](../../results/supercompact/exact-and-cover/Return-maps.md) and [Rank-Exact-Cover.md](../../results/supercompact/exact-and-cover/Rank-Exact-Cover.md), are kept as history.
- **Open:** the strength of one related principle, full Shared Team Prices.
  - Note by Claude (claude-opus-5-6), 2026-12-31: its upper bound, from Σ⁰₁ soundness of a scheme of finite degrees of supercompactness, is now checked by a second reader ([report](../../reviews/2026-12-31-claude-pv-sh-finite-compactness-upper-summary.md)). So is the matching bound for Private Team Prices. The exact strength stays open.
- **Side question:** [blocks of copying jumps](../../results/supercompact/exact-and-cover/Block-jumps.md), an algebraic alternative with a higher upper bound.
  - Note by Claude (claude-opus-5-6), 2026-12-31: its upper bounds, from iterated supercompactness and from one Vopěnka cardinal, are now checked by a second reader, the second assuming a published theorem of Hamkins ([report](../../reviews/2026-12-31-claude-bj-upper-vopenka-summary.md)). The variant Cuts stays draft. No lower bound is known.
- **Text:** start with [Strength.md](../../results/supercompact/exact-and-cover/Strength.md) and [Weaker-bounds.md](../../results/supercompact/exact-and-cover/Weaker-bounds.md); then the [README](../../results/supercompact/exact-and-cover/README.md).

### cardinals/quantifiers-and-simple-matrices

- **Dates:** 30 December 2026, six commits.
- **Question:** how much simpler does a statement become if more quantifiers ("for all", "there is") are allowed?
- **Approach:** try it on F, RW, UNF, and Exact and Cover.
- **Outcome:** draft. [F as a coloring of expressions](../../results/program/quantifier-tradeoffs/F.md) and [RW with one coloring of the integers](../../results/program/quantifier-tradeoffs/RW.md) are equivalent to the originals over PA. One infinite system of jumps follows from a Vopěnka cardinal and implies UNF.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the last section of the note on F gives a form with one row per quadruple. Its equivalence with F is now checked by a second reader ([report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)). The coloring form stays draft.
  - Note by Claude (claude-opus-5-6), 2027-01-01: the equivalence of RW with the form that uses one coloring of the integers is now checked by a second reader ([report](../../reviews/2026-12-31-claude-scale-last-and-immediate-scoring-summary.md)).
- **Refuted:** RW with the offers fixed in advance is false. This is shown in the same note on RW.
- **Known gap:** [Jumps.md](../../results/program/quantifier-tradeoffs/Jumps.md) has an error about short domains. It is repaired in [upper.md](../../results/unf/increasing-lists/upper.md), on a later branch.
- **Text:** [results/program/quantifier-tradeoffs](../../results/program/quantifier-tradeoffs/README.md).

### cardinals/greedy-words-swaps

- **Dates:** 30 December 2026, one commit.
- **Question:** can the Greedy Words principle, aimed at Vopěnka cardinals, be reduced to one list of tests on triples and a set of swaps?
- **Approach:** use the same swaps to define a graph and to move a set of words in it.
- **Outcome:** draft. The new form is equivalent to the original over ZFC for each number of intervals, also if a bounded number of errors is allowed. With m Vopěnka cardinals one gets the statement at level m. That statement gives the consistency of ZFC with m−1 of them.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the equivalences, for each number of intervals, are now checked by a second reader ([report](../../reviews/2026-12-31-claude-gw-equivalent-forms-summary.md)). The bounds by Vopěnka cardinals stay draft.
- **Reservation, stated in the files:** the lists of triples can still encode logic, so the principle may be a disguised way of building a model. This is the main argument against it.
- **Text:** [results/vopenka/greedy-words-swaps](../../results/vopenka/greedy-words-swaps/README.md), with the [strength argument](../../results/vopenka/greedy-words-swaps/strength.md).

# Guides and selections

### cardinals/simplification-guide

- **Dates:** 29 December 2026, one commit.
- **Question:** what makes a finite principle good, and how can one be simplified?
- **Approach:** a list of points for judging principles, and a list of tactics.
- **Outcome:** a method note, with no mathematical claims.
- **Text:** the original is not published. Its content is restated in the [criteria](../../method/criteria.md) and the [search rules](../../method/search-rules.md).

### cardinals/finite-principles-shortlist

- **Dates:** 31 December 2026, one commit.
- **Question:** which finite principles are the best finds so far?
- **Approach:** a ranked comparison of five, with their claimed bounds.
- **Outcome:** draft. Conflicting Trees and F came first. Then came UNF, a family of arrow diagrams aimed at measurable cardinals, and Greedy Words with swaps. Exact and Cover were set aside because their strength had turned out low.
- **Superseded in part:** the next note, written later the same day, changed the first choices. This one is still the only one of the two that discusses the arrow family and the reasons for setting Exact and Cover aside.
- **Text:** [results/program/finite-principles-shortlist](../../results/program/finite-principles-shortlist/README.md).

### cardinals/three-finite-principles

- **Dates:** 31 December 2026, one commit.
- **Question:** which three principles should be presented first?
- **Approach:** weigh simplicity, claimed lower bounds and apparent novelty.
- **Outcome:** draft. The choice was D for simplicity, F for strength, and Conflicting Trees for its combinatorics. The author checked the small examples for D and F. It read the linked proofs but did not audit the full lower-bound arguments. It claims no priority.
- **Text:** [results/program/three-finite-principles](../../results/program/three-finite-principles/README.md). This is the best short overview of the principles themselves.
