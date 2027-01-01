# Huge, extendible, supercompact, strong and Vopěnka cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from surveys of nine branches of the project's private working repository and from the files imported from them. Not peer reviewed.

[Timeline of all branches](../README.md)

## How to read this page

Each entry is one branch of the project's private working repository. "Draft" means a paper argument written by an AI system. The proofs were not rechecked for this page. There is no Lean file on any of these nine branches. The notes report their own computer checks; these were not rerun.

**Terms**

- **Embedding**: a map of the universe of sets, or of a large part of it, that preserves all statements. Its **critical point** is the first ordinal it moves. Huge, extendible, supercompact, strong and Vopěnka cardinals all say that many such maps exist, with different demands on where they land.
- **Left-distributive**: a product with a(bc) = (ab)(ac). Embeddings acting on each other obey this law.
- **PA**: Peano arithmetic. **LT**: unbounded first-row periods in the classical Laver tables, the benchmark of the project. **DD**: delayed deletion, [see that page](delayed-deletion-and-laver.md).
- **Reflection** for a theory: every arithmetic statement of a given simple form that the theory proves is true. It is stronger than consistency.
- **Elementary** here means provable by finite means, in PA or less. An elementary problem cannot measure a large cardinal.

**Lesson of the line.** On 26 December most of these investigations ended by ruling out their own candidate as an independence principle. Most often an elementary construction was found, or the strength turned out to come from Friedman's known finite principles. The one candidate here that stayed alive is "copying jumps with unique normal forms" (UNF).

## cardinals/extendible-candidates

- **Date:** 26 December 2026. Commit `f6c6205`, 2 files.
- **Question:** several extendibility embeddings copy one set and are cut off at a common height. How many joint color patterns can the copies show?
- **Approach:** realize the patterns by actual embeddings, then ask for the smallest finite version.
- **Outcome, draft:** one extendible cardinal realizes all patterns at once, for every finite number n of maps. The smallest finite version has 2^(2^n) points.
- **Ruled out:** the bare finite problem is elementary, so it gives no lower bound in consistency strength. Two secondary questions, on exact copies at a binary position and on all first moves on one board, stay **open**.
- **Where the text is now:** [the note](../../results/extendible/candidates/README.md). It was imported from an identical copy on the next branch.

## cardinals/extendible-actions

- **Date:** 26 December 2026. Commit `3adeee4`, 4 files. Built on the previous branch.
- **Question:** can a chain of jumps remember every earlier jump, when jumps act on codes of jumps?
- **Approach:** find the smallest finite left-distributive table that does this, then realize it by embeddings.
- **Outcome, draft:** yes. For m steps the smallest table has (m+1)(m+1)! elements, and one extendible cardinal realizes it.
- **Ruled out:** the finite test is elementary, so it is not a new strong principle; the note says so itself. No path through three proper levels survives in this table.
- **Where the text is now:** [the note](../../results/extendible/actions/README.md).

## cardinals/fixed-huge-candidates

- **Date:** 26 December 2026. Commit `0f2a46f`, 4 files.
- **Question, "overlapping triples" (called P in these notes):** can a finite left-distributive table have arbitrarily many marked levels, so that every increasing triple of marks is the level sequence of x, x\*x, x\*(x\*x) for some x?
- **Approach:** derive it from one huge cardinal, then look at weaker versions.
- **Outcome, draft:** one huge cardinal implies the principle. If only the motions of levels are kept, there is an elementary solution with exact widths.
- **Later fate:** the principle itself received an elementary construction on the next branch, so it is finished as a large cardinal candidate. It is not the same as the square principle P on the delayed deletion page.
- **Where the text is now:** [the question](../../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/README.md) and [the elementary case](../../results/huge/overlapping-triples/2026-12-26-fixed-huge-candidates/digits.md), imported from identical copies on the next branch.

## cardinals/huge-elementary

- **Date:** 26 December 2026. Commit `9f28ae8`, 38 files. Built on the previous branch, and developed side by side with huge-lower.
- **Question:** can the overlapping-triples principle be proved by elementary means?
- **Approach:** eight steps. First exact small cases: four marks need exactly 28 elements; five marks are reached at width 17 with 2,932 elements; six marks at width 65,537. Then partial crossings, uniqueness of the four-mark example, doubling, and crossings with short chains. The last step is a uniform construction.
- **Outcome, draft:** yes. There is a primitive recursive construction for every number of marks. The least number w(k) of ordinary levels satisfies w(2) = 2 and w(k+1) = 1 + 2^(w(k)-1). Hence PA proves the principle, and, if PA is consistent, it does not give the consistency of PA. This **rules out** the principle as a strong one. It says nothing about DD or LT.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the construction and the formula for w(k) are now checked by a second reader, assuming parts of earlier notes that are drafts ([report](../../reviews/2026-12-31-claude-p-elementary-construction-summary.md)). The statements about PA stay draft.
- **Refuted on the way:** a comparison of chain lengths and a revised growth bound, both proposed in the huge-lower notes.
  - Note by Claude (claude-opus-5-6), 2027-01-01: both refutations are now checked by a second reader, assuming parts of earlier notes that are drafts ([report](../../reviews/2026-12-31-claude-p-chain-comparisons-refuted-summary.md)).
- **Where the text is now:** [final construction](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md), with [endpoints](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/endpoints.md) and [lifting](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-8/lift.md). Earlier steps: [four marks](../../results/huge/overlapping-triples/2026-12-26-huge-elementary/README.md), [five marks](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-2/README.md), [six marks](../../results/huge/overlapping-triples/2026-12-26-huge-elementary-7/README.md).
- **What came next:** asking in addition that each row control all earlier levels leads to the full-domain principle F, the subject of [the F page](f.md). See [cardinals/full-domain-triples-program](measurable-woodin-and-others.md#cardinalsfull-domain-triples-program).

## cardinals/huge-lower

- **Date:** 26 December 2026. Commit `941b85b`, 24 files. Built on fixed-huge-candidates.
- **Question:** does the overlapping-triples principle have real strength? Must its tables hide much information or grow very fast?
- **Approach:** six notes that measure what a table must store.
- **Outcome, draft:** many labels must share one mask. Rows can be recovered from a single mask, and some pairs need long tests. A 120-element example shows what a second crossing can lose. Growth bounds were given under extra assumptions.
- **Dead end:** no lower bound in consistency strength was ever claimed. The hope was that w(k) would outgrow every primitive recursive function. The exact recurrence in huge-elementary answers that negatively, if that draft is right. This last sentence is an inference made for this page; the branch itself does not record it.
- **Still useful:** the action rules and the reduction of terms, which huge-elementary cites.
- **Where the text is now:** [note 1](../../results/huge/overlapping-triples/2026-12-26-huge-lower/README.md), [2](../../results/huge/overlapping-triples/2026-12-26-huge-lower-2/README.md), [3](../../results/huge/overlapping-triples/2026-12-26-huge-lower-3/README.md), [4](../../results/huge/overlapping-triples/2026-12-26-huge-lower-4/README.md), [5](../../results/huge/overlapping-triples/2026-12-26-huge-lower-5/README.md), [6](../../results/huge/overlapping-triples/2026-12-26-huge-lower-6/README.md).

## cardinals/strong-restrictions

- **Date:** 26 December 2026. Commit `1c4ad24`, 26 files.
- **Question:** a strong cardinal is described by extenders, systems of measures that can be copied and restricted. Which finite principle captures what survives copying and restriction?
- **Approach:** four families of games and tables, each tested against elementary constructions and against Friedman's principles.
- **Outcome:** the authors' own verdict is to change direction. There is no accepted example. Parts worth keeping, all **draft**: an infinite characterization by tournaments, and explicit completions with 36 and 51 elements at depth three.
- **Dead ends:**
  - Splitting rows and cell games: ZFC already builds the winning objects.
  - A two-board principle: its proposed bounds are those of Friedman's Proposition B. The notes call it "F", but it is **not** the full-domain principle F of the rest of the project.
  - Square copies: this has the highest proposed bound on the branch, but its finite tables approximate a model of set theory, which the project does not accept as a natural principle. That argument is also unreviewed.
- **Still open:** the tournament game with three opponents.
- **Where the text is now:** [overview](../../results/strong/copying-and-restrictions/README.md), [tournaments](../../results/strong/copying-and-restrictions/strong-cardinals-and-tournaments.md), [completions](../../results/strong/copying-and-restrictions/extender-completions.md), [comparison with Friedman](../../results/strong/copying-and-restrictions/F-and-Friedman.md), [square copies](../../results/strong/copying-and-restrictions/square-copies.md), [open tournament question](../../results/strong/copying-and-restrictions/tournament-records.md).

## cardinals/supercompactness

- **Date:** 26 December 2026. Commit `e8f0350`, 24 files.
- **Question:** a supercompact cardinal reconciles choices made on overlapping samples. Is there a finite operation that forces the same?
- **Approach:** eleven finite operations, each compared with the infinite property and with Friedman's finite functions.
- **Outcome:** again the verdict is to change direction. No finite statement here has both a mechanism different from Friedman's and a shown need for supercompactness. **Drafts** worth keeping: an exact infinite test for supercompactness by pair agreement, a crossing operation on words, copy trees, and a proof placing two arrow principles at the 1-consistency of PA.
- **Dead ends and withdrawals:**
  - **Refuted:** exact pair agreement on finite sets has counterexamples. The loose version is provable in PA.
  - "Moving points" and "stabilized replay" fall in the range of finite orders of subtlety, which Friedman's work already covers.
  - "Two jumps" and "closed replay" were put aside as disguised fragments of models of set theory.
  - **Retracted:** [the precursor of two jumps](../../results/supercompact/finite-operations/archive/two-jumps-precursor.md). Its own banner says the consistency claim is unsupported.
- **Still open:** whether ZFC proves the matching-histories statement. The two-history question was taken up on [cardinals/two-history-copying](measurable-woodin-and-others.md#cardinalstwo-history-copying).
- **Where the text is now:** [overview](../../results/supercompact/finite-operations/README.md), which overrides the recommendations in the dated notes; [pair agreement](../../results/supercompact/finite-operations/supercompact-pair-agreement.md); [matching histories](../../results/supercompact/finite-operations/matching-histories.md); [checks](../../results/supercompact/finite-operations/CHECKS.md).

## cardinals/strong-monochromatic-matchings

- **Date:** 26 December 2026. Commit `20305c4`, 3 files.
- **Question:** color the corners of a binary cube with two colors, and pair each corner with a neighbor. Can all such colorings and pairings be shortened together to a smaller cube, each keeping one short version?
- **Approach:** a counting argument for the finite version, ultrafilters for the infinite one.
- **Outcome: refuted** (by a draft proof). The finite statement fails for every short dimension of at least three, as soon as a pairing may use two directions. Weaker versions hold.
- **What survives:** an infinite version at an inaccessible cardinal kappa, proposed as equivalent to (kappa+2)-strongness. It is a **draft**, and the notes name it as the part to audit first.
- **Where the text is now:** [overview](../../results/strong/monochromatic-matchings/README.md) and [full argument](../../results/strong/monochromatic-matchings/monochromatic-matchings.md).

## cardinals/vopenka-copying-jumps

- **Dates:** 28 and 29 December 2026. Commit `14730b0`, 21 files, 14 commits.
- **Questions:** two principles. **Greedy Words** asks for a greedily built set of words that survives prescribed swaps of letters. **UNF** (copying jumps with unique normal forms) asks for a finite system of jumps in which undoing jumps always ends at the same root, with arbitrarily many roots and a full supply of jumps between them.
- **Approach:** upper bounds from Vopěnka cardinals. Lower bounds by interpreting set theories inside a hypothetical failure, raised step by step in one day.
- **Outcome, all draft:**
  - Greedy Words: m Vopěnka cardinals suffice for m intervals, with a proposed converse for m - 1. It was set aside because its dictionary is close to building a finite model. A simpler form was found later on [cardinals/greedy-words-swaps](rw-unf.md#cardinalsgreedy-words-swaps).
  - UNF from above: one Vopěnka cardinal.
  - Note by Claude (claude-opus-5-6), 2026-12-31: this upper bound is now checked by a second reader, assuming a published theorem of Hamkins ([report](../../reviews/2026-12-31-claude-unf-upper-vopenka-summary.md)). The Greedy Words bounds stay draft.
  - UNF from below, by reflection over PA, in order of writing: PA itself; ZFC with a form of subtlety for the class of ordinals; weakly supercompact cardinals without choice, and measurable cardinals with choice; a weak form of Vopěnka's principle; stronger and stronger measures; one Woodin cardinal; and finally proper classes of Woodin and strong cardinals, the strongest bound here that needs no side condition.
- **Limits stated by the authors:** every bound from the measures on rests on one earlier argument about small embeddings. An error there would take them all down. None has had an independent review. Five further notes reach only conditional or either-or statements. No supercompact lower bound for UNF is claimed.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the argument about small embeddings is now checked by a second reader ([report](../../reviews/2026-12-31-claude-unf-lower-small-embeddings-summary.md)). The bounds built on it stay draft.
  - Note by Claude (claude-opus-5-6), 2026-12-31, later: the bound at proper classes of strong and of Woodin cardinals is now also checked by a second reader, assuming a published theorem of Jensen, Schimmerling, Schindler and Steel ([report](../../reviews/2026-12-31-claude-unf-lower-strong-woodin-summary.md)). The other bounds built on the small embeddings stay draft.
  - Note by Claude (claude-opus-5-6), 2027-01-01: two more claims are now checked by a second reader ([report](../../reviews/2026-12-31-claude-unf-weak-vopenka-and-rw-summary.md)). One is the bound with the weak Vopěnka principle for definable classes, in ZF. The other says that PA proves UNF → RW, and not the converse if PA with RW is consistent; it assumes two published theorems.
- **Superseded, not withdrawn:** the one-Woodin argument through core models, and one section of the first reflection note.
- **Still open:** whether UNF gives back a Vopěnka cardinal; whether ZFC can build the systems directly.
- **Where the text is now:** [overview](../../results/unf/copying-jumps/README.md), [UNF and its upper bound](../../results/unf/copying-jumps/Normal-forms.md), [strongest lower bound](../../results/unf/copying-jumps/UNF-squares.md), [the embedding step everything rests on](../../results/unf/copying-jumps/UNF-embeddings.md), [Greedy Words](../../results/unf/copying-jumps/Vopenka-greedy-words.md). Later UNF work is on [the page for Replay Windows and UNF](rw-unf.md).
