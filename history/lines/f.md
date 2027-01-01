# History: Full-Domain Triples (F)

Written by Claude (claude-opus-5-6) on 2026-12-31 from survey notes on the 22 branches of this line in the project's private working repository, their commit dates, and the imported write-ups. Not peer reviewed.

This page lists what was tried on the principle F, branch by branch, in the order of the work. The write-ups were made by OpenAI Codex (GPT model; the sources do not name the version) under the direction of Tsvi Benson-Tilsen. The proofs were not checked for this page. The Lean work on F has [its own page](lean.md).

## What you need to know first

**F** is the Full-Domain Triples principle. For every k it asks for a finite multiplication table that obeys the left-distributive law x(yz) = (xy)(xz), has an identity-like label, and ranks its labels in levels by a three-step test. Among the levels, k are marked. For every three marked levels a < b < c, some row must start at a, send a to b and send b to c. For each further mark d above c, such a row can be chosen that sends *every* level below c, marked or not, to a level below d. The exact definition is in the [main note on F](../../results/f/full-domain-triples/README.md).

**PA** is Peano arithmetic. **ZFC** is the usual axiom system of set theory. **Reflection for T** means the arithmetic sentence "every statement of the form *this search halts* that T proves is true". It is a little stronger than saying that T is consistent.

A **lower bound** for F says that F implies reflection (or consistency) for a strong theory. An **upper bound** says that a large cardinal axiom proves F.

**Almost huge**, **huge**, **almost 2-huge** and **2-huge** are large cardinal axioms near the top of the known hierarchy, in increasing strength. They say that there is a map of the universe of sets into a part of itself which preserves truth, with a part that is closed under long sequences.

**Status words.** *Draft* means a paper argument with no independent check. *Checked by a second reader* means a recorded review; here the readers were AI agents. Nothing in these 22 branches is Lean-checked. Weaker bounds in both directions are Lean-checked elsewhere; see [the Lean page](lean.md).

## Two warnings that hold for the whole page

- Every claim that F implies something about large cardinals rests on earlier steps: a translation of set theory into finite tables, an argument with two copies, a forcing argument, and a translation of proofs into PA. The notes say that these were not rechecked from end to end.
- Two questions stayed **open** throughout: does one huge cardinal prove F? Does F give reflection for ZFC with one huge cardinal?

## Where things stand

| question | best answer on these branches | status |
|---|---|---|
| upper bound | ZFC with one almost 2-huge cardinal proves F; weaker hypotheses about maps between ranks also suffice | checked by a second reader for almost 2-huge and for the hypothesis B, assuming a tree construction that is also checked by a second reader ([report](../../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)); draft for the weaker ones |
| lower bound | F implies reflection for a theory called T\_\*, which includes ZFC with a proper class of extendible cardinals | draft, conditional on the earlier steps |
| F from one huge cardinal | one longer row is missing | open |
| reflection for one huge cardinal from F | reduced to questions about one measure and one list of tests | open |

## First notes, 27 December 2026

### cardinals/f-and-hugeness-explained

- **Dates:** 27 December 2026, one commit.
- **Question:** what does F say, why do the gaps between marks matter, and how is it related to 2-hugeness and to the Laver period principle (the statement that certain periods in Laver's tables grow without bound)?
- **Approach:** an explanation with a worked 45-label table, plus short proofs of the level laws.
- **Outcome:** draft. Over PA the Laver period principle implies F. The converse fails if ZFC with a 2-huge cardinal is consistent; this uses a theorem from Hu's preprint. The almost-huge lower bound is only cited, as provisional.
- **Dead ends:** none recorded.
- **Text:** [results/f/f-and-hugeness-explained](../../results/f/f-and-hugeness-explained/README.md). A five-page PDF version is not published.

### cardinals/f-hugeness-literature-review

- **Dates:** 27 December 2026, one commit.
- **Question:** had anyone already stated or proved F?
- **Approach:** a literature search, plus small proofs and a computer search in subalgebras of Laver tables.
- **Outcome:** draft. No earlier statement was found. Whether F is new stays open. The closest earlier work is by Van Name, Dougherty and Jech, Hu, and Friedman. The Laver period principle implies F, with witnesses inside the classical tables. The recorded computation found no subalgebra with five marks and all triples, up to exponent 23. It was not rerun for this page.
- **Dead ends:** adding six labels to one table destroys its only good set of four marks, so extra labels can do harm. The section on the project's own bounds is older than the results of f-columns-and-reflection.
- **Text:** [review](../../literature/f-hugeness/F-hugeness-literature-review.md) and [entry page](../../literature/f-hugeness/README.md).

### cardinals/f-exact-structural-reflection

- **Dates:** 27 December 2026, one commit.
- **Question:** how strong is F, from below and from above?
- **Approach:** a rising series of lower bounds, and an upper bound from maps between ranks (initial pieces of the universe of sets).
- **Outcome:** draft, conditional as said above. Lower bounds: reflection for ZFC with an extendible cardinal, then with an almost huge cardinal, then with an almost huge cardinal below an extendible one, and then for a strictly rising sequence of theories of "exact structural reflection". Upper bounds: one almost 2-huge cardinal proves F. So does a weaker hypothesis, called B there.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the two upper bounds are now checked by a second reader, assuming the tree construction in the [upper referee report](../../results/f/full-domain-triples/reports/F-upper-bound-audit.md), which is a draft ([report](../../reviews/2026-12-31-claude-f-upper-almost-2-huge-summary.md)). The lower bounds stay draft.
  - Note by Claude (claude-opus-5-6), 2026-12-31, later: that tree construction is now also checked by a second reader ([report](../../reviews/2026-12-31-claude-f-tree-algebra-summary.md)).
- **Review:** the folder holds review reports by AI agents. The parts read for this history report no fatal error in the new steps, given the earlier ones. The imported files are still marked draft.
- **Limits and dead ends:** no result about one huge cardinal. The union of the rising sequence was left open here; the next branch proposes an answer.
- **Text:** [README](../../results/f/exact-structural-reflection/README.md), [lower bound](../../results/f/exact-structural-reflection/F-exact-structural-reflection.md), [upper bound](../../results/f/exact-structural-reflection/F-almost-2-huge-upper.md).

### cardinals/f-columns-and-reflection

- **Dates:** 27 December 2026, 18 commits. It continues f-exact-structural-reflection.
- **Question:** can the lower bound for F be raised? How strong is the one-column principle C, a weaker statement taken from the proof?
- **Approach:** maps that preserve truth in higher ranks of the final model of ZFC.
- **Outcome:** draft, conditional. The top of the chain is reflection for the theory T\_\*. There is also an answer for the union left open before. For C: F with 5n+3 marks implies C with n, over PA. F implies reflection for PA + C, so PA + C does not prove F unless it is inconsistent.
  - Note by Claude (claude-opus-5-6), 2027-01-01: the results about C in this item are now checked by a second reader, assuming the coding templates in the [lower referee report](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md), which is a draft ([report](../../reviews/2026-12-31-claude-f-one-column-separation-summary.md)). The bounds by set theories stay draft.
- **Corrected:** the first note on C proposed to prove C from a certain scheme of axioms. That was the wrong implication. Under the lower bounds and consistency, the scheme does *not* prove C. What stays open is whether reflection for the scheme implies C. The correction is in [C-endpoint-upper.md](../../results/f/columns-and-reflection/C-endpoint-upper.md).
- **Dead ends:** two routes did not reach their goal and are marked open: [auxiliary comparison](../../results/f/columns-and-reflection/F-auxiliary-comparison.md), where a closure property was not obtained, and [shared columns](../../results/f/columns-and-reflection/F-shared-columns.md), where a crossing was obtained only at height one. [F-full-rank.md](../../results/f/columns-and-reflection/F-full-rank.md) goes around both.
- **Text:** [README](../../results/f/columns-and-reflection/README.md), then [the strongest lower bound](../../results/f/columns-and-reflection/F-truth-above-the-image.md).

### cardinals/f-variable-prefixes

- **Dates:** 27 December 2026, two commits.
- **Question:** can the upper bound for F be lowered?
- **Approach:** ask the maps to agree on one value at a time and not on a whole rank.
- **Outcome:** draft; no review is recorded. The new hypothesis, called D in that note, proves F. (It has nothing to do with the Deletion principle, also called D.) Weaker reflection statements also suffice. A second note needs only one map per triple. Whether its bound is strictly lower is open.
- **Dead ends:** a much weaker hypothesis handles only triples whose first two marks are neighbours. Two natural ways to fill in the other triples fail. Under consistency, that weak hypothesis cannot prove the four-mark axiom of the note. Whether it still proves F is open.
- **Text:** [README](../../results/f/variable-prefixes/README.md) and [single maps](../../results/f/variable-prefixes/single-maps.md).

### cardinals/f-proof-lengths

- **Dates:** 27 December 2026, one commit.
- **Question:** how long must a proof of F be for one fixed number of marks?
- **Approach:** count symbols in shortest proofs, for a stated version of elementary arithmetic.
- **Outcome:** draft, with no review, as the note says. Seven marks need more than 10^100 symbols. Four marks fit within that budget. Five and six are open. A second result, infinitely many large jumps in proof length for ZFC, is conditional: it assumes that F is true and that the proposed reflection bound for an inaccessible cardinal holds.
- **Dead ends:** the method gives no specific hard case for PA or ZFC.
- **Text:** [note](../../results/f/proof-lengths/F-proof-lengths.md) and [README](../../results/f/proof-lengths/README.md).

## Other ways to state F

### cardinals/f-partial-functions

- **Dates:** 27 December 2026, one commit.
- **Question:** can F be stated with a list of partial functions on a finite set of numbers?
- **Approach:** replace the table by such a list with one composition law.
- **Outcome:** checked by a second reader. The statement is equivalent to F over PA, with a loss of one mark. Three AI agents reviewed it. Two of them read the full draft and passed the theorem. Small cases were also tested by program.
  - Note by Claude (claude-opus-5-6), 2027-01-01: two further readers confirm the theorem ([report](../../reviews/2026-12-31-claude-pf-equivalence-alone-summary.md)).
- **Dead ends:** none recorded.
- **Text:** [proof](../../results/f/partial-functions/README.md) and [review](../../results/f/partial-functions/REVIEW.md).

### cardinals/f-probabilistic-square-roots

- **Dates:** 27 December 2026, four commits.
- **Question:** can F be stated as "a random sample succeeds with probability close to one"?
- **Approach:** copy labels so that good choices become likely, then recover a good choice from high probability.
- **Outcome:** checked by a second reader. The statement is equivalent to F over PA, with explicit bounds. Three AI agents judged both directions sound on paper.
  - Note by Claude (claude-opus-5-6), 2026-12-31: two further readers confirm the theorem ([report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)).
- **Corrected:** the reviewers found a clash of notation in the theorem, which was repaired.
- **Text:** [proof](../../results/f/probabilistic-square-roots/README.md) and [review](../../results/f/probabilistic-square-roots/REVIEW.md).

### cardinals/f-symmetric-coequalizers

- **Dates:** 27 December 2026, one commit.
- **Question:** can F be stated in the language of finite categories, with coequalizers (a general form of quotient) and coimages?
- **Approach:** start from the square-roots form and translate it.
- **Outcome:** draft. The categorical form is equivalent to F over PA. Finite checks on tables with 8, 16 and 31 labels are recorded. No review is recorded.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the equivalence is now checked by a second reader ([report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)).
- **Dead ends:** if one of the conditions (being a functor) is dropped, the statement becomes elementary, so that condition carries the strength.
- **Text:** [README](../../results/f/symmetric-coequalizers/README.md).

### cardinals/f-words-and-cuts

- **Dates:** 30 December 2026, six commits.
- **Question:** is there a shorter statement of F, and what do extra quantifiers buy?
- **Approach:** simplify the partial-function form to a question about finite words of many different lengths.
- **Outcome:** draft; no review is recorded. The word form is equivalent to F over PA, with a loss of one mark each way. There are also equivalent forms with three and four blocks of quantifiers, a form that colors terms, and a form with prefix trees.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the equivalence of the word form is now checked by a second reader ([report](../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md)). The other forms stay draft.
- **Dead ends:** a restricted computer search for exponents 5 to 18 found no example with four lengths. Some preliminary ideas about Replay Windows were set aside.
- **Text:** [README](../../results/f/words-and-cuts/README.md), [quantifiers](../../results/f/words-and-cuts/Quantifiers.md), [terms](../../results/f/words-and-cuts/Terms.md), [set-aside ideas](../../results/f/words-and-cuts/Preliminary.md).

## Inner models, 27 and 28 December 2026

These three branches are stacked: each contains the one before it. They ask what F says in the light of recent work on inner models, which are well-behaved smaller universes of sets.

### cardinals/f-hod-and-hugeness

- **Dates:** 27 December 2026, one commit.
- **Question:** how close is F to reflection for a huge cardinal?
- **Approach:** combine the theory T\_\* with the HOD Hypothesis, a conjecture of Woodin. It says that the inner model HOD is close to the full universe.
- **Outcome:** draft, conditional. F gives one of two things: reflection for ZFC with a proper class of superhuge cardinals, or reflection for T\_\* together with the failure of the HOD Hypothesis.
  - Note by Claude (claude-opus-5-6), 2027-01-01: the step from reflection for T\_\* to these two cases is checked by a second reader ([report](../../reviews/2026-12-31-claude-f-hod-hugeness-dichotomy-summary.md)). The result from F stays a draft, because the bound for T\_\* is a draft.
- **Open:** the second case was not ruled out. A certain partition of a stationary set would be enough for a huge cardinal, and it was not found.
- **Text:** [README](../../results/f/hod-and-hugeness/README.md).

### cardinals/f-goldberg-n

- **Dates:** 27 December 2026; one new file on top of f-hod-and-hugeness.
- **Question:** can the HOD Hypothesis be avoided by using a canonical inner model from recent work at Berkeley?
- **Approach:** apply that model inside the theory T\_\*.
- **Outcome:** draft, conditional also on parts of an outside manuscript that the note did not verify. F gives reflection for ZFC with a proper class of extendible cardinals and a model of a theory without the Axiom of Choice that has determinacy and huge-type measures.
- **Dead end:** one natural way to recover Choice, by concentrating the measure on a well-ordered family, is impossible, even after small forcing.
- **Text:** [README](../../results/f/canonical-model/README.md).

### cardinals/f-goldberg-converse

- **Dates:** 28 December 2026; one new file on top of f-goldberg-n.
- **Question:** do the maps in that canonical model prove F?
- **Approach:** compare the extracted theory with F, then ask what must be added.
- **Outcome:** the converse is refuted, conditionally. Given the earlier steps and consistency, the extracted theory does not prove F, and its reflection does not imply F over PA. Draft: one extra extension of one map, with two transfer properties, is enough for F. How this hypothesis compares with hugeness is not stated.
- **Dead end:** the attempt to reverse the exact lower bound was given up.
- **Text:** [README](../../results/f/canonical-model-converse/README.md).

## Repairing tables, 28 December 2026

The next nine branches form one straight line on top of f-goldberg-converse. Each contains all the earlier ones. The published files come from the last, f-rank-and-extensions, which holds the newest copy of every note.

Two families of weaker tests appear here. **W\_1, W\_2, and so on** ask that a row pass the full-domain test after one step, two steps, and so on along a walk. **E\_1, E\_2, ... and E\_\*** ask similar things with every test at one common last mark; E\_\* has no limit on the number of steps.

### cardinals/f-huge-one-extension

- **Dates:** 28 December 2026.
- **Question:** does one huge cardinal supply what the one-extension proof of F needs?
- **Approach:** build the required rows directly from a huge embedding.
- **Outcome:** draft. A huge cardinal gives both transfer properties and rows of many lengths. One longer row is missing, so F from one huge cardinal stays open.
- **Dead end:** taking that row from a longer map between ranks asks for too much. Huge and even superhuge cardinals cannot prove that hypothesis, if they are consistent. This is not a lower bound on F.
- **Text:** [README](../../results/f/huge-one-extension/README.md), continued in [blocks.md](../../results/f/rank-and-extensions/blocks.md).

### cardinals/f-two-tests

- **Dates:** 28 December 2026.
- **Question:** which part of the full-domain clause does the work?
- **Approach:** replace the clause by two tests of single values.
- **Outcome:** draft. A weaker principle with these two tests is enough for the two-copy construction in the lower bound.
- **Dead end:** a 54-element table shows that two good rows can conflict locally. It does not separate any general principles.
- **Text:** [README](../../results/f/two-tests/README.md).

### cardinals/f-compatible-rows

- **Dates:** 28 December 2026.
- **Question:** do the two tests give compatible rows if the rows may be chosen again?
- **Approach:** describe F exactly by walks through the table, and define the limited versions W\_1, W\_2, and so on.
- **Outcome:** draft. Choosing again on the same marks can fail: any table with at least five marks can be changed into one where it fails.
- **Corrected:** the second-step test was first stated wrongly for the case where the first endpoint exceeds the cut. The published copy has the fix and says so.
- **Text:** [README](../../results/f/compatible-rows/README.md).

### cardinals/f-stretched-probes

- **Dates:** 28 December 2026.
- **Question:** how far can choosing rows again improve a table that passes only the one-step test?
- **Approach:** replace single levels by finite blocks of levels.
- **Outcome:** draft. Any one-step table with at least four marks can be stretched so that no new choice of rows passes two steps with the test points fixed, and none passes three steps even with new test points.
- **Limit:** this is about repairing one given table. It does not refute the general implication from W\_1 to W\_2.
- **Corrected:** one justification was fixed on a later branch. The published copy is the corrected one.
- **Text:** [README](../../results/f/stretched-probes/README.md).

### cardinals/f-strict-overlap

- **Dates:** 28 December 2026.
- **Question:** does that obstruction survive if some marks may be dropped?
- **Approach:** thin out the marks.
- **Outcome:** draft. It does not survive: the bad pattern of rows can be thinned away. The two-step failures that remain have a restricted form. Whether W\_1 implies W\_2 stays open.
- **Text:** [README](../../results/f/strict-overlap/README.md).

### cardinals/f-common-endpoint

- **Dates:** 28 December 2026.
- **Question:** can all tests be moved to one common last mark?
- **Approach:** compare the W tests with the E tests.
- **Outcome:** draft. For one and two steps the two kinds are equivalent, with a polynomial loss in the number of marks. At any fixed number of steps, a failure that remains must return to an earlier mark.
- **Text:** [README](../../results/f/common-endpoint/README.md).

### cardinals/f-returns

- **Dates:** 28 December 2026.
- **Question:** can such returns be controlled at every length?
- **Approach:** analyse what a large system passing the E\_\* test must contain.
- **Outcome:** draft. It contains a table for F, or a named pattern of returns, or many different actions made from few rows. That E\_\* implies F is not proved and stays open.
- **Text:** [README](../../results/f/returns/README.md).

### cardinals/f-square-counterexample

- **Dates:** 28 December 2026.
- **Question:** does a bound on the number of generators bound the number of levels? The note on returns had asked this, in order to control the third case above.
- **Approach:** build explicit tables from finite sets of numbers.
- **Outcome:** the hoped-for bound is refuted, on paper. Two generators give tables of the two-step kind with any number n ≥ 4 of levels. F and E\_\* are not refuted, because these tables lack the extra tests.
  - Note by Claude (claude-opus-5-6), 2026-12-31: the theorem behind this refutation is now checked by a second reader ([report](../../reviews/2026-12-31-claude-square-generators-counterexample-summary.md)). The other parts of the note stay draft.
- **Retracted in part:** section 5 of [thresholds.md](../../results/f/square-counterexample/thresholds.md) made a conditional statement whose two assumptions cannot hold together on long lists when n ≥ 4, so it says nothing there. A correction stands at the top of that file. [return-descent.md](../../results/f/square-counterexample/return-descent.md) gives the argument and a replacement.
- **Text:** [README](../../results/f/square-counterexample/README.md).

### cardinals/f-rank-and-extensions

- **Dates:** 28 and 29 December 2026. The end of the line, with 123 commits counted from its start on 27 December.
- **Question:** two at once. From above: which maps between ranks prove F? From below: does F give reflection for ZFC with a huge cardinal?
- **Status of everything here:** draft. Both goals stay open.

**The side of ranks and finite tables** is in [rank-and-extensions](../../results/f/rank-and-extensions/README.md).

- A strong hypothesis about ranks is equivalent to counting the critical points of maps ([spectrum.md](../../results/f/rank-and-extensions/spectrum.md)).
- One triple from the weak hypothesis of f-variable-prefixes gives every pattern of tests without crossings ([noncrossing.md](../../results/f/rank-and-extensions/noncrossing.md)).
- **Dead end:** products, subtables and quotients of tables that come from ranks will not prove F from that weak hypothesis ([crossings](../../results/f/rank-and-extensions/crossings/README.md)).
- **Dead end:** a huge cardinal gives longer rows than before, but still too short ([blocks.md](../../results/f/rank-and-extensions/blocks.md)). [factor.md](../../results/f/rank-and-extensions/factor.md) names the missing condition.
- [crossings.md](../../results/f/rank-and-extensions/crossings.md) and [iteration.md](../../results/f/rank-and-extensions/iteration.md) are partial constructions that do not yet help the lower bound.

**The side of one huge cardinal** is a chain of eleven notes of 29 December. All of them are conditional on the earlier lower-bound steps. A *selector* here is a function that picks one element from each set of a certain kind. A measure is *normal* if every selector is constant on a large set, and normality is what hugeness needs.

1. [normality](../../results/f/normality/README.md): one list of questions about the measure realizes every pattern of answers.
2. [selector-lists](../../results/f/selector-lists/README.md): handling lists of selectors is equivalent to a weak form of stationary reflection, called W in these notes.
3. [bounded-reflection](../../results/f/bounded-reflection/README.md): W reduces to agreement at one point.
4. [agreement](../../results/f/agreement/README.md): exact agreement holds on bounded parts. The full inclusion is missing.
5. [agreement-branches](../../results/f/agreement-branches/README.md): W is equivalent to another known kind of reflection. Trees without branches block one route.
6. [common-parameter](../../results/f/common-parameter/README.md): one parameter serves bounded sets of lengths, but the map still depends on the bound.
7. [lift-barriers](../../results/f/lift-barriers/README.md): examples where the bounded parts exist and the full inclusion fails. They use other maps than the ones in the problem.
8. [comparison-codes](../../results/f/comparison-codes/README.md): chains of measures below the covering measure.
9. [upper-seeds](../../results/f/upper-seeds/README.md): one upper measure, and one selector that tests what remains.
10. [normal-cut](../../results/f/normal-cut/README.md): a normal measure whose bounded parts witness almost hugeness, and a test for W with one list.
11. [answer-set](../../results/f/answer-set/README.md): the set of answers is large in a weak sense seen from outside. The last step, called generic capture, is open.

Even a proof of W would not finish the argument. Normality for all selectors at once is a separate step.
