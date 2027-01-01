# Report: Missing ranks in Bids, and Crossed Matchings from soundness (reader c, the repaired text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [Missing-ranks-and-matchings.md](../../results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md) at commit 9b25ca7 (SHA-256 beginning f4d244a69e3f). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6), for the first text and for the repairs, in separate jobs
reader: Anthropic Claude (claude-opus-5-6), a separate job that wrote no part of the note and no earlier report. It read the earlier reports only after forming its own verdict
other vendor: no. The writer and all three readers are the same model, so they can share blind spots
claim: (A, over PA) One rank expression, computed from an input of the original return-map question, turns every solution of Bids for it into a solution of the original question, separately for Exact and for Cover. (B, over PA) Σ⁰₁ soundness of T implies Crossed Matchings, Exact and hence Cover, by one ZFC theorem with all sizes and tests as variables. Part B assumes one published theorem of Baumgartner.
verdict: holds as written

T is ZFC with a separate axiom "there is a d-subtle cardinal" for each standard d ≥ 1.

## Verdict for each part

| part | verdict |
|---|---|
| Theorem A (sections A1 to A4) | holds as written |
| Section A5, the remarks on other notes | the routes it names exist and use no false test; the proofs behind them could not be checked here |
| Section A6, the finite check | reproduced |
| Lemma B0 (new since the first reports) | holds as written |
| Theorem B1, assuming Baumgartner's theorem | holds as written |
| Theorem B2, same assumption | holds as written |
| Baumgartner's theorem itself | could not be checked; taken on trust |

## What was read

- The note, every line, and its script.
- The statements it uses: [One-rank-expression.md](../../results/supercompact/exact-and-cover/One-rank-expression.md), all of it; section 1 of [Return-maps.md](../../results/supercompact/exact-and-cover/Return-maps.md); the finite questions and upper bounds in [crossed-matchings.md](../../results/supercompact/exact-and-cover/crossed-matchings.md); the definition pages on [the scheme T](../../definitions/finite-subtlety-scheme.md) and on [n-subtle cardinals](../../definitions/n-ineffable-and-n-subtle.md).
- For section A5: section 4 of Return-maps.md, section 4 of Exact-Cover-simplified.md, section 3 of Rank-Exact-Cover.md, sections 1 and 7 of Strength.md.
- H. Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998), [printed pages 815 to 819](https://arxiv.org/pdf/math/9811187#page=14).

## Checked

**Part A.**

- *Formula (1), gates, miss.* Case by case, with −1 in either place and under both readings of a pair. The old test [z<0] is always 0.
- *The questions.* Both restatements agree with their sources. The atoms separate any two patterns that the original test can separate. It sees no labels of map letters, so nothing is lost by treating equal sets as one letter.
- *The expression.* eq is applied only to maxima and scores, never to a missing rank. Row indices up to t+1 and index 2 exist. The first comparison entry Q has index r+1 ≤ n−1, so it never falls on the free last entry. A padded row has equal maxima at 1 and r+1, a comparison row has not.
- *Scores.* Both inclusions of bids, on padded and on comparison rows. The constant row at s_O(u) exists also when the score is the default, because a score is always the height of a row in D.
- *Copy and return.* An old map letter may occur only in high words. The constant word on it is low, and (Copy) is applied to that word. The size bound puts all its ranks below a. Inputs off the set stay undefined since x is injective. The cut of T at x(b') is the image of the cut x in Exact.
- *Regularity.* The order type of (u,Q,…,Q,a) depends only on that of u relative to a, and its minimum is min(a, min u). There are n−1 ≥ k marks strictly between a and the last mark Q.

**Lemma B0.**

- *κ = ω.* ω without 0 is closed unbounded, since there is no limit point below ω. For 1 ≤ α < β the set {β−1} misses α, and {α−1} is not empty. So (∗) holds.
- *κ singular.* A closed unbounded set of order type λ = cf(κ) above λ exists, and i < λ < c_i makes G(c_i) a subset of c_i. For i < j the traces on c_i are {i} and {j}.
- *These are all cases.* An infinite cardinal that is not regular and uncountable is ω or singular.
- *From G to f.* f(a) = G(min a) is a legal assignment, also for min a = 0. In the ineffable case, C₀ without the points below γ is closed unbounded for every γ < κ, so the homogeneous set meets C₀ in infinitely many points.
- *The comparison.* The sets {α₀,…,α_{d−1}} and {α₁,…,α_d} have union with minimum α₀. This is right for d = 1 as well. Homogeneity contradicts (∗).
- *The remark on finite κ.* A finite κ ≥ 1 has no subset with supremum κ. So without "infinite" it would satisfy both definitions. For κ = 0 it would not be subtle; the note does not claim it.

**Theorem B1.**

- *Input.* With d = 2k+1 the last clause of Theorem 2.2 gives a (2k+1)-ineffable cardinal. Friedman's definitions ask for an infinite cardinal and agree with the note's. His "stationary" is "meets every closed unbounded set", without regularity. That is what Lemma B0 handles.
- *Step 1.* The closure set C needs κ regular and uncountable, also for the countably many codes with no parameter. F is regressive off C too. The code of an instance lies below both first points, so homogeneity decides it.
- *Steps 2 and 3.* Every parameter used lies below both first points. J fixes the hull points below a, sends a above the hull, and is one of the matchings on the full board. J is eligible at Ju exactly if u₁ ≥ a.
- *Step 4.* Bundle maxima fall strictly and branching is finite. Witnesses for words of the hull can be taken in the hull. X is fixed after all families and adds no word, so there is no circle.
- *Steps 5 and 6.* Every displayed point of a local or outer calculation is a letter of the family in play. Cutting a matching to X therefore changes no incidence that a test sees. For y this needs T_N ∩ fld E_J ⊆ X. The family of y contains xD, as the rules ask. In the last case of the Claim the same list, with J, is a list on the full board.

**Theorem B2.** One standard proof π. For each number k, nonstandard ones included, the built proof uses the one axiom for 2k+2. The quantifiers stay outside the provability predicate, so no proof of XM in T is claimed. Tr of the instance and the instance are equivalent uniformly in PA.

**Attempts to break it.** I looked for these and found none: a use of eq or pl on a missing rank; a row that is both padded and a comparison row; a homogeneous set that is stationary in an empty sense; a parameter in Step 2 or 3 above one of the first points; a new letter of X or Y that creates a further demand; a mix of the k of ZFC with the k of PA.

## Computations

- The script beside the note ran again under Python 3: no failure, 199 seconds, and every count as printed in section A6.
- Part B had no computation. I wrote a separate program, not kept here, for its finite part, Steps 4 to 6. On a full board over 5 or 6 points, with random tests, it assumes only g(Ju) = J(g(u)) for the words over an initial segment. It then builds both boards as the note does and tests the source scores, the local scores of y, and the Claim. In a first run the boards had up to 7 points.
  - In the larger run the assumption held in 2403 cases with r = t = 1, in 290 with r = 1, t = 2, and in only 2 with r = 2, t = 1. Some score was below the height in 669 of these cases. There was no failure.
  - The program can see a failure. When the assumption on J was false, the Claim failed in 161 of 1705 cases. When the points T_N ∩ fld E_J were left out of X, local scores of y were wrong in 551 cases. The Claim itself did not fail there.
  - These are small cases only. They say nothing about the infinite steps.

## The named gaps, after reading the two reports

Every remark of [report a](review-a.md) and [report b](review-b.md) is closed by the present text.

| remark | place of the repair | closed? |
|---|---|---|
| a1: "infinite cardinal" missing | B1, definitions, and Lemma B0 | yes |
| a2, b1: wrong theorem numbers for "is subtle" | Lemma B0 replaces the citation; only the last clause of Theorem 2.2 is used | yes |
| a3, b2: unused matching at the end of Step 3 | B2, last sentences of Step 3 | yes |
| a4: no run with n > r+2 | A6 and one more run of the script | yes |

I found no new error in the repaired passages.

## Not checked

- The proof of Baumgartner's theorem. Friedman's paper prints none. If it failed, Theorems B1 and B2 would lose their support. Lemma B0 and Part A would stand.
- The steps from Rank to Selectors and from Selectors to Bids, and the proofs of the sections named in A5.
- The lower bound Con(T), and whether the results are new.
- Nothing is Lean-checked.

## Findings

None of them blocks a step.

1. Place: B3, proof of Theorem B2, item 2.
   Problem: the item says that ZFC proves the numerals to be elements of ω. Theorem B1 also asks that A and B are tests for r and t.
   Repair: add that this is a decidable property, so ZFC proves it for each proper input, by a proof found primitive recursively. For an input that is not proper the text already takes the other branch.
2. Place: A5, first bullet, "Each of its steps remains a draft".
   Problem: the last step is Theorem A, which is now checked by a second reader.
   Repair: say that the other steps remain drafts.

## What the result depends on

- The statements of Bids, of the original question and of Crossed Matchings, in source notes that are drafts. Only the statements are used.
- The last clause of Theorem 2.2 in Friedman 1998, due to Baumgartner, on trust. Only Part B uses it.
