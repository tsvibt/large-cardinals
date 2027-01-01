# Report: Missing ranks in Bids, and Crossed Matchings from soundness

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from `results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md`, which was not yet committed (working copy on top of commit d08aa46d5654; SHA-256 of the file begins 24c8cbdfa3200a0b). Nothing here is peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b. I did not write the note and did not see the other reader's report.
other vendor: no. Writer and reader are the same model, so they may share blind spots.
claim: (A, over PA) For every input (r,t,k,B₀) of the original return-map question, with n = max(r+2, t+1, k+1), there is one rank expression E, computed from the input, such that every Bids solution for (n,E) gives a solution for (r,t,k,B₀). This holds separately for Exact and for Cover. (B, over PA) Σ⁰₁ soundness of T implies Crossed Matchings, Exact and hence Cover, by one ZFC theorem: a (2k+2)-subtle cardinal gives a finite witness for the instance.
verdict: holds as written

Counts: 0 errors, 0 gaps, 2 small points of wording or citation. Part B takes Baumgartner's theorems on trust, as the note says.

## What was read

- The note, line by line, and its script `check-missing-ranks.py`.
- For the definitions: `One-rank-expression.md` (section 1 and "B ⇒ O" in section 5 closely), `Return-maps.md` (sections 1 and 4 closely), `crossed-matchings.md`, `definitions/finite-subtlety-scheme.md`, `definitions/n-ineffable-and-n-subtle.md`, `principles/xm.md`.
- For section A5: `Strength.md` sections 1, 6 and the start of 7, `Rank-Exact-Cover.md` section 3, `Exact-Cover-simplified.md` section 4. I read these to see that the named routes exist. I did not check their proofs.
- H. Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998), 803–893, [arXiv copy](https://arxiv.org/pdf/math/9811187#page=15), printed pages 815 to 819.
- After I had my own verdict on both parts, the opening sections of the earlier summary `2026-12-31-claude-ec-xm-friedman-lower-summary.md`. While collecting definitions I also saw the first 40 lines of `2026-12-31-claude-ec-xm-subtle-upper-b.md`. They contain that reader's verdict on the source's proof from an ineffable cardinal.

## Checked: Part A

1. *Statements.* The Bids question in A2 agrees with section 1 of the source, and so does the original question. The atoms of A2 give every table on the patterns that a test may see. Ties are "neither is smaller, both defined". The source lets a test apply a map once only, and the note does too.
2. *Formula (1) and the gates.* For q = −1 the interval is empty, and a member −1 is never counted. So (1) holds for all p, q ≥ −1. The old test [z<0] is always 0. The new one is 1 exactly at z = −1. Under the other reading of pairs, cl gives 1, 0, 0 at 1, 0, −1.
3. *pl, eq, Pad, Con.* The rank of the maximum is |S|−1, so pl is right. The function eq is applied only to maxima and scores, which are never missing.
4. *The expression.* Starting values and operations are only the allowed ones. Row indices up to t+1, and index 2, exist because n ≥ t+1 and n ≥ 3. A padded row has equal entries 1 and r+1 (as maxima), and a comparison row has entry 1 below entry r+1. So the two cases are disjoint, also for r = 1, where the block of copies of Q may be one entry.
5. *Scores.* On padded rows I redid the induction in both directions. The constant row at the height of the first letter of v₁ is in D by choosing maxima. Unused lower rows are never read. On comparison rows the bid is the score of P(u). That number is an attained height, so its constant row exists and lies below Q. It is smaller than the default.
6. *Closure, copy, letters.* Padding commutes with choosing entries and with x. The size condition makes every rank in an old set a number below a, which x fixes. This gives the copy rule at every old point, also at points that are not letters, and including undefined values. The constant word at an old map letter is in the family, which makes the copied letter available.
7. *Return map.* T has at least b+1 members, so x(a) > b > b'. The initial section of T through x(p) has maximum x(p) and contains 0 and x(a), so it is a nonsingleton at the right height. Exact gives the inverse of x after the cut. Cover gives a value at each copied point.
8. *Regularity.* The row (u,Q,…,Q,a) consists of marks and ends in a. Its minimum is min(a, min u), and its order type depends only on that of u relative to a. With n−1 marks strictly between a and Q, the choice n ≥ k+1 is enough.
9. *Base theory.* All objects are finite, and the inductions are on decidable statements.

## Checked: Part B

1. *Statement.* The displayed rules agree with the source. Scores are counted among the displayed points, which makes the class of tests at least as large as in the source. Exact gives Cover with the same witness.
2. *Published input.* The definitions in the note are Friedman's. His Theorem 2.2 says that below a (k+1)-subtle λ there are λ many k-ineffable cardinals, for k ≥ 1. With 2k+1 for his k this is what is used. Theorem 2.3 gives strong inaccessibility.
3. *Full board.* It is a set structure, so satisfaction is definable, and r and the tests can be variables. The well-order gives definable Skolem functions.
4. *Step 1.* The set C is closed and unbounded. F is regressive, off C as well. Extending a shorter tuple by later points of S is possible, as S is unbounded. Both parameter tuples have codes below the smaller first point.
5. *Step 2.* The parameter ξ lies below both first points when a₁ ≤ b₁, and the general case follows by symmetry. Types with fewer letters than r are covered, since ℓ ≤ 2k+1.
6. *Step 3.* The map e is well defined and elementary. For a point β < a of the hull, the parameters β, h₁,…,h_k lie below both a and a', so β is fixed. J is a member of 𝓜 because 𝓜 has all strictly increasing partial maps. J is eligible at Ju exactly if u₁ ≥ a.
7. *Step 4.* Bundle heights fall strictly along the tree, and the tree is finitely branching. Witnesses for words of the hull can be chosen in the hull. For an ineligible μ the chosen u has the largest first letter, so the one kept pair works for all words of D.
8. *Steps 5 and 6.* All displayed points of a local calculation are letters of its family. So cutting the matchings to X changes no incidence that a test can see. For the extra matching this needs T_N ∩ fld E_J ⊆ X, which (d) secures. In the last case of the Claim, every displayed point lies in fld E_J, and the nomination is at least g(Ju) = J(g(u)). I found no place where a new letter of X or Y creates a further demand.
9. *B3.* The five quantifiers are bound inside one ZFC proof. For each number k the built T-proof uses only the axiom for 2k+2. The construction is primitive recursive and PA proves its property by induction. Truth for Σ⁰₁ sentences then gives the universal statement. The note does not claim a T-proof of the universal statement. There is no circular step.

## Computations

- I read the script and reran it with Python 3. It finished in 197 seconds, and every printed count agrees with section A6. The counts 384400 and 3134 also agree with a count by hand.
- The script uses families of all rows over a set of letters, and it does not test the copy or the marks. I wrote a separate program (kept outside the repository) for those points. It used tests that were random Boolean combinations.
  - On 60 random closed families that were not full, all lower rows were tried. Padded scores agreed with the original scores (216 of them below the height), and so did 497 comparison rows. Here r was 1 or 2 and t was 1.
  - End to end, with r = 1, k = 2, n = 3 and random marks, copies and sets T, in the Exact and the Cover form: 272 boards with t = 1 and 16 with t = 2 met the copy and marks conditions of Bids. On every one the objects of A4 satisfied the copy rule, the return map conditions, the grid (single letters) and the regularity of the original question. Scores below the height occurred on 99 of these boards. Here rows that are neither padded nor comparison rows got their default score, and the lower rows that E requires to be padded or constant were taken from such rows only. Random lower rows were tried as a spot check.
- These runs test small cases only. They are no part of the proof.

## Not checked

- The proofs of Baumgartner's theorems. Friedman's paper states them without proof.
- The arrows from Rank to Selectors and from Selectors to Bids, and the proofs on the direct route named in A5.
- The lower bounds in the source notes.
- The literature on whether the results are new.

## Findings

Neither point affects a step of the proof.

1. Place: B1, "Published input", second bullet.
   Problem: "every such cardinal is subtle" is attributed to Theorems 2.2 and 2.3. Friedman derives it from Theorem 2.1 (lowering the degree at the same cardinal) together with Theorem 2.2.
   Repair: cite Theorems 2.1 to 2.3, also in the line "Depends on".
2. Place: B2, end of Step 3, "for u ∈ T_N^r and μ ∈ N ∩ 𝓜 we have g(Ju) = J(g(u))".
   Problem: μ does not occur in the equation. A second equation seems to have been dropped.
   Repair: delete μ, or add f_{e(μ)}(Ju) = J(f_μ(u)). Only the equation for g is used later.

## What the result depends on

- The statements of Bids and of the original question, in `One-rank-expression.md` and `Return-maps.md` (both drafts). Only the statements are used.
- The statement of Crossed Matchings in `crossed-matchings.md` (draft). The upper proof is written out again in the note.
- Baumgartner's theorems, as printed in Friedman 1998, Theorems 2.1 to 2.3, taken on trust.

The `Status:` line of the note was not changed by this reader.
