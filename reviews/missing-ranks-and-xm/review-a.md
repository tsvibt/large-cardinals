# Report: Missing ranks in Bids, and Crossed Matchings from soundness (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen, from [the note](../../results/supercompact/exact-and-cover/Missing-ranks-and-matchings.md), not yet committed when read (SHA-256 begins `24c8cbdfa320`; its script `a1e17184758c`; working tree at commit d08aa46). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a, a fresh job that took no part in the work and has not seen the other reader's report
other vendor: no; the reader is the same model as the writer
claim: (A, over PA) One rank expression, computed from an input (r,t,k,B0) of the original return-map question, turns every Bids solution at n = max(r+2, t+1, k+1) into a solution for (r,t,k,B0), for Exact and for Cover separately. (B, over PA) Σ⁰₁ soundness of T implies Crossed Matchings, Exact and hence Cover, through one ZFC theorem in which k, r, t and the tests are variables. Part B assumes Baumgartner's theorems as printed in Friedman 1998.
verdict: holds with repairs named

Both arguments hold. The repairs are two missing details in the text of Part B (findings 1 and 2) and one sentence (finding 3). None of them changes a step of a proof. Part A needs no repair.

## Checked

I read the whole note and reconstructed each step. I compared its statements with section 1 of One-rank-expression.md, section 1 of Return-maps.md, the finite questions in crossed-matchings.md, and the two definition pages on subtlety.

**Part A.**

* *Formula (1), the gates, miss.* Checked by cases, with −1 in either place. The old test [z<0] is indeed always 0. The variant with cl is right under the second reading of pairs.
* *Same questions.* Bids and the original question are restated as in the sources. The three kinds of atoms give every table on the finite patterns: equality of two defined terms is a combination of the flags and the two strict comparisons. The original test does not see labels of letters, so nothing is lost there.
* *The expression.* Every subterm used as a bit is a bit. The function eq is applied only to maxima and scores, which are at least 0. The index ranges fit: n−1 ≥ r+1, so the last slot of a comparison row is separate from the slots that hold Q. Since r ≥ 1, no row is both padded and a comparison row.
* *Scores.* Both directions of the induction hold. The auxiliary constant rows exist by closure and lie strictly below the current row. The number s_O(u) is always the height of a row in D, also in the default case.
* *Copy.* An old map letter S may occur only in a high word. The constant word on S then brings it below the last mark, and (Copy) applies to that word. The size bound gives ranks below a, and x fixes these. Inputs off S, and inputs above max S, stay undefined.
* *Return.* x_a ≥ |T| ≥ b+1 > b'. The cut T ∩ [0,x_p] has maximum x_p and at least two elements. In Exact the trimmed T is exactly the image of the trimmed x.
* *Regularity.* The order type of (u,Q,…,Q,a) is determined by that of u relative to a. Its minimum is min(a, min u). Its score is s_O(u). So (Marks) gives the required dichotomy.
* *Base theory.* The objects are finite and the induction statements are primitive recursive in them, uniformly in the coded expression. PA suffices. One solution goes to one solution of the same kind, so Exact and Cover are separate.

**Part B, the ZFC theorem.**

* *Step 1.* The closure points of the coding form a closed unbounded set. This uses that κ is regular and uncountable, also for the countably many codes with an empty parameter tuple. The code lies below the minimum of both tuples, so homogeneity decides it. Shorter tuples are extended upwards, which does not change the first point.
* *Step 2.* The least of the two first points bounds the parameter ξ, so Step 1 applies. An order type with more than m letters does not occur on the marks.
* *Step 3.* The map e is well defined and elementary. The argument that J fixes points below a uses only parameters below both a and a'. J is an element of the set of all matchings, and its eligibility is as stated.
* *Step 4.* The bundles have strictly falling maxima and finite branching, so König's lemma applies. Witnesses for words of T_N can be taken in N by elementarity. All scores used later are letters of the right family. The set X is fixed after all families, and no word is added for it, so nothing is circular.
* *Steps 5 and 6.* Eligibility is preserved in both directions on D. For y, each incidence on letters of E_J is right because T_N ∩ fld E_J ⊆ X. In the last case all displayed data lie in fld E_J, so J competes on the full board with the same data. The bound g(Ju) = J(g(u)) then finishes the induction.
* *Exact gives Cover.* The four conditions on y hold for y = x.

**Part B, from ZFC to PA.** The variable k of ZFC and the number k of PA are kept apart. Statement (3) is proved for all numbers k of PA, nonstandard ones included, because each proof uses the one axiom A_d with d = 2k+2, and T as formalized in PA has an axiom for every number d. The ZFC proof π is one fixed standard object. The quantifier over k stays outside the provability predicate, so no proof of XM in T is obtained or claimed. The step from Tr back to W is uniform.

**Citations.** I opened [Friedman 1998](https://arxiv.org/pdf/math/9811187#page=14), pages 816 and 817. The last clause of Theorem 2.2 and Theorem 2.3 are printed as the note uses them, with k as a variable.

**Computation.** I read the script and reran it under Python 3. It passed in 198 seconds and printed the output that section A6 shows. In every run of its item 3, n = r+2, so the clause of E₂ with j from r+2 to n−1 is empty there. I therefore wrote a small separate check, not kept here, with r = t = 1, all rows over 3 points, random tests, and n = 3 and n = 4 (four tests each). In all eight runs the scores of all padded rows and all comparison rows agreed with the original scores.

**Section A5.** I compared the three sections it names for the route from the rank form to Lemma 5.3. They go through the row form and keep a separate undefined flag, as the note says. They do not use the false test.

## Not checked

* Baumgartner's theorems, whose proofs Friedman does not print. They are taken on trust.
* The arrows from Rank to Selectors and from Selectors to Bids. The sentence in A5 that the chain is again supported depends on them.
* The proofs of the three sections named in A5, beyond the absence of the false test, and Friedman's argument after Lemma 5.3.
* There is no Lean proof.

## Findings

1. Place: B1, the definitions of Sub(d,κ) and Ineff(d,κ).
   Problem: the text says only "the cardinal κ". Friedman requires an infinite cardinal, and the [definition page](../../definitions/n-ineffable-and-n-subtle.md) requires a regular uncountable one. Without this, and with the usual meaning of closed unbounded (supremum κ), a finite κ ≥ 1 has no closed unbounded subset. It is then d-subtle and d-ineffable for an empty reason. The axioms A_d would be trivial, the published input would be false for such κ, and the proof of Theorem B1 would not start.
   Repair: write "κ is an infinite cardinal and" (or "regular uncountable") in both formulas. By Theorem 2.3 the two choices agree.
2. Place: B1, "Published input", second item, and the line `Depends on:`.
   Problem: "every such cardinal is subtle" is credited to Theorems 2.2 and 2.3. Friedman derives it from Theorems 2.1 and 2.2. Lowering the degree from d to 1 is Theorem 2.1. The proof of Theorem B1 needs this, to know that κ is regular and uncountable.
   Repair: cite Theorems 2.1, 2.2 and 2.3 in both places.
3. Place: B2, Step 3, the last sentence.
   Problem: "for u ∈ T_N^r and μ ∈ N ∩ 𝓜 we have g(Ju) = J(g(u))" names μ and does not use it. A second equation seems to be missing.
   Repair: delete "and μ ∈ N ∩ 𝓜", or add f_{e(μ)}(Ju) = J(f_μ(u)). Only the equation for g is used later.
4. Place: A6 (a remark, no repair to the proof).
   Problem: the runs of item 3 never reach the clause of E₂ for the slots r+2 to n−1, since n = r+2 in all of them.
   Repair: say so, or add one run with n = r+3.

## What the result depends on

* The statements of Bids (One-rank-expression.md, section 1), of the original question (Return-maps.md, section 1) and of Crossed Matchings (crossed-matchings.md). These are used as definitions. The source files have the status draft.
* Baumgartner's theorems as printed in H. Friedman, *Finite functions and the necessary use of large cardinals*, Annals of Mathematics 148 (1998), 803–893, Theorems 2.1 to 2.3.
* No other result of this repository is used in the two proofs.
