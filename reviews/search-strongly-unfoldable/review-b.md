# Report: A search from strongly unfoldable cardinals: views and chosen cuts

Written by Claude (claude-opus-5-6) on 2027-01-01 from `results/weakly-compact/unfoldable-search/README.md`, read in the working tree on top of commit f63cc756c985 (the note was not yet committed). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader b (computations, small cases and definitions; the whole note was read)
other vendor: no. The reader is the same model as the writer. It took no part in the work and did not see another report.
claim: Chosen Cuts holds with n = (2M)^r, M = t·k^((r+t−1)(r+t−2)/2), provably in IΔ₀ + exp, with an exponential lower bound for k = 2, t = 1, r ≥ 5. Full reflection below the cut, and unlimited tails, make the finite form false. In ZFC, for regular uncountable κ, a small elementary copy of one given view exists for a club of cuts, and the matching of two views from every family on a club, with |m_i| = |i|, is equivalent to subtlety. The least subtle and the least strongly unfoldable cardinal differ in both directions.
verdict: holds with repairs named

## Checked

- **Theorem 1.** (a) is immediate. (b) The chain of elementary submodels exists, because κ is regular and uncountable and each X_a has size below κ. The cut of X_a is an ordinal, the map a ↦ i_a is continuous and unbounded, and κ is the next element of X_a after the ordinals below i. So f fixes i pointwise and sends i to κ.
- **Theorem 2.** (a) ⇒ (b): the codes of triples below i lie below i for i in D, and the three kinds of code give order, fixed points and colours. Since f is increasing and f(i) = j, the tail goes into the tail, as the definition asks. (b) ⇒ (c) uses |i+1| = |i| for infinite i. (c) ⇒ (a) is a restatement. The condition |m_i| = |i| is used in (a) ⇒ (b) for the bijections e_i, and it cannot be dropped (finding 1).
- **Theorem 3.** Both counterexamples, by hand and by the script. For i = 0 in (b) the cycle is a triangle, and the argument still works.
- **Theorem 4.** The count of types (b points of P and s ≤ t tail points, for b ≤ r−1), the recursion, and the last step |R_{r−1}| ≥ 2. The case r = 1 is fine. The inequality (x−1)/M ≥ x/(2M) needs x ≥ 2, which holds at each step. I also ran the recursion with rounding for all k ≤ 3, t ≤ 3, r ≤ 5: no failure. In IΔ₀ + exp, the whole sequence of sets has a code below an exponential term in n and r, so the induction on b is bounded, also for nonstandard r.
- **Proposition 7.** The parity cases r = 5 and r = 6 by hand. By a program of my own: the majority count for r from 5 to 11 on random colour lists, and all 2^15 colourings of the pairs from 6 points for r = 5, where 5 chosen cuts always gave 3 points of one colour.
- **Smallest case.** With a separate program that tries all maps allowed by the definition: k = 2, t = 1, r = 3 has the exact value 4, as the note says. Other exact values found: 2 for (k, t, r) = (2, 1, 2), 3 for (1, 2, 2), 5 for (1, 2, 3), 4 for (1, 3, 2). All are below the bound of Theorem 4.
- **Theorem 5.** The reduction to words is right: inside a plain tail every pair has colour 0, so only the letters over P matter. Infinite sets R_b exist by Higman's lemma and the pigeonhole principle, and Z₂ proves the dependent choice that is used.
- **Proposition 6.** (a) The sentence speaks of subsets of V_μ only. That μ is an element of V_{μ+β} already gives β ≥ 1. (b) The parameter A′ = {(A, μ)} is a subset of V_κ, and a rank contains every subset of each of its elements, so the function ξ ↦ V_ξ is recognised correctly.
- **The script** `check_views.py` was read and rerun. Its output is the text printed in section 9. Its test `reflects` agrees with the definition in section 1.
- **Sources opened.** The web version of Lücke, arXiv 2101.04552 (first part, through an automatic extraction): Definition 1.4, Lemma 2.1 in the form without the extra parameter z, and the sentence on Rathjen's result. They say what the note says. The abstract page of Lücke, arXiv 2107.12722: it states that strongly unfoldable and shrewd cardinals are the same.

## Not checked

- The proofs of the two facts quoted from Lücke's papers. Higman's lemma and Erdős's lower bound were taken from general knowledge.
- The remarks on Friedman's work in section 6, and the note on selectors named there.

## Findings

1. Place: "Result in short", second bullet ("Asking for two members of a given family to match is exactly subtlety"), and section 6, item 2.

   Problem: the condition |m_i| = |i| of Theorem 2 (b) is missing. Without it the sentence is false. Let the tails have size 2^|i|. Then the matching property is much stronger than subtlety: for inaccessible κ it gives a measurable cardinal below κ. If the least subtle cardinal exists, it has no measurable cardinal below it, because measurable cardinals are subtle. So the property fails there.

   Argument. Let κ be subtle, hence inaccessible. Fix a pairing π of κ² into κ, and let C be the closed unbounded set of uncountable cardinals i < κ that are closed under π. After i, let the tail of v_i list points x_S for all S ⊆ i, with c(p, x_S) = 1 just when p ∈ S. Then list witness points. Each is joined by special colours to the points it speaks of, and by a neutral colour to all others. If one point plays two roles for a witness, as when (S)_ξ = S, a further colour says so. There is one for each of these facts: T = i \ S; T = {p}; T = {η < i : π(ξ, η) ∈ S}, written (S)_ξ; T = the intersection of the (S)_ξ for ξ < δ. The colour of the pair (i, y) tells the kind of the tail point y. Finitely many colours are enough. Let v_i reflect fully to v_j by f, and write f(x_S) = x_{S\*}. Each special colour leads from a witness to one point only, so S ↦ S\* keeps the four facts, with the same p, ξ, δ < i. Put U = {S ⊆ i : i ∈ S\*}. Then U is an ultrafilter on i, it contains no singleton, and it is closed under intersections of fewer than i members, since every such family of sets is coded by one S ⊆ i. So i is measurable.

   Repair: write "two members of a given family of views v_i of size |i|" in the summary and in section 6, item 2. Add that larger tails are a different and stronger question, which the note does not settle. The sentence in section 6 that none of the three ways "keeps its strength in a finite statement of this kind" should then be limited to the forms treated. Theorem 2 itself states the condition and is correct.

2. Place: header, "Published facts used".

   Problem: Proposition 6, both parts, uses the equivalence of strong unfoldability and shrewdness. The list does not name it, and says only that Rathjen's theorem is used for part (b).

   Repair: add "the equivalence of shrewd and strongly unfoldable (Lücke, arXiv 2107.12722, Theorem 1.3), for Proposition 6".

3. Place: title of Proposition 7, "The bound has the right shape".

   Problem: this says more than is shown. For k = 2 and t = 1 the upper bound is 2 to a power of order r³, and the lower bound is 2 to a power of order r.

   Repair: "An exponential lower bound", and state the gap between the exponents.

Remark, no repair needed: for Theorem 5, Z₂ is far more than is used, as the note says in section 7.

## What the result depends on

No other result in this repository. The definition pages for subtle and strongly unfoldable cardinals were read, and the definitions used in the note agree with them.
