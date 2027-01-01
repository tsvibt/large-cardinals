# Report: A search from strongly unfoldable cardinals: views and chosen cuts

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/weakly-compact/unfoldable-search/README.md](../../results/weakly-compact/unfoldable-search/README.md), read as an uncommitted file on top of commit f63cc756c985. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a, a separate agent that took no part in the writing and did not see another report
other vendor: no. The reader is the same model as the writer, so this is not an independent reading in the strong sense
claim: Theorems 1 to 5 and Propositions 6 and 7 of the note. In short: Chosen Cuts is provable in IΔ₀ + exp with n = (2M)^r; two stronger finite forms are false; one given view always has small copies; full matching of two views from a family is subtlety; the least subtle and the least strongly unfoldable cardinal are different and neither has the other property
verdict: holds with repairs named

No theorem or proposition failed. The repairs concern one heading that says more than its proof, one false form that is never written out, a convention about ranks, and wording.

## Checked

- **Theorem 1.** (a) is immediate. (b) The chain of submodels exists because κ is regular and uncountable and the language is finite. The map a ↦ X_a ∩ κ is continuous, nondecreasing and unbounded, so its range is closed unbounded. X_a has no element in [i, κ), so the collapse sends i to κ and is the identity below i. It is elementary. The size of m does not matter.
- **Theorem 2.** (a) ⇒ (b): D is closed unbounded, because κ is regular and uncountable. For i in D a triple below i has its code below i, and the coding is injective. So A_i = A_j ∩ i transfers all three kinds of code in both directions. The map f is total on m_i, increasing, keeps colours, sends i to j and fixes each p < i. So it also maps the tail into the tail. (b) ⇒ (c) and (c) ⇒ (a) are correct. There is no circular step.
- **Proposition 6.** (a) The sentence speaks only of subsets of V_μ and of μ, and all of these lie in V_{μ+1}. So subtlety of μ is computed correctly in every V_{μ+β} with β ≥ 1. (b) A′ is a subset of V_κ. The set A′ ∩ V_ν is not empty, so it is A′. The function ξ ↦ V_ξ is recognised correctly inside a rank, since a rank holds every subset of its elements. The value α′ is below ν+γ < κ, so shrewdness of μ in V_κ applies, and gives μ′, β < μ. The argument is sound, apart from the convention in finding 3.
- **Theorem 3.** Both counterexamples are correct. Each refutes every finite instance, since the first n views already have no match.
- **Theorem 4.** The count of types is right for every b ≤ r−1. The step (x−1)/M ≥ x/(2M) needs x ≥ 2, and the induction gives |R_b| ≥ 2 up to b = r−1. Both h_a and h_b lie in R_{a−1}. Base theory: M and n are values of the exponential function at terms in k, t, r. The family, the sets R_b and the whole sequence of them are coded by numbers below an exponential expression in the code of the family. The pigeonhole step is counting of a coded set. The induction on b is over a formula with bounded quantifiers in the language with exp. So IΔ₀ + exp is enough, for nonstandard r as well. With the bound put in, the statement is Π⁰₁ in the language with exp, as claimed. So it has no large cardinal strength.
- **Proposition 7.** The index a for h_a runs over r−1 values, one colour takes at least (r−1)/2 of them, and h_r can be added. This gives s points. The proof is right for r ≥ 5, where s ≥ 3.
- **Theorem 5.** The reduction to Higman's lemma is right. The tails have no colours inside, so only the letters over P matter. The infinite form of Higman's lemma follows from the usual one by Ramsey's theorem for pairs. The recursion asks for dependent choice for arithmetical formulas, and Z₂ proves it. The side condition "if R is infinite" makes the hypothesis of dependent choice true for every set R.
- **Smallest case.** Done by hand as in the note, and by the script.
- **Script.** Read, then run. It printed the six lines quoted in section 9. It uses no outside code. Its search for reflections matches the definition.
- **Sources.** The web version of Lücke's arXiv 2101.04552 was opened through an automatic text extraction. Definition 1.4 and Lemma 2.1 were seen in fragments, and they agree with the note. So does the sentence on Rathjen: for a subtle δ, the cardinals below δ that are shrewd in V_δ form a stationary set. The abstract of arXiv 2107.12722 was opened. It says that strongly unfoldable and shrewd cardinals coincide.

## Not checked

- The proofs of Rathjen's theorem and of the equivalence of shrewdness with strong unfoldability. Taken on trust from the two papers.
- Higman's lemma, Erdős's lower bound, and the fact that Z₂ proves dependent choice for arithmetical formulas. They are standard, and no source was opened.
- The remark in section 6 on Friedman's finite statements, and the draft on one selector that the note mentions.

## Findings

1. Place: section 5, heading "Proposition 7. The bound has the right shape".
   Problem: the proposition does not show this. For k = 2 and t = 1 the bound of Theorem 4 is 2^(r²(r−1)/2 + r), with a cubic exponent. The lower bound is about 2^(r/4), with a linear exponent. Both can be improved, and then they agree up to a constant factor in the exponent, which is of order r². So the bound of Theorem 4 does not have the right shape.
   Repair: call the proposition "An exponential lower bound". Or prove the sharper pair.
   *Upper bound.* The set R_{b−1} already has constant type over {h₁, …, h_{b−1}}. So passing to R_b only has to fix the colours of the new pairs: b−1 pairs from h_b to earlier chosen cuts, and at most t pairs from h_b to the tail. This divides by at most k^(b−1+t), not by M. Since t(t−1)/2 + Σ_{b=1}^{r−1} (b−1+t) = (r+t−1)(r+t−2)/2, the number **n = 2^r · M** is enough, in place of (2M)^r.
   *Lower bound.* Take t = 1 and let all colours of all views be independent and uniform. For given h₁ < … < h_r, the demand first made at step a concerns a−1 new pairs, each with r−a+1 views that must agree. So the demands hold with probability k^(−Σ(a−1)(r−a)) = k^(−r(r−1)(r−2)/6). If n ≤ k^((r−1)(r−2)/6), then the expected number of good choices is at most 1/r! < 1, so some family has none. This uses families whose views disagree, which Proposition 7 does not do. The counting formalises in IΔ₀ + exp.
   Both arguments are by this reader and have had no second reading. The bound n = 2^r · M was also run on random families for seven small (k, t, r), 20 families each, without a failure.

2. Place: the header ("Two natural stronger forms are false") and the title of Theorem 3 (a), "Full reflection fails at once".
   Problem: the finite form that is refuted is never written out, and the most direct one is true. For t = 1 and r = 2, "some v_i reflects fully to some v_j with i < j" holds already for n = 2. The cut 0 has no points below it, so v₀ reflects fully to v₁. The theorem itself is right, because it says i ≥ 1.
   Repair: state the false form. Either "for all k, t, r there is an n such that there are h₁ < … < h_r with each v_{h_a} reflecting fully to each later v_{h_b}", which fails for t = 1 from r = 3 on, or the form for two cuts with i ≥ 1. With t = 2 the form for two cuts also fails: give v₀ two tail points with colour 0 between them, and for i ≥ 1 take (i, i+2, c) with the colouring c of Theorem 3 (a).

3. Place: section 1, the definition of shrewdness, and the proof of Proposition 6.
   Problem: for α = 0 the phrase "Φ(A, κ) holds in V_{κ+α}" has parameters that are not elements of V_κ. In (b) the same happens for α′ = 0.
   Repair: take α ≥ 1 and β ≥ 1 in the definition, and ask for α′ ≥ 1 in the sentence used in (b). The proof then goes through without change. In (a), β ≥ 1 is then part of the definition. The case α = 0 is no loss, since it follows from the case α = 1.

4. Place: the header, "It neither implies strong unfoldability nor follows from it (Proposition 6)".
   Problem: this is about the same cardinal, and it assumes that such cardinals exist. In consistency strength subtlety is the stronger of the two, by the theorem of Rathjen that the note quotes.
   Repair: add "at the same cardinal, if such cardinals exist", and one sentence on consistency strength.

5. Place: Theorem 2 (b).
   Problem: the family is given only for infinite i in C, but the conclusion says "i < j in C".
   Repair: write "infinite i < j in C".

6. Place: after Theorem 5, "brings in Higman's lemma".
   Problem: this can be read as saying that Higman's lemma is needed. Only its use in this proof is shown. Section 7 says so, but not here.
   Repair: "is handled by Higman's lemma".

7. Place: section 7, "Smallest open question".
   Problem: every property of one finite view that is invariant under isomorphism is given by first-order sentences, one for each size. So "not first-order in the single view" has no clear meaning for finite orders. The quantifiers of the quoted statement are missing too.
   Repair: say "not given by one first-order sentence for all sizes", and write the statement out with its quantifiers.

8. Place: section 6, item 2, "by Friedman's work".
   Problem: no source is named in section 8.
   Repair: name one, or cut the clause.

## What the result depends on

No other result in this repository. The equivalence of strong unfoldability with shrewdness comes from the definition page, which cites a published theorem.
