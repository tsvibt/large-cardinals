# Report: Two successive collapses from UNF

Written by Claude (claude-opus-5-6) on 2026-12-31 from [UNF-squares.md](../results/unf/copying-jumps/UNF-squares.md) and [UNF-higher.md, section 6](../results/unf/copying-jumps/UNF-higher.md#6-a-separate-argument-with-choice) at commit 82e4558c5b5e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA with UNF proves uniform Π⁰₂ reflection for U, which is ZFC with a proper class of strong cardinals and a proper class of Woodin cardinals. It proves the same for ZFC with infinitely many Woodin cardinals.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 6.

The verdict assumes two things. One is the interpretation of set theory in PA with UNF, which has its own reports. The other is the published theorem of Jensen, Schimmerling, Schindler and Steel. I could confirm that theorem only from its abstract.

## The claim in my own words

W(ρ) says that ρ is an uncountable cardinal, and that every rank V(γ+1) above ρ, with any chosen element a, is the target of an elementary embedding from a rank V(γ₀+1) below ρ. The critical point goes to ρ and may be required to lie above any given η < ρ. The element a must be in the range.

The input from UNF is this: if ZF with four such cardinals proves a Π⁰₂ sentence, then PA with UNF proves it, uniformly in the proof. So the work is inside set theory. From ZF with four W cardinals one must define a model of ZFC in which the published theorem applies. The theorem needs a cardinal κ ≥ ℵ₃ such that η^ℵ₀ < κ for all η < κ, and such that both square principles □(κ) and □_κ fail.

The argument makes the four cardinals into ℵ₁, ℵ₂, ℵ₃, ℵ₄ by four collapses. It shows that every coherent sequence of clubs on ℵ₃ and on ℵ₄ has a thread. Then it passes to the sets hereditarily definable from ordinals and one set A of ordinals.

## What I read

- UNF-squares.md, all of it, line by line.
- UNF-higher.md, all of it once. I checked the parts of section 6 that are used: "Small forcing and W" and "One collapse". The parts "Carrying the class scheme" and "Choosing the measures" are not used here.
- UNF-embeddings.md, the introduction and sections 1, 6, 7 and 8, to see what the input really says. I did not check its proof again.
- The [summary of the two reports](2026-12-31-claude-unf-lower-small-embeddings-summary.md) on that input. I have seen no other report on the present claim.

## Checked

I worked through each step by hand. I ran no program, because no step has a small finite case that would test it.

1. **The input matches.** The theory T₁ in UNF-embeddings.md has at least k weakly supercompact cardinals for each k, so four or five are available. Its definition does not state the lower bound η on the critical point. This costs nothing: put η in the range together with a. Its preimage lies below the critical point, hence is fixed, hence equals η. So η is below the critical point.
2. **Basic collapse facts, section 2.** No set of rank below ρ maps cofinally into ρ. The same holds at the critical point α. So the conditions of P(μ,α) all have rank below α and are fixed, and P(μ,α) is the factor given by the columns below α. The proof that ρ stays regular follows. The proof of dependent choice of length μ also follows. The set of smaller moves has names of rank below ρ, so a column enumerates it. Each proper history lies in the smaller extension, and its image is the sequence of images because its length is below α. The start μ = ω is fine, since dependent choice of finite length is a theorem of ZF.
3. **Order of use.** The remaining W cardinals survive each collapse, because the poset has rank below them. In particular W(δ) holds in V[G], where section 4 uses it.
4. **Thread descent, section 3.** Two threads agree when α has uncountable cofinality, by the usual interleaving. It needs no choice, because least next points are definable. So one condition decides the whole thread. The square of a < μ closed forcing adds no ω-sequences of ordinals, for μ uncountable, so the cofinality stays uncountable.
5. **Projection lemma, section 3.** Strings of letters project onto the cone of conditions. At limits the union of fewer than μ conditions is a condition, since the lower cardinal of the cone is regular and at least μ. For the quotient: a short chain of strings lies in the ground model. Let r be the union of its projections. A condition compatible with each projection is compatible with r, since all are partial functions. So the set of conditions that extend r or are incompatible with a member of the chain is dense. Hence r is in the generic filter. This works without Choice.
6. **Using one column as the tree.** A condition on a single column can be extended to a function on an initial segment of μ, because μ is regular and the empty set is available as a filler. Neither P(μ,α) nor P(α,δ₀) adds a sequence of length below μ. So the column is the full tree in V[G₀], and the other columns stay < μ closed over V[G₀][H₀]. The names for conditions of P(α,δ₀) form a set of rank at most about γ₀ < κ, so a suitable column exists.
7. **The upper cardinal, section 4.** The smaller sequence is the restriction of the larger one to β, because each value is a set of ordinals below β. The value of the larger sequence at β is a thread. The tail is < κ closed over V[G][H₀]. So the thread was there already, against the reflected statement.
8. **The lower cardinal, section 5.** I checked the order of the choices. First i, then G₀, then H₀ below the preimage of the second condition, then the rest of G, and only then H. The filter H₀ has size at most μ in V[G], since a column enumerates a set of names for its conditions. Its image is a directed family of at most μ partial functions, each of size below κ. By regularity of κ the union is a condition. It extends the given second condition, because the preimage of that condition is in H₀. So the second lift exists.
9. **The two descents, section 5.** The thread is a subset of α < κ, so the second collapse did not add it. The step from V[G₀][H₀] to V[G] is exactly the quotient of step 5. The ordinal α is regular and uncountable in V[G₀] and has uncountable cofinality in V[G₀][H₀]. Its collapse to size μ in V[G] does no harm, because step 4 looks at the cofinality in extensions of V[G₀][H₀] by the square of the quotient. So the thread is in V[G₀][H₀], a contradiction. This is the new and most delicate part. I found no fault in it.
10. **The model with Choice, section 6.** The retained enumerations make the four cardinals the first four uncountable cardinals of the definable model. The retained list of ω-sequences in μ = ℵ₂, with the enumerations of ordinals below κ, gives η^ℵ₀ ≤ ℵ₂ < κ there. A thread is unique, hence definable from the sequence, hence in the model. A thread for every sequence on δ = κ⁺ refutes □_κ: at the limit point of D with order type κ+ω the club would be too long.
11. **Transfer, section 7.** For infinitely many Woodin cardinals the cut at a further Woodin cardinal gives a transitive set model of ZFC, since a Woodin cardinal is inaccessible in the inner model. So ZF with four W cardinals proves the single Π⁰₂ sentence "ZFC with infinitely many Woodin cardinals is Π⁰₂ sound". This second bound needs no sharp. For U the optional fifth cardinal does make the class model a set, as the text says. Forcing and passing to inner models keep arithmetic truth.
12. **The cited theorem.** The [published abstract](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/stacking-mice/5FE4C7F6D358BF987EFC292B1E55CAB7) states the result for a countably closed cardinal κ with □_κ and □(κ) failing. The stated conclusion is an inner model with a proper class of strong cardinals and a proper class of Woodin cardinals. It names κ = ℵ₃ as a case of special interest. The model of section 6 meets these hypotheses, and its κ is also regular.

## Not checked

- The full text of "Stacking mice". The server of the linked copy did not answer. So I did not see the exact wording of Theorem 0.1, its page 2, or Theorem 5.17 of Schimmerling's guide. The proof of the theorem is taken on trust.
- The small embedding interpretation and its proof transformation in PA (UNF-embeddings.md, UNF-sets.md, UNF-reflection.md).
- A full formal account of the translations inside PA. I checked the plan only.
- Sections 1 to 5 and 7 of UNF-higher.md as proofs. Nothing here uses them.
- The upper bound for Replay Windows behind the remark at the end of section 7. The remark is not part of the claim.

## Findings

All are minor. None changes the argument.

1. Place: UNF-squares.md, section 1, first display and the sentence after it.
   Problem: minor. The cited theory T₁ does not state the bound η < crit(i). The text uses it as if it were part of the input.
   Repair: add the one-line reason in step 1 above.
2. Place: section 4, the sentence "Put that condition ... in range of a W(δ) map".
   Problem: minor. The map must exist in V[G], not only in V. The text does not say so there.
   Repair: cite fact 3 of section 2, for the forcing P(μ,κ), whose rank is below δ.
3. Place: section 3, projection lemma.
   Problem: minor. The letter P names both a collapse and a cone in it. The lower cardinal is called regular without saying in which universe. In the application this must be V[G₀], not V. Section 5 does supply this.
   Repair: name the universe in the lemma.
4. Place: section 5, "Descending twice".
   Problem: minor. It says that α is regular in V[G₀][H₀] and gives no reason there. The argument needs only uncountable cofinality.
   Repair: say that P(α,δ₀) is < μ closed and so adds no ω-sequence.
5. Place: section 7, first paragraph.
   Problem: minor. The step from the theorem to U uses a sharp, by reference to page 2 of the paper. The abstract promises only an inner model. That is enough: one interprets U axiom by axiom in the inner model, or uses the fifth cardinal. But then the text should say that the definition and parameter of the inner model are uniform, so that one translation serves all axioms.
   Repair: quote the exact sentence about the sharp, or state the version without it.
6. Place: section 7, paragraphs 1 and 3.
   Problem: minor. The bound for infinitely many Woodin cardinals does not depend on the sharp or on the fifth cardinal. The text leaves this to the reader.
   Repair: give that bound first, with its short proof.

## What the result depends on

- [UNF-embeddings.md](../results/unf/copying-jumps/UNF-embeddings.md): checked by a second reader for T₁ and T₂. It uses UNF-sets.md and UNF-reflection.md, which are drafts that the same readers read as parts of it.
- UNF-higher.md, section 6, first two parts: draft. I checked them here as part of this argument.
- Jensen, Schimmerling, Schindler and Steel, "Stacking mice", Journal of Symbolic Logic 74 (2009): published.

The argument uses no other lower bound for UNF. In particular it does not use the argument for one Woodin cardinal.

## Confidence

About 88 percent that the argument from four W cardinals to the two bounds is right, given the input and the published theorem. Counting the input as well, about 75 percent.

My verdict would change if Theorem 0.1 had a hypothesis that the abstract omits and the model of section 6 lacks, or if the input failed. It would also change if the quotient in section 3 failed to be < μ closed over V[G₀][H₀]. I checked that point twice, once for the strings and once for the other columns.

## Status

I was asked to change no status, so the result file and the principle page are as they were. Whoever combines the reports can set the status.
