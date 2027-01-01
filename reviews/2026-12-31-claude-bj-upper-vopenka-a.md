# Report: Copying jumps in blocks, upper bounds

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/exact-and-cover/Block-jumps.md` at commit c1413c56dedf. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: ZFC with "for every n ≥ 1 some cardinal satisfies H_n" proves the finite principle BJ (the question called Blocks). ZFC with one Vopěnka cardinal proves BJ too.
verdict: holds as written

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

## The claim as I understood it

A jump f is a strictly increasing map on the prefix of a finite chain that ends at A_f. It has a first moved point c_f, and f(c_f) lies above A_f. Write B_f = f(A_f). When B_g < A_f, and only then, there is a product f\*g. Its data are the f-images of the data of g, and it satisfies (f\*g)(f(p)) = f(g(p)). Left multiplication is injective, fixes g when B_g < c_f, and is left distributive.

BJ says: for every h ≥ 1 there is such a finite system, with a list of h+1 points starting at the least point, on which h blocks can be played. A block is one main jump followed by h edits. Edit r starts moving at entry r of the current list. The main jump of block one starts moving at the first list entry. Each later main jump starts moving at the domain endpoint A of the previous main jump. Every designated domain ends above the current list and above all earlier designated endpoints.

H_1(κ) is supercompactness. H_(n+1)(κ) asks, for each θ > κ, for a normal fine measure U on P_κ(λ) and an ordinal η > θ with |V_(η+ω)| ≤ λ, such that η belongs to the j_U-image of the set of α < κ with H_n(α).

The first claim is the theorem "if every H_n has an instance, then BJ". The second claim is obtained by applying the first inside V_δ, where δ is the Vopěnka cardinal. BJ is arithmetical, so its truth in V_δ is its truth.

## Checked

I read §§1 and 2 of the source line by line. I read the passage in §4 of [Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md) to which the finiteness argument refers.

1. **The definition of H_n.** The set of n with H_n(κ) is given by a definable class function applied to its own restriction below κ. So recursion on κ is legitimate, although the step quantifies over all θ and U. By elementarity, j_U(D_n^κ) is the set of α < j_U(κ) that satisfy H_n in the target. So η satisfies H_n there.
2. **The starting position.** If D_n^κ were bounded in κ, j_U would fix it, and no η > θ > κ could belong to the image. So D_(h+1) is unbounded below an H_(h+2) cardinal. Each of its members is supercompact, because the measures in H_(n+1) exist for arbitrarily large λ. Hence h+1 of its members give the starting list.
3. **A main jump.** Here λ < j(κ), so κ ≤ η < j(κ) and the critical image exceeds A = η. Closure under λ-sequences puts V_(A+ω) and the restricted graph into the target. Every entry of the old list is at least κ and below η, so it lies in the domain and its image is at least j(κ) > A. So the next block's starting point lies below every entry of the new list, as the rule needs.
4. **The edits.** Every later critical point of the block is an entry above A. Each edit therefore fixes A and preserves H_n(A) by elementarity. Positive entries stay supercompact in each successive target. The index falls by one per block, and H_(h+1) is enough for h blocks, with one level to spare.
5. **Agreement of the targets.** Each new domain lies above all earlier endpoints, and each target contains the whole domain rank with ω further levels. So all earlier graphs, and their domain and target ranks, are unchanged in the last universe.
6. **The algebra in the last universe.** Endpoints divisible by ω² leave room for g, for the two ranks it connects and for their satisfaction relations, whenever B_g < A_f. An arbitrary ξ gives a multiple of ω² as ξ+ω². Elementarity of f on V_(A_f+ω) then gives the data rule, the square equation, injectivity, left distributivity, and f(g) = g for B_g < c_f. The inequality f(c_f) > A_f passes to products by applying f to it.
7. **Finiteness of the product closure.** I redid the argument. A product different from g has A_f < B_(f\*g) < B_f. If the closure is infinite, König's lemma gives a copier with infinitely many children. Take such a copier with least domain endpoint t. In a shortest term for a label ending below t, let p be the copier with domain endpoint at least t that is nearest the root on the left spine. If p\*g is followed by further factors, A_(p\*g) < t forces A_g < c_p. Then p slides out one factor at a time. Every application needed by left distributivity is legal: B_(r) < A_g holds at each step because p fixes the preceding domain endpoint, and the endpoint of the inner term stays below the original B_g < A_p. At the root p fixes the inner term, which is a shorter term for the same label. This is a contradiction. The case with no high copier on the spine follows by induction on right subterms.
8. **Finiteness of the point closure.** A label moves a point at most once along an increasing path, since the first move leaves its domain. Paths are bounded and branching is finite.
9. **The least point.** All critical points of designated jumps are at least the first list entry. Products and evaluations only raise points.
10. **The example for h = 1.** A short script of my own confirmed the two designated maps, the single required product (0,2,8) with list (3,7,8), the two starting points, the domain conditions, and the lists (3,4) and (3,7).
11. **The Vopěnka cardinal.** I looked up Hamkins, Theorem 8, in a machine-made HTML copy of the arXiv text, through a tool that paraphrased part of it. For inaccessible δ it makes Vopěnkaness equivalent to having, for every A ⊆ V_δ, a (<δ,A)-extendible cardinal, and to having a stationary set of them. The source uses it within these hypotheses. Stationarity supplies the unboundedly many critical points used in the induction. The derivation of supercompactness from sufficiently high rank embeddings is correct.
12. **The step from n to n+1 below δ.** I verified it in a second way that avoids the factor map. Let e be the predicate-preserving embedding and let U be derived from e''λ. In the ultrapower by a normal fine U, the function x ↦ ot(x∩η) represents η for η ≤ λ. So η ∈ j_U(D_n^κ) holds exactly when the set of x with ot(x∩η) ∈ D_n^κ belongs to U. This holds exactly when ot(e''λ∩e(η)) = η belongs to e(D_n^κ). That last set is D_n^δ ∩ e(κ), which contains η since η < λ < e(κ).

## Not checked

- §3 of the source (Cuts, the link to a lower bound, and the final decision). It is not part of this claim. The principle page also gives these upper bounds for Cuts. This report does not cover that row.
- The comparison with the Lubarsky and Perlmutter paper. The argument does not use it.
- The proof of Hamkins's theorem, which I took on trust after reading its statement.
- Standard facts about normal fine measures and their ultrapowers, which I used from general knowledge.
- I did not open any earlier report on this claim or on UNF.

## Findings

No error and no gap. Five minor points.

1. Place: §2, paragraph "All chosen domain and image endpoints", the last two sentences.
   Problem (minor): BJ quantifies over all h inside the theory, so the iteration must be handled by one proof for a variable h. The text says this can be expressed in ZFC but does not show how. The alternative it offers, "for a fixed finite construction", would by itself prove only each standard instance.
   Repair: prove by induction on k the single sentence "from every legal position with k jumps left, a finite system completing the play exists". For the step, take one ultrapower and apply the induction hypothesis in the target. It holds there by elementarity. The resulting system is a hereditarily finite object, so it also exists in the original universe.
2. Place: §2, first and third bullets of the finiteness argument.
   Problem (minor): "such copiers" can be read as copiers with infinitely many children in the chosen forest. The third bullet needs finite branching for every copier with smaller domain, in any forest.
   Repair: choose t among all copiers with infinitely many distinct genuine products, as the UNF note already says.
3. Place: §2, "Construction", first sentence.
   Problem (minor): it is not said why members of D_(h+1) are supercompact when h ≥ 1. It follows at once from the definition, as in item 2 above.
   Repair: add that sentence.
4. Place: §2, "A familiar ceiling", the factor map.
   Problem (minor): the source height and the class of representing functions are left vague ("only the ultrapower of the sufficiently large source rank is needed").
   Repair: use the direct calculation in item 12 above.
5. Place: §2, "A familiar ceiling", first sentence.
   Problem (minor): the hypothesis is obtained in V_δ and not claimed in the full universe. The last step, that BJ is arithmetical and so passes from V_δ to the universe, is not written. Short summaries that say a Vopěnka cardinal "supplies these hypotheses" should add "in V_δ".
   Repair: add one sentence.

None of these changes the argument. Each repair is a clarification of a step that is true and that I could complete at once, which is why the verdict is not "holds with repairs named".

## Confidence

About 95 percent that both claims are correct and that this argument proves them. What would change it: a designated jump whose critical point or endpoint conflicts with the order required in items 3 and 4, a term in item 7 for which the slide uses an undefined product, or a mismatch between the published wording of Hamkins's theorem and the copy I read.

## What the result depends on

- [Normal-forms.md](../results/unf/copying-jumps/Normal-forms.md), §4, finiteness of the closure. Its header gives the status "checked by a second reader" for the upper bound that contains this argument. I checked the finiteness argument again here, so nothing rests on that status.
- Published: [Hamkins, Theorem 8](https://arxiv.org/pdf/1606.03778#page=7), for the second claim only.
