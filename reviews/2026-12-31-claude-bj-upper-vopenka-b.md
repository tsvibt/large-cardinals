# Report: Copying jumps in blocks, the upper bounds

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/supercompact/exact-and-cover/Block-jumps.md` at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), second of two readers, without sight of the other report
other vendor: yes
claim: ZFC + "for every n ≥ 1 there is a cardinal with H_n" proves Blocks (BJ). ZFC + one Vopěnka cardinal also proves Blocks.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 5.

## The claim as understood

**The finite statement.** For every h ≥ 1 there are a finite chain and a finite set of labels. Each label f carries an increasing map on the points up to A_f, and f sends its first moved point c_f above A_f. The product f*g exists exactly when B_g < A_f. It satisfies the copying equations, injectivity, the fixing rule and left distributivity. In this system one can play h blocks on a list S[0], ..., S[h]. Each block has 1 + h jumps. Each jump has its domain endpoint above the current list and above all earlier designated endpoints. The first jump of block one starts at S[0]. The first jump of a later block starts at the domain endpoint of the first jump of the block before. Jump r of the rest of a block starts at the current entry r.

**The hypothesis.** H_1 is supercompactness. H_(n+1)(κ) says: for each θ > κ some normal fine ultrafilter on P_κ(λ) has an ultrapower map j, and some η > θ lies in j({α < κ : H_n(α)}), with λ at least the size of V_(η+ω).

**What is claimed.** The hypothesis "for every n some κ has H_n" gives the finite statement for every h. If δ is a Vopěnka cardinal, the hypothesis holds in V_δ. The finite statement is arithmetical, so it then holds in V.

## Checked

All of §1 that states the rule, and all of §2. I followed each step and supplied the details below.

1. **The example in §1 for h = 1.** A small script confirmed the values, that exactly one product is required, and the lists (3,4) and (3,7). There is no distributivity triple in it.
2. **The hierarchy.** The recursion over cardinals is legitimate in ZFC, since each step is given by one fixed formula with the earlier values as a set parameter. H_(n+1) implies H_n by induction, because j respects inclusion, and H_2 implies supercompactness by projecting measures. H_(n+1)(κ) makes the set D_n of smaller H_n cardinals unbounded in κ. So H_(h+2) gives a starting H_(h+1) cardinal with h larger supercompacts. In the target M, the ordinal η satisfies H_n by elementarity.
3. **The first jump of a block.** Here η < j(κ), since j(D_n) is a subset of j(κ). So the critical image is above the domain endpoint A = η, as the rule demands. Closure of M under λ-sequences puts V_(A+ω) and the graph of j on it into M.
4. **The order of the points.** After the first main jump all list entries exceed A. This stays true in later blocks: the critical point of a later main jump is the previous A, which is below every entry, so every entry goes above the new A. Hence each later jump of the block has critical point above A. It fixes A and keeps H_n(A) true in the next target. Entries of positive index stay supercompact in each new target. The main jump of the last block uses H_2, so the indices suffice.
5. **Retaining earlier graphs.** Each later domain endpoint exceeds all earlier image endpoints, so the targets agree on the ranks holding the earlier graphs. In the last target every designated graph is a genuine elementary map between ranks.
6. **Products.** All endpoints are divisible by ω², so B_g < A_f implies B_g + ω² ≤ A_f. The graph of g and the structures that express its elementarity are then in the domain of f. I checked each law: the triple, the copying equation, injectivity, the fixing rule (critical points are inaccessible, so g lies in V_(c_f) when B_g < c_f), left distributivity with all its domain conditions, and the requirement that the first moved point of a product passes its domain endpoint.
7. **Finiteness.** I rebuilt the argument from the three bullets. A new product has A_f < B_(f*g) < B_f. An infinite closure has a copier with infinitely many new children. Sliding the high copier out by distributivity is legal at each step. The closure under low copiers is finite by König's lemma. Point closure is finite, because a moved point leaves the domain of its map for good.
8. **The least point.** S[0] is the smallest critical point and the smallest list entry. Products and evaluation never go below it.
9. **The Vopěnka step.** I looked up Hamkins, Theorem 8 (arXiv 1606.03778, page 7). It gives, for each A ⊆ V_δ, a stationary set of κ < δ such that for each λ < δ there is an A-preserving embedding of V_λ with critical point κ and λ < j(κ), into a rank below δ. That is exactly what is used. With A = D_n computed in V_δ, we get e(D_n ∩ κ) = D_n ∩ e(κ), which contains η. The measure derived from e''λ is normal, fine and κ-complete, and lies in V_δ. For a direct proof of η ∈ j_U(D_n ∩ κ), represent η by the function x ↦ order type of x ∩ η. Its image under e, evaluated at e''λ, is η. So the function takes values in D_n ∩ κ on a set in U.
10. **Base theory.** With a Vopěnka cardinal the work is done in V_δ, a model of ZFC. No quantifier is exchanged. The finite system found in an iterated target belongs to V, so the existence statement transfers.

## Not checked

- §3 (Cuts, the link to the lower-bound project, the closing decision). The verdict does not cover Cuts, though the principle page gives Cuts the same upper bounds.
- The comparison with the paper of Lubarsky and Perlmutter. It is not used in the proof.
- The proof of Hamkins's Theorem 8. Its statement was checked and the theorem is taken as published.
- Standard facts taken from general knowledge: closure and well-foundedness of ultrapowers by normal fine ultrafilters, and the theorem of Łoś.

I read `principles/bj.md`, `results/unf/copying-jumps/Normal-forms.md` (mainly §4) and the definition pages for Vopěnka and supercompact cardinals. I relied on no repository file without reading it. The finiteness argument in Normal-forms §4 was compared with the one here, and not needed as a premise.

## Findings

All five are minor. None changes a step.

1. Place: §2, second finiteness bullet, "follow the left spine to the first high copier p".
   Problem: minor. The direction is not stated. The argument needs the high copier nearest to the output. Only then do all later products on the spine have domain endpoint below t. Starting from the other end, the next copier could itself be high, and "the domain of p*g is below t" would fail.
   Repair: say "the high copier nearest the root", as Normal-forms §4 does.
2. Place: §2, "The induction can be expressed in ZFC using set ultrapowers and finite sequences of rank embeddings".
   Problem: minor. The number h is a variable, so a step-by-step remark for each fixed number of jumps would only give a scheme. The sentence is true but is given without the formulation.
   Repair: prove by induction on the number k of remaining jumps the single statement "every suitable configuration with k jumps left extends to a finite system". For the step, take one ultrapower, apply the statement for k inside it by elementarity, and use absoluteness of the finite system.
3. Place: §2, "This gives all the equations in §1".
   Problem: minor. The fixing rule and the condition f(c_f) > A_f for products are not equations and are not verified in words. They hold by point 6 above.
   Repair: one sentence, including that critical points are inaccessible in the last universe.
4. Place: §2, last paragraph, "The factor from the derived ultrapower to the larger rank".
   Problem: minor. If the source rank is not closed enough, the theorem of Łoś for functions in that rank needs care. The text only says that membership is computed correctly below j_U(κ).
   Repair: use the representing function of η directly, as in point 9 above. No factor map is needed.
5. Place: §2, end.
   Problem: minor. It is not said that the finite question is arithmetical and so passes from V_δ, or from an iterated target, to V.
   Repair: one sentence.

## Verdict

**holds as written**

Confidence: about 95 percent. What would change it: a failure of agreement between successive targets on V_(B+ω) for an earlier graph, or a reading of the block rule in which a later main jump must start somewhere other than the previous main domain endpoint. I looked for both and found neither.

## What the result depends on

- No other result in this repository. Normal-forms §4 has the same finiteness argument, which is complete here.
- Hamkins, Theorem 8, published, for the Vopěnka bound only.

This reader changed no status line.
