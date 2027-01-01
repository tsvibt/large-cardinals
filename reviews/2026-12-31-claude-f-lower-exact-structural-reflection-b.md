# Report: F gives the super A2 theories and the sequence of exact structural reflection (reader b)

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-super-A2.md](../results/f/exact-structural-reflection/F-super-A2.md) and [F-exact-structural-reflection.md](../results/f/exact-structural-reflection/F-exact-structural-reflection.md) at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA + F proves uniform arithmetic reflection for T-dagger (iterated approximations of super A2 embeddings), and, for each fixed m, for the theory T_m of exact structural reflection at a fixed pair of inaccessible cardinals.
verdict: holds as written

The verdict is conditional on the imported drafts listed under "What the result depends on". Most of them I did not check.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

Below, "first file" is F-super-A2.md and "second file" is F-exact-structural-reflection.md.

## The claim as I understood it

An earlier interpretation, run on the tables of F, yields a model N of ZF. In N there are ranks A = V_κ, B = V_λ, C = V_θ with A ≺ B ≺ C, and a cofinal elementary j: B → C with critical point κ and j(κ) = λ. A surrounding structure W satisfies two comparisons, for fixed formulas with parameters in A: κ against λ, and x against j(x). From these fixed facts the two files derive, by set forcing over N, a set model of each target theory. The arithmetic of the model is unchanged, so PA + F proves that every Σ⁰₁ sentence proved by the target theory is true.

- **T-dagger** is ZFC plus one sentence. There are inaccessible κ < λ and a cofinal elementary J: V_λ → V_θ with critical point κ and J(κ) = λ. Inside V_λ, κ is C^(n)-super A2 for every n. Above θ + ω there is an inaccessible extendible ζ whose rank satisfies the previous lower theory. For any a < λ and b < θ there is a map K: V_λ → V_s of the same kind, with b < s < θ, that agrees with J on V_a and passes the iterated approximation test P_s at its own height.
- **T_m** is ZFC with constants κ < λ, both inaccessible, and a normal measure U on κ. For each A ⊆ V_κ, U-almost every p has cofinal elementary maps i: V_κ → V_s for unboundedly many s < λ, with i(p) = κ, i(A ∩ V_p) = A and V_s ≺ V_λ for Σ_m formulas. Every structure of rank λ, in any definable class with parameters in V_κ, whose full elementary diagram is Σ_m definable over V_λ from κ, A and small parameters, receives an elementary embedding from a structure of rank κ in the same class.

The claim about T_m is made for each fixed m. It is not one PA proof for all m, and the second file says so.

The files also claim the comparisons: huge proves R(T-dagger) and each R(T_m); T_{m+1} proves R(T_m); T_m proves R(T-dagger) for m ≥ 2; unrestricted Π₁-ESR proves reflection for the union of the T_m.

## What I read

- First file: sections 5 to 12 line by line. Sections 1 to 4.2 for definitions and for the facts used later.
- Second file: whole, line by line.
- [F-bounded-embedding.md](../results/f/exact-structural-reflection/F-bounded-embedding.md), called D in the first file and B in the second. I went through §§6, 8 and 9 because they are used directly. I read the rest without checking it.
- [F-almost-huge-with-extendibles.md](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md): read for the statements of the continuation lemma and of T_ext⁺, not refereed.
- Hu's preprint, §§15 and 16, from the published PDF: Lemmas 15.1, 16.1 and 16.2, and §16.4.
- Bagaria and Lücke, "Huge Reflection", corrected version: Definitions 1.1 and 1.6, Theorem 1.7 with its proof, Proposition 8.4 and Corollary 8.5.
- [F-almost-2-huge-upper.md](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md): only §§7.3 (end) and 7.4, for the meaning of T_B.

## Checked

**First file, §5.**
- At height θ the test D₂ holds for (κ, λ), because the interval I excludes failures of dependent choice for all successor pairs of C.
- At a height s < θ, the absence of failures at all t < θ gives full dependent choice over C. Here the heights g(t) are cofinal in θ, and every set in the extension is an image of some ground V_{g(t)}. Then §3.1 gives agreement of the two iterations. So the pair is not in Y^C.
- This order of reasoning is not circular: the test D₁ is absolute for any poset in C, before it is known to be a stage.
- I wrote out the extension with a lower bound and a prescribed partial graph. It works, because j restricted to V_ξ is a member of C and enters only as a varying entry of the tuple.

**First file, §6.** The reflected r, s, k lie in B, and cf(s) = r. The construction of §4 then applies from r to s. The condition q has support below r, so it can be put before the master tail. Density holds for every bound and every n in the same forcing. The correctness step uses agreement on the translated formulas, for the formula and its negation, as it must.

**First file, §7.** I recomputed the seed calculation: otp(J"ρ ∩ J(δ)) = δ and J(f)(J"ρ ∩ J(γ)) = δ. I also checked the passage of T_ext⁺ from V_η to V_ζ.

**First file, §8.1.** I checked the coordinate transposition, its inverse, the invariance of d_τ and of the column forcing, and the supports at both kinds of limit. The consequence needs a condition whose prefix is exactly w, and that is what §8.2 supplies.

**First file, §8.2.** The identity k(q)↾β = k(q↾ξ) holds because k(ξ) = j(ξ) = β. Hu's Lemma 16.1 allows an arbitrary prefix condition r and returns a ground tail forced by r itself. So the prefix need not be strengthened. Both hypotheses of that lemma hold from β to s. The sentence moved by homogeneity has only ground parameters and names from the prefix.

**First file, §9.** I checked the derivation of (6) from the copies, and the model V_θ of ZFC + L. In §9.2 I computed κ ∈ J(T_P) and κ ∈ J(D_P) directly. The second uses J(T_P) ∩ κ = T_P.

**First file, §10.** The recursion is well founded, since the order β stays below the height t of the child. P_α(k) is monotone in α. The ground induction uses one fixed formula with the order as a variable. The transfer to lifts is an induction on height for every generic that captures the image, so it does not depend on a chosen master condition. I also followed §10.3. It reaches the same bound without the continuation lemma.

**First file, §11.** I checked J ∈ M, θ < ν, and C ≺ D by a chain of images. The requests for copies reflect from D to C, including the order of the witness at its own height.

**Second file, §2.** Evaluation at κ returns the target B, because J(A) ∩ M_κ = A. The test for S_A becomes K(A) = J(A), which holds once A ∈ M_a. The map B_p → B is checked on the one Σ_m diagram definition. Its parameters κ, A and z lie in V_s because s > κ.

**Second file, §3.1.** This is a key new step. Let y be a tuple for which an existential formula is false in C. It has no witness before θ, so the old-parameter interval contains θ and has no witness for it at all. A true tuple has a witness before θ. So the formula χ* is right on all tuples of C, and it names neither C nor θ. The induction is on a fixed formula and uses finitely many old parameters.

**Second file, §4.** Bounded conditions are not dense in an inverse limit. The text handles this by projecting decisions, which the homogeneity lemma allows. I checked each clause of the translation in both directions. Coverage by bounded names is invariant under the automorphisms because each prefix map has its graph in V_h.

**Second file, §6.** The request in §6.1 is Σ_{m+1} for m ≥ 1, since membership in C^(m) is Π_m. The witness in V_λ is i itself at height s. In §6.2 the three requests are Σ₂. The universal clause about extendibles is obtained through V_κ ≺ V_s, and not through Σ₂ correctness, which would not suffice.

**Second file, §7.** The corrected Theorem 1.7 does give the equivalence of (ii) and (v) for the least cardinal. Definition 1.6 gives j(crit(j)) = κ and a target above beth_λ. Corollary 8.5 gives the rank model used for the first half of (9).

**Second file, §8.** The sufficient test (10), and the argument of §8.1 that it costs strength, both follow.

**Small computation.** For partial functions on three points with three values, I tested the transposition of §8.1 on all 64 × 64 pairs (u, v). It is an involution, keeps domains, and makes the image of u compatible with v. On a sample of the pairs I tested that it preserves the order in both directions. No failure. This tests one coordinate only.

## Not checked

- The finite interpretation from F to N and W, its two ambient comparisons, and the translation into PA. These are in the files called L, S and A in the first file. I did not open them.
- The bounded forcing test, which the first file takes from its reference H (F-almost-huge.md) and its review.
- The continuation lemma and its stronger form Φ⁺. I read them but did not referee them.
- The upper bound R(T_B) ⇒ F, used in the chain of §12 of the first file.
- Sections 1 to 4.1 of the first file were outside this task. I used them as given.
- The Σ_n translation in D §9 was read and found plausible in the form used here. It was not refereed as a separate result.
- The AI referee reports that lie beside the two files were not read, nor was any other report on this claim.

## Findings

Errors: 0. Gaps: 0. Minor points: 5. None affects the claim.

1. Place: second file, §5, the sentence on prefix homogeneity ("conclude that the **existence** of the desired lift").
   Problem: minor. The sentence that is moved must name the height s as a ground parameter. Otherwise the actual extension might supply a lift to another height, for which Σ_m correctness was not shown.
   Repair: say "existence of a lift onto M_s, for this s". The argument already allows it, since s is a ground ordinal.

2. Place: first file, §5, last paragraph.
   Problem: minor. The extension with a lower bound and a prescribed restriction is called unneeded there ("We use only the unqualified claim"). But §§8.2 and 10 and the second file depend on it, and it has no displayed proof.
   Repair: display the class Y and the test for the tuple (p, r, b, f). The same proof works, as checked above.

3. Place: first file, §10.2, first paragraph.
   Problem: minor. The induction speaks of "every generic" without naming the forcing. It is used for generics of Q_h and of Q_θ.
   Repair: state it for Q_θ generics and add that the answer depends only on data of rank below the height, which the tail does not change. The text says this later.

4. Place: second file, §8.1, "The lower inclusions follow as in §7".
   Problem: minor. In §7 the rank V_κ is a member of the domain of u. In §8.1 the domain is V_κ itself, so V_κ ≺ V_λ cannot be transferred as one statement about the set V_κ.
   Repair: transfer, for each formula code, the statement in V_κ that the formula agrees with its version relativized to V_p. This uses set satisfaction only.

5. Place: second file, §3.2.
   Problem: minor. The class Y^C and the ambient test are described in words, with two different definitions of agreement. A reader must rebuild them to see that they coincide at heights below θ.
   Repair: display both.

## What the result depends on

- [F-bounded-embedding.md](../results/f/exact-structural-reflection/F-bounded-embedding.md): draft.
- [F-almost-huge.md](../results/f/exact-structural-reflection/F-almost-huge.md): draft.
- [F-almost-huge-with-extendibles.md](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md): draft. By §10.3 of the first file it can be avoided for T-dagger. The second file does not use it.
- [Two copies](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), [all finite subtleties](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md) and the [lower report](../results/f/full-domain-triples/reports/F-lower-bound-audit.md): the finite interpretation and its PA form. Draft.
- [F-almost-2-huge-upper.md](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md): only for the comparison chain of §12, not for the claim.
- Hu's preprint, §§15 and 16, and Bagaria and Lücke, corrected version.

Since the imported lower-bound files are drafts, this report alone does not justify more than "checked by a second reader, assuming the finite interpretation and the forcing drafts, which are drafts". I changed no status.

## Confidence and what would change it

About 88 percent that the new argument (sections 5 to 12 of the first file and the whole second file) is correct given the imports. My confidence in the unconditional claim is lower, because the finite interpretation was not read here.

These would change the verdict:

- a failure of the second ambient comparison for one of the formulas used in §5 of the first file or §3 of the second, for instance because a formula hides a parameter outside A;
- a failure of homogeneity at an inverse limit, for instance through a choice of names that depends on the condition;
- a failure of dependent choice at some successor stage below θ in the larger rank X (section 3 of the first file).
