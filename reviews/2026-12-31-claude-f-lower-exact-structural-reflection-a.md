# Report: F implies reflection for the super A₂ theories and for exact structural reflection at a fixed pair

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/exact-structural-reflection/F-super-A2.md` and `results/f/exact-structural-reflection/F-exact-structural-reflection.md`, both as they stand at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), reader "a" of two. No contact with the other reader.
other vendor: yes
claim: PA + F proves uniform arithmetic Σ⁰₁ reflection for T† (iterated approximations of a super A₂ embedding), and, for each fixed m ≥ 1, for T_m (exact structural reflection at a fixed pair of inaccessible cardinals). Also T_{m+1} proves R(T_m), T_m proves R(T†) for m ≥ 2, and huge lies above all of these in reflection.
verdict: **holds as written**

The verdict assumes the earlier lower-bound chain for F and the iteration lemmas of Hu's preprint, listed under "Not checked". Found: 0 errors, 0 gaps, 5 minor points.

Short names: **[A2]** is `F-super-A2.md`, **[E]** is `F-exact-structural-reflection.md`, **[B]** is `F-bounded-embedding.md`, **[X]** is `F-almost-huge-with-extendibles.md`, **[H]** is `F-almost-huge.md`, **[Hu]** is the preprint they cite, **[BL]** is the corrected paper of Bagaria and Lücke. Note that [A2] and [E] use the letter D for different references.

## The claim as I understood it

T† is ZFC plus one sentence L†. It asks for inaccessible κ < λ, a height θ > λ, and an elementary J : V_λ → V_θ. The map is cofinal, its critical point is κ, J(κ) = λ, and V_κ ≺ V_λ ≺ V_θ. Inside V_λ, κ is C^(n)-super A₂ for every n. Some extendible inaccessible ζ > θ + ω has V_ζ satisfying the earlier theory T_ext⁺. Finally, for every a < λ and b < θ there is a map K in V_θ of the same shape, into some V_s with b < s < θ, which agrees with J on V_a. This K has the same approximation property in turn, iterated s times.

T_m is ZFC plus constants κ < λ and U, where U is a normal measure on κ. For every A ⊆ V_κ, U-almost every p has maps i : V_κ → V_s with critical point p, i(p) = κ and i(A ∩ V_p) = A. Here s < λ is arbitrarily large and V_s ≺_{Σ_m} V_λ. Exact reflection to rank κ then holds for those rank-λ structures whose *full elementary diagram* is Σ_m-definable over V_λ from κ, A and small parameters. This is weaker than ordinary exact structural reflection, and [E] says so.

R(T) says that every Σ⁰₁ consequence of T is true. The claim is about arithmetic consequences. It does not say that F proves T† or T_m, and it does not compare F itself with a huge cardinal. For T_m there is one proof in PA for each m. Uniformity in m is not claimed.

## Checked

I went line by line through [A2] §§4.2 to 12 and [E] §§1 to 8. I also read [A2] §§1 to 4.1, because later sections reuse them.

**[A2]**

1. **§4.2.** DC below θ⁺ and regularity of θ⁺ in the extension are exactly the antecedent of Φ⁺. The continuation adds no ordinal sequence of length at most θ. Each rank below θ has size below θ, so V_θ and J survive.
2. **§5, copies inside the target.** At height θ the test holds by the choice of the interval I. At an earlier height s, nonfailure for all t < θ gives full dependent choice over C, because the ranks V_{g(t)} are cofinal in C. Only then is the agreement lemma §3.1 used, with C as the larger universe. So the argument does not assume in advance that the stages of V_s are the true ones. The first success can then be neither below θ nor at θ. I has only a flag and one member of A as parameters, so the comparison applies. A lower bound, a partial graph and an order may be added to the tuple, since all lie in C.
3. **§6.** The true λ is a witness in C for each correctness list, by B ≺ C. Reflection to B with parameters κ, b gives r < s < λ. The height s has cofinality r, so stage s is an inverse limit, and both bounds of [Hu] Lemma 16.1 hold there. The master starts at r, above the support of q. The density statement is therefore about Q_λ itself and holds in the one generic already chosen.
4. **§7.** I recomputed the seed calculation: J''ρ ∩ J(δ) = J''δ has order type δ. Clause 3 follows by reflecting between V_ζ and V_η.
5. **§8.1, prefix symmetry.** At each coordinate the two values are swapped at common inputs. This is an involution, keeps domains and order, and makes the image of u agree with v. The collapse is the same in both presentations, because the two extensions are the same. Supports do not change, so both kinds of limit are preserved. No choice is used.
6. **§8.2.** k and j agree on all names needed for the rank V_a, so the restriction has a name over the prefix Q_β. The tails of k(q) start at β = k(ξ), and k(q)↾β = k(q↾ξ) lies in G_β. The symmetry is applied to an existence statement with prefix parameters, in the unrestricted forcing. The proof does not claim that the second master lies in the generic.
7. **§9.1.** λ is a correct target in V_θ by V_λ ≺ V_θ. Reflection gives the super scheme in V_λ. I verified each clause of L in V_θ with K in place of J.
8. **§9.2.** κ ∈ J(T_P) uses J(P) ∩ V_κ = P and K(P) = J(P). κ ∈ J(D_P) uses J(T_P) ∩ κ = T_P. The order of quantifiers is right: one measure, and a good set that depends on P.
9. **§10.1, the recursion on orders.** For k with target height h, the table needs only graphs into ranks below h. It exists in C for h < θ and in N for h = θ. The step "if order β holds for j, children of order β exist at heights above β" is one fixed formula with β as a variable. So the induction to θ takes place inside N. A further comparison gives children of their own full order.
10. **§10.2, transfer.** The induction is over heights, for every generic that captures the image of the source generic. This generality is needed, because the actual generic need not contain the child's master. Later tails do not change V_t, so answers about a child at height t do not change.
11. **§10.3.** With the simpler g, the needed bounds hold: V_κ sees unboundedly many strong inaccessibles because C contains κ. The extra comparison supplies a child *inside* M_θ that has the full property. This is what L† needs in M_θ.
12. **§11.** Closure gives V_λ^M = V_λ and J ∈ M. θ < ν holds because ν is regular in M. C ≺ D follows from images of elementary ranks. The reflections from D to C then give L† in D directly.

**[E]**

13. **§2.** κ ∈ J(S_A) holds because K(A) = J(A) and M_s ≺_{Σ_m} M_θ. For clause 3, the decoding function at κ returns the given target B. Satisfaction of the class formula goes down through J and back up by M_λ ≺ M_θ, so its complexity does not matter. The embedding B_p → B uses Σ_m agreement for the one formula ψ, in both directions. The diagonal intersection for simultaneous parameters is correct.
14. **§3.1.** I checked the existential step in both directions. A true instance has a witness below θ, and θ ∈ I. A false tuple has none in I by the minimum lemma. What ψ* says about objects outside C does not matter.
15. **§3.2.** The class of failing requests uses agreement relative to the evaluating universe. The ambient test uses the representatives χ*. The two coincide at every s < θ, and the test holds at θ.
16. **§4, translation at inverse limits.** Bounded conditions are not dense here, and the text says so. I checked each clause separately. Negation and existence both work, because a full condition that *decides* a statement about bounded names can be cut to its prefix. Σ_m agreement of M_s with M_θ then follows, since a bounded decision of either sign lies in the projected generic.
17. **§6.1.** The request is an existential quantifier over a Π_m condition, for every m ≥ 1. So agreement at degree m + 1 is enough. I checked in [Bagaria's paper](https://arxiv.org/pdf/1908.09664) that the class C^(n) is Π_n-definable for n ≥ 1.
18. **§6.2.** All three requests are Σ₂, since only the correctness of the rank hierarchy is unbounded. The three reflections give a K in V_s with the whole property. The remaining clauses of L† use V_p ≺ V_κ ≺ V_s, not Σ₂ agreement.
19. **§7.** I looked up Definitions 1.1 and 1.6, Theorem 1.7 and Corollary 8.5 in [BL]. They say what [E] needs. The "least cardinal" in Theorem 1.7 is used correctly. Inaccessibility of both cardinals is the remark after Definition 1.6. M contains V_κ as an *element*, by the argument given. V_s ≺ V_λ is then full elementarity, so one rank models all T_m at once.
20. **§8.** The sufficient test (10) gives a contradiction as stated. In §8.1 the Tarski–Vaught step is right, and so is the use of second incompleteness.

**Small computations of my own.** In the classical table of size 32 without the label 1, I checked the laws, the order rule, and the witnesses 17, 13, 3, 2. Row 17 sends level 0 to 1 and level 1 to 2, so it passes the interval rule. I also tested the value swap of §8.1 on 20,000 random samples of finite partial functions. It was an involution, kept domains and order, and gave agreement each time. These tests do not replace the proof.

**Published or posted texts I opened.** [BL](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf), the statements named above, and the proof of Theorem 1.7 in part. [Hu](https://hexagonmath.org/pdf/2612.03816v1), Lemma 15.1, and §16 up to Theorem 16.3. The differences from Hu (an inverse limit at the top, a later starting point for the master, a singular target height) stay within the hypotheses of Lemma 16.1.

## Not checked

- **The finite interpretation and its PA proof**: [two copies](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) and [the lower audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md). I did not open them. Everything that starts from F rests on them, including the ambient comparisons (2) in [A2] §1.
- [B], [X] and [H] §§1 to 6. I read them for what they supply, but did not audit them.
- [A2] §§1 to 4.1, for which earlier reviews exist. I found no problem while reading.
- [A2] §12: the comparison R(T_B) ⇒ F and R(T_B) ⇒ R(huge). It comes from [the upper argument](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md), §7. I only saw that the claims are stated there.
- Hou's thesis, which [A2] cites for the convention on super A₂. I used the definition as [A2] states it.
- The proof that one fixed PA proof handles all proof codes. I checked only that each new step adds a fixed finite number of formulas.
- The Codex reviews `F-super-A2-referee.md` and `F-ESR-referee.md`, and the other reports on these two files. I did not open them. I did see the folder page, the review notes on the principle page, and the [summary for T_\*](2026-12-31-claude-f-lower-t-star-summary.md), which says that two readers found [A2] §8.1 correct.

## Findings

All five are minor. None affects the result.

1. Place: [E] §5, second paragraph, "prefix homogeneity to conclude that the existence of the desired lift"; also [A2] §8.2.
   Problem: the height s is not said to stay fixed in the sentence to which the symmetry is applied. In [E] this matters, since Σ_m agreement was proved for the chosen height s and not for all heights.
   Repair: say that s is a ground parameter of the sentence. The symmetry argument allows this.
2. Place: [E] §4.1, "Coverage by bounded names".
   Problem: the statement mentions the generic, so the invariance argument is delicate, and it is given in a few lines.
   Repair: I believe the argument given. A shorter one avoids names of the generic. Every rank below h has size below h, which is a sentence without names, so the symmetry applies to it. An enumeration codes the rank by a short sequence of ordinals. Such a sequence already appears at a bounded stage, by closure of the tail. So every member has a bounded name.
3. Place: [E] §5, last two paragraphs.
   Problem: the number of comparisons and of old parameters in §§3.1 and 3.2 grows with m. The text says only that the list is fixed for each m and refers to [B] for the PA proof.
   Repair: one sentence saying that the induction on subformulas is carried out outside PA, once for each m. This is also why the union over m is not covered, as [E] §1 says.
4. Place: [A2] §10.1, "The conclusion is the following single assertion".
   Problem: the step from the comparisons to one sentence in N with the order as a variable is the centre of the argument. It is stated, not shown.
   Repair: name the class of requests (p, r, α, b, f) that have no child in the evaluating structure. Say that "this class has a member that passes at θ, and none that passes earlier" is refuted as one sentence.
5. Place: both files, the letter D.
   Problem: in [A2], D is a reference, a family of tests, a structure in §11 and a property in §10.3. In [E], D is a different reference.
   Repair: separate letters.

## What the result depends on

| result | status here |
|---|---|
| [two copies](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) | draft; part 1 has the verdict "holds with repairs named" |
| [lower audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), for the PA proof | an AI report, not a proved status |
| [bounded embedding](../results/f/exact-structural-reflection/F-bounded-embedding.md), including its §9 | draft |
| [almost huge](../results/f/exact-structural-reflection/F-almost-huge.md), §2 and the tower criterion | draft |
| [continuation](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md), Φ⁺; not needed for T† by [A2] §10.3, nor for T_m | draft |
| Hu's preprint, §§15 and 16 | outside text, not peer reviewed as far as I know |
| Bagaria and Lücke, corrected version | published, with a correction |

The comparisons among the theories do not use F or the forcing. They are [A2] §§9 and 11 and [E] §§6 and 7. They are ordinary ZFC arguments and could carry their own status.

## Confidence

About 88 percent that the new arguments in the two files are right, given the imports. About 95 percent for the comparisons that do not use F. For the whole implication from F, about 75 percent, because I did not audit the finite interpretation.

These would change my mind: a failure of the two ambient comparisons for tests that quantify over all ordinals of the surrounding interpretation; a case where the stages computed in V_s for singular s differ from the true ones; or a coordinate of the iteration where the value swap of [A2] §8.1 is not a legal name.
