# Report: the canonical model bound for F, and the failure of its converse

Written by Claude (claude-opus-5-6) on 2026-12-31 from [canonical-model](../results/f/canonical-model/README.md) and [canonical-model-converse](../results/f/canonical-model-converse/README.md) at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated), for both files
reader: Claude (claude-opus-5-6), who took no part in the work and did not look at any other report on this claim
other vendor: yes
claim: (1) PA + F proves arithmetic Σ⁰₁ reflection for ZFC with a proper class of extendible cardinals and a transitive set model of Z_can, a choiceless theory with determinacy. (2) For the stronger theory T extracted from the same construction, neither T nor PA + R(T) proves F, if S is consistent. (3) One extra extension of a map, added to the local configuration, does give F.
verdict: holds as written

The verdict is conditional, as the two files themselves say. It assumes the earlier lower-bound chain for F, which consists of drafts, and the results of an outside manuscript. It is no reason to raise the status above draft while those stand. Errors: 0. Gaps: 0. Minor points: 6.

Short names used below: **G** is the canonical-model file, **C** is the converse file, **T-note** is [F-truth-above-the-image.md](../results/f/columns-and-reflection/F-truth-above-the-image.md), and **BM** is the manuscript *A canonical model of set theory* (Berkeley Inner Model Theory Group, 27 December 2026).

## The claim as I understood it

Let M be the ZFC model that the earlier notes build from F by forcing. It has inaccessibles a < b < μ with M_a ≺ M_b ≺ M_μ ≺ M, and a proper class of extendibles. It also has maps J from a family B_a of predicates on M_a to the matching family B_b. Each J sends its critical point r to a, sends a to b, and preserves truth in two higher ranks.

BM defines an inner model N that satisfies ZF and determinacy.

1. G says that J restricts to an elementary map j from N_{a+1} to N_{b+1}, and that the graph of j lies in N. So j gives a huge-type measure inside N, and N_a is a transitive set model of Z_can.
2. C collects what holds at the pair (a, b) into one sentence and calls the result T. Put S = T + "some inaccessible γ has V_γ ⊨ T". C says that M also satisfies S, so PA + F proves R(S). Since S proves R(T), a proof of F from T, or from PA + R(T), would make S prove its own consistency.
3. C also says: suppose one of the maps h_r extends, inside the higher canonical model Y, to an elementary map on a rank Y_α with a fixed α between a and b, still sending a to b. Then F holds. The height α does not depend on the number of marks.

## Checked

**BM.** I read the public copy that the files cite. I compared the cited definitions and statements with their use: Definitions 2.1 and 2.2, Theorems 2.3, 2.7, 2.8, 2.13, 2.15, 2.24, 2.27 and 2.31, Propositions 2.4, 2.28, 3.1, 3.2 and 3.12, Corollaries 2.9, 2.11 and 2.14, and Theorems 3.3, 3.6 and 3.7. Each use in G §§2 to 4 and C §§3 and 4 is within the hypotheses: ZFC, a proper class of supercompacts, and countably distributive proper forcing of size below a supercompact. I did not verify BM's proofs.

**G §2, two generic copies.**
- Copy 1 needs only the upper master. That suffices for μ supercompact and V_μ ≺ W₁.
- The unions D₀ and D₁ are equal: a name from copy i is caught at a bounded stage, and that stage is present in an extension of copy j.
- Galvin-Hajnal ranks and least representatives persist, by the comparison with canonical functions. Failed club tests persist because stationary sets persist. So the canonical subsets agree, then the levels L_μ(C_η)[F_η], then N below μ.
- The intersection of two mutually generic extensions, on subsets of a shared set, is the shared extension. This gives (2).

**G §3, local approximation.** I checked the commutation i(k) = k^G on the needed ranks, the independence of i(e) from the generic, and the decoding of k on C_η. I checked that the target construction N[χ′] is contained in N and contains e. The last step is k(A) ∩ k″N_α = k″A. It uses only α < k(δ) and the fact that both constructions agree at rank α.

**G §4.** I checked (5) in both directions, and (6). The graph argument is right: the code C lies in N_{a+1}, and its fibers are moved correctly because N_ξ is fixed. I checked the measure (ultrafilter, fine, normal, r-complete, seed of order type a), then the reflection from N to N_a.

**C §2.**
- The stationarity argument: the preimage of the club D is club in r and is fixed pointwise, so r is in D.
- The three reflections that give (3), in the order b, then a with h bound, then r. They need h in M_b, which holds.
- M_μ ⊨ T, and hence M ⊨ S.
- The incompleteness argument and its iteration to T_ω. Only consistency of S is used.

**C §3.** X = Y_θ holds. The induction on rank uses only Y_a = N_a and the approximation lemma inside M_θ.

**C §4.** D_z is definable over Y, since the list Δ is a fixed finite list. So C lies in N_{b+1}. The club test transfers between the two higher ranks. Then (8) follows from the constancy of D_z on C, and (9) from (8) by intersecting two ω-club sets.

**C §5, line by line.**
- Top row: crossing, the full-prefix and proper-prefix tests, and (13). The children at widths z and b agree as raw trees because every label at width a has a support η < a and u(η) < z.
- The new triples are exactly (r,a,b), (p,q,b), (p,a,b) and (p,r,b), with p < q < r. The table covers all of them. The map g is needed for (p,r,b), since g fixes r and f does not.
- (14) returns R_ξ T, whose support ξ is below m. So both extra conditions of §5.2 hold at a and at every earlier mark.
- The transfer back uses f(r) = a and f(m) = z. It gives the same formula with n + 1 marks.
- (15) was checked for cuts below, at and above c, for rows ending at or after c, and for rows ending before c. The last case is where the strict bound s < m_v is needed.
- The interval test, the order-three identity and the identification of levels follow from (11).

**Independent check by computer.** With a small script I confirmed the size-32 example: left distributivity, closure after deleting 1, the order-three comparison with the valuation levels, the witnesses 17, 13, 3, 2, and the interval test for row 17.

## Not checked

- The proofs in BM. It is a recent manuscript, and I know of no refereed version.
- The passage from F to the forcing model M, and the single PA proof that covers all proof codes. This covers the two-copies interpretation, the graph record, the iteration and its homogeneity. I read the [T-note](../results/f/columns-and-reflection/F-truth-above-the-image.md) through its §5, [F-full-rank.md](../results/f/columns-and-reflection/F-full-rank.md), and most of [F-coverage-and-endpoint.md](../results/f/columns-and-reflection/F-coverage-and-endpoint.md), only to see that G and C quote them correctly.
- Relied on without reading: [F-super-A2.md](../results/f/exact-structural-reflection/F-super-A2.md), [F-bounded-embedding.md](../results/f/exact-structural-reflection/F-bounded-embedding.md), [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), the [lower audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md) and the preprint of Hu.
- The general tree facts of C §5.1. I read their proofs in the [upper audit](../results/f/full-domain-triples/reports/F-upper-bound-audit.md), U1, and in §3 of the [almost 2-huge note](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md), but did not redo them in full.
- G §5, on what blocks a huge cardinal. It is not part of this claim. I read it without a line-by-line check.

## Findings

All are minor. None affects a conclusion.

1. Place: C §2.1, after (3), and the sentence about weakenings in §2.2.
   Problem: minor. The theory named in (A) of G is the one a reader thinks of as "the theory extracted from F". C refutes the converse for the stronger T. It does not say that T proves the theory in (A), so the converse of (A) itself is not stated.
   Repair: add three lines. In T, clause 2 of Q puts j in N, so the measure of G §4 exists in N at (r, a) for stationarily many r < a, and it has rank below b. N_a ≺ N_b then gives the measure clause in N_a. ZF holds in N_a because a is inaccessible, and the determinacy and ω₁ clauses are local. So T proves the theory in (A), and (5) covers it too. I checked this.

2. Place: C, opening paragraph "One extra extension suffices", and (10).
   Problem: minor. Read alone, it can be taken to say that T plus (10) proves F. What is shown is narrower: F follows from (10) at the original pair in M, or from the abstract hypotheses of §5. The argument of §§3 and 4 uses facts that (3) does not list, for example a supercompact below an extendible inside M_a. C §6 says that these must be added.
   Repair: say "together with the local hypotheses of §§3 and 4" in the opening.

3. Place: G §3.1, the tower representatives and "the domain of i(k)".
   Problem: minor. The text uses both V_{i(χ)} of L and bounds below χ. It does not say that i(χ) = χ.
   Repair: state it. It holds because the tower has size ν and χ is inaccessible above ν.

4. Place: G §3.1, "uniformly definable in (N, η)".
   Problem: minor. In BM, Proposition 3.2, the definition is over N with its club-filter predicate. The proof needs the equality of the models with that predicate. BM Theorem 2.3(3) and (4) give exactly this, but G writes only N.
   Repair: write the structure with the predicate.

5. Place: G §2.1, second bullet, closure of the intermediate tail over the other prefix.
   Problem: minor. The order is witnessed by conditions in the prefix generic. A descending sequence needs one prefix condition below all its countably many witnesses. This is not said.
   Repair: one line. The prefix forcing is countably closed and adds no countable sequences, so by density its generic contains such a condition.

6. Place: G §4, "Arithmetic bookkeeping", and C (4).
   Problem: minor here, because both files state it as an assumption. The uniform PA proof is not written out for the added material. That material consists of BM's theorems used inside set models, the second generic, and the sentence S.
   Repair: list the fixed ZFC theorems used inside M and the fixed sentences added, so that a later write-up of the uniform proof can include them.

## What the result depends on

| used for | result | status now |
|---|---|---|
| (1), (2) | [two-copies interpretation](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) | draft, repairs asked for in part 1 |
| (1), (2) | [T-note](../results/f/columns-and-reflection/F-truth-above-the-image.md), [full rank](../results/f/columns-and-reflection/F-full-rank.md), [endpoint](../results/f/columns-and-reflection/F-coverage-and-endpoint.md), [iteration](../results/f/exact-structural-reflection/F-super-A2.md) | draft |
| (1), (2), and (3) at the original pair | BM, outside this repository | not verified here |
| (3) | [tree algebra, U1](../results/f/full-domain-triples/reports/F-upper-bound-audit.md) | checked by a second reader |

The abstract theorem in C §5 uses neither BM nor the lower-bound chain. It is the best supported part. It could be split off and given its own status.

## Confidence

About 90 percent for the abstract theorem of C §5. About 85 percent for the new steps of G §§2 to 4 and C §§2 to 4, given the imports. I give no number for the imports. Three things would change the verdict: an error in BM's Theorem 2.3 or 2.24, a failure of the truth transfer (1) in G, or a proof that the uniform PA interpretation does not extend to S. An error in BM alone would leave C §5 untouched.
