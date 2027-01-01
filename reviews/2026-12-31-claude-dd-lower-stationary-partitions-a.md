# Report: A large-cardinal lower bound for delayed deletion

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md` at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: PA proves that DD implies uniform arithmetic Σ₁ reflection for T, where T is ZFC with one axiom for each n ≥ 2 saying that arbitrarily large κ satisfy the stationary partition property P_n.
verdict: holds as written

This verdict takes Hu's preprint as correct where the text says that its argument is unchanged. I read those parts of the preprint, but I did not referee it. The job that asked for this report sets statuses separately, so no status was changed here.

Links: [the text read](../results/delayed-deletion/lower-bound/delayed-deletion-large-cardinal-bound.md), [the principle page](../principles/dd.md), [Hu's preprint, version 1](https://hexagonmath.org/pdf/2612.03816v1). Below, "H" before a number means that preprint.

## The claim in my own words

A mask of width s acts as a strictly increasing map on positions 0, …, s−1, with s as the value "missing". A board is a finite set of such maps in which every pair J, K has a D with DJ = JK and d(D) = J(d(K)). Here d is the first position moved. DD says that for every k there is a board with a map K such that d(K) = 0 and K applied k times to 0 is still below s.

The theorem is one implication proved in PA. If DD holds, then for every code of a T-proof of a sentence "there are numbers y with θ(a, y)", with θ bounded and a given by numerals, such numbers exist. The quantifier over proofs is internal, so it includes proofs that use axioms P_n for nonstandard n. T is a scheme. Nothing is claimed about one cardinal that works for all n. The text also claims a stronger scheme (a κ with P_n in every definable closed unbounded class of ordinals) and, in §9, that the least width eventually exceeds every function provably total in T.

## What I read

- The whole text, §§1 to 10, and DD's principle page.
- The definition page `definitions/stationary-partitions.md`.
- The statement of DD in `results/delayed-deletion/statement/delayed-deletion.md`. Of the rest of that file I saw only single lines.
- In Hu's preprint: §§1 to 9 in full, §12, and the opening of §10. I compared each place where the text says "same", "unchanged" or "replaces" with the original wording.

## Checked

**§2, transports.** Answers to a product on either side are products or successive uses of answers. The first-move condition passes through both. Applying J to an edge, and composing edges, work with any choice of answers. Hu's identity H(3.4), which the text drops, is not used. Fixing B pointwise is the same as fixing every position up to B_H, because the maps are strictly increasing. So the monoid M is Hu's.

**§2, supply of trials.** I recomputed all orbit indices. (LB)_i has index i + Σ_{a≤i} u_a. The edge condition at r is an equality of indices, r − 1 + 2Σ_{a<r} u_a. The eligibility comparison is 4 + 2e against 5 + 2e. The map P with PL = LL shifts C_i to C_{i+1} only for i ≥ 1. The trial starts at C_3, so that is enough. The cells c, d are positive, ordered, fixed below p_c, and eligible at C_3. The orbit bound H + (ℓ+4)Δ leaves one spare Δ.

**§3.** I checked each bullet against H§§5 and 6. H Lemma 6.1 needs only one transport for each comparison. The closure for u ⪯ v ⪰ w follows from H§6.3 with two comparisons instead of six.

**§4, the record.** I checked covariance, monotonicity in the inputs, H(6.2), and the fixed slots.
- If L fixes everything below v, then Lλ = λ as data. This is simpler than in Hu's version, where the stored row could change.
- Each reading occurs under two rejections in D₁ and D₂, so the change of source from Lλ to λ goes in the needed direction.
- In step 3, the action I on the record is plain extension, since I fixes below T_0 and O_b < T_0.
- The definition is not circular. The readings use label domains that are already enumerated, and the bits use readings only.

**§5, the changed comparison.** This is the new part, and I spent the most time here.
- First closure. The cells of u lie below p_c < a_c < O_0, so W fixes them. The extension of u from F_0 to WT_0 followed by J is the slot (JWT_0, J) of u, so JWu ⪯ Ju is justified. The guarded sign at JWT has parameters JWp extended, because W takes O to the prefix at which they are stored.
- Second closure. QT_2 ≤ QT_b ≤ T_{b+1} < s, so Q is an allowed action. I, D and Q agree on T_0 and T_1. This puts the three low qualifications on the one prefix (QWO_0, QWO_1) that the command reads. The rejection of B, acted on by I, lands on QWO up to index b with parameters QWp. This is exactly the forbidden instance with J = Q, v₁ = ū, v₂ = Iu.
- The passage from these closures to L₀, D₂ and full qualification is Hu's, with fewer data to carry. No pairing of x with an image is needed.

**§6.** One transport P′ of P by J keeps the chain, all pairings, the fixing condition and Pc = d. The replacement for the last use of H(6.1) in H Lemma 9.1 is correct: apply h to "a code exists in B_0", use (2) at cell c_0 to get a code in B_1, and reflect back. H§§9.1 and 9.2 use only this comprehension.

**§7.** I went through every line.
- A set of L_2 of rank below κ_1 is in N_1 by H(9.2), and it is constructible there by elementary inclusion.
- κ is regular, by the usual argument with j(q).
- In the induction step, κ ∈ j(B) says that j(f)(t⌢κ) = i for all t in [H]ⁿ, since j(H) ∩ κ = H. That is the choice of H.
- The arity n enters one fixed formula as a parameter. So the induction is PA induction on a single arithmetic formula, and it covers nonstandard n.
- The reflection to L_0 is correct, also for definable closed unbounded classes.

**§8.** All axiom codes of T hold in L_0, and the arithmetic satisfaction predicate has fixed complexity. The final step uses one common finite realization. So the witnesses are numbers of the surrounding arithmetic and not only elements of a model.

**§9.** From k ≤ x² one gets y > f(k) ≥ s, so no witness y lies below s. The count H + (x+ℓ+5)Δ covers the x + 1 extra edges with one spare Δ.

**Attempts to break it.** I looked for a use of a second property of Laver rows, for a comparison of two different answers to the same pair, and for a hidden use of truth for formulas that mention j. I found none. The strength is also consistent with the upper bound LT ⇒ DD, since Hu's theory for LT is stronger than T.

**Small computations, by my own script.**
- The index calculations of §2 for heights 6 to 14: no failure.
- The 26 maps of the board for 01101, and the actions of the Laver tables of levels 3 to 6, closed under composition. Every pair has an answer in the closure. Several pairs have more than one (13 pairs for the board, 55 at level 6).
- Edges of heights 1 and 2 in these examples, transported and composed with every possible answer: no failure. These boards are so small that only 11 such checks arise. This is weak evidence.

## Not checked

- Hu's preprint as a whole. Its Lemmas 5.2, 5.4, 6.1, 6.2, 8.1, 8.2, 9.1 and 9.2 and its enumeration in §6.1 carry much of the weight. I read their proofs and saw no error, but this report is not a review of them. The preprint says that a Lean 4 formalization accompanies it. I did not look at that.
- The uniform production of proofs that constructible sets satisfy ZFC. This is standard, and I took it on trust.
- The remarks that compare T with other theories: the links to Friedman, Corazza and Taranovsky. The proof does not use them.
- The writer's script `check-deletion-trials.py`. I read it and did not run it. The reported total of 320 cases matches its parameter lists.

## Findings

No error and no gap. Five minor points.

1. Place: §4, condition (4) and the definition of S_i.
   Problem: minor. "Every action J" and "some W" do not say that the action is in M. An action outside M may move the base column, and the later steps fail for it. §2 announces that all later actions are in M, so the meaning is recoverable.
   Repair: write J ∈ M and W ∈ M.
2. Place: §9, the sentence starting "Suppose there are arbitrarily large k".
   Problem: minor. The comparison s ≤ f(k) and the value y need f to be total in the surrounding arithmetic. The text says only that T proves totality.
   Repair: say that the reflection just proved gives the value f(k) for each k.
3. Place: §5, "Use full columns of height at least b+1, and high enough for the compression inferences", and "after a uniform delay".
   Problem: minor. The bounds are described and not written out, while Hu gives explicit numbers. Uniformity in the formula code matters for nonstandard proofs.
   Repair: state the bounds as a recursion on the formula. With m for the closure of §3 and g for the guarded complementarity, two rejected readings close within m + 2 + g edges.
4. Place: §7, the induction on arity.
   Problem: minor. The text does not say that n is a parameter of one fixed formula. A reader may think that the formula grows with n, and then PA induction would not apply directly.
   Repair: one sentence that states the induction formula.
5. Place: throughout.
   Problem: minor. Letters are used twice. B is the base column, a guarded sign, a label segment and a set in §7. H is the height, a qualification and a homogeneous set. L₀ is a command in §4 and a constructible universe in §7. The file also has no `Depends on:` line.
   Repair: rename, and add the line.

## What the result depends on

- Hu, *Classical Laver tables and the Wholeness Axiom*, version 1, a preprint outside this repository. The lower bound fails if the lemmas listed under "Not checked" fail.
- No other result in this repository. The statement of DD is taken from [Delayed deletion](../results/delayed-deletion/statement/delayed-deletion.md), and nothing proved there is used.

## Confidence

About 88 percent that the argument is correct, given Hu's lemmas. Most of the remaining doubt is about the long list of routine checks that the text and the preprint share, such as the legality of records in the label enumeration.

These would change my mind: an error in H§§5 to 9; a board and a record for which one of the two closures of §5 fails; or a step in §6 where two different transports of the same pair must agree.
