# Report: Full-domain triples, a bounded elementary embedding and extendibility

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/exact-structural-reflection/F-bounded-embedding.md` at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: formula (1) of the file. PA together with F proves uniform arithmetic Σ⁰₁ reflection for ZFC plus "there is an extendible cardinal". Before forcing, the proof reaches sentence (7), an elementary embedding between ranks as a set in a model of ZF.
verdict: holds as written

The verdict is conditional. It assumes the two-copies interpretation ([L](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), with the repairs in [A](../results/f/full-domain-triples/reports/F-lower-bound-audit.md)). It also relies on lemmas of a preprint by Hu that is not peer reviewed. It does not cover §7's measurable fallback, §9, §10.1 or §10.3.

Count: 0 errors, 0 gaps, 5 minor points.

## The claim as I understood it

F says: for every k there is a finite left-distributive table with k marked levels such that every marked triple a < b < c is visited in turn by some row, and, for each further mark d, such a row can be chosen to keep every level below c below d.

The claim is an implication proved in PA. If F holds and ZFC + "there is an extendible cardinal" proves that a program halts, then the program halts. There are three stages.

1. From F, PA builds a satisfaction predicate for a structure of labels. In it there are four nested set universes N_c ∈ N_d ∈ N_b ∈ N_f, each a model of ZF, with N_c ≺ N_d and N_b ≺ N_f. The new work is one label that records the map from N_d to N_b for all inputs, including inputs named later. So the map is a set in N_f.
2. In N_f this gives (7): V_κ ≺ V_λ ≺ V_θ and an elementary j from V_λ to V_θ with critical point κ, j(κ) = λ and j''λ cofinal in θ. Here κ and λ are strongly inaccessible in the sense that no lower rank maps cofinally into them. Choice is not available.
3. In ZF, (7) gives a set forcing that forces a rank of height λ satisfying ZFC + "κ is extendible". Forcing does not change arithmetic, so reflection for ZF + (7) gives reflection for the target theory.

Nothing is claimed about an embedding of type (7) in a model with Choice.

## Checked

Every step of §§1–6, §8 and §10.2 was read line by line.

**§2, nested seeds.** I recomputed the edges. The second seed is built first at the same marked base S. Its double image under P has base D = P²S, critical cell b and image cell f, and its chain is the common chain T. From S → PS → PU⁰ one gets O → T⁰, and from S → U⁰ one gets D → T⁰. P² is applied only to points below the fresh first image, which is exactly what the interval rule of F supplies. The distinguished action is a single row after every step.

**§2, the stored function h.** The point to fear is an action L that fixes all levels below the present time and still moves the label p. For such L the proof needs L_{KLp} and L_{Kp} to agree on all labels at time KO₀, not only on images under K. The computation with I = K▷L gives this, because KO₀ and KD₀ are both strictly below Kt and I acts trivially on labels there. It remains right when Kt is the top. There is no circularity: the label domains are defined without reference to h, and the new record is then shown to pass their filter.

**§3, pairing (3) and comparison (4).** The witness Q from O fixes the cell of x because that cell lies strictly below p_d = O₀. The bound QD_H < QE₀ ≤ E₇ keeps the retained data. In (4), I = Q▷P sends c to Qd, and Ix ⪯ Q(Pu), which extends to Qx'. Both inequalities point the right way for signs that increase in their inputs. Bottom labels are covered too, since a number present at E₀ is present at the new anchor.

**§3, the two new signs.** I rederived all four closures. The step with χ uses (4) for two pairs with the same source x and the images x'' and x', in an order that depends on the sign. The bound witness z is never treated as an old argument. That matters, because z need not lie below c. Without a given pair, the whole offending chain is first moved by the one-edge pairing step, and h moves with it: the function computed from QO, QD and Qp is the Q-image of h.

**§4, the record.** I went through both closures of L §3, both storage bits, restricted rollback, and the filter of Hu §6.1 with h as an extra parameter. Rollback needs W(Lh) = (WL)h and covariance needs (L▷W)(Lh) = L(Wh). Both hold by reindexing with the finer action monoid. In the first closure complementarity is used only on the chain through JWT^N, where both seeds survive. In the second closure Qh is h extended, since the record starts later than both past prefixes, and no complementarity is used at the short prefix. The graph then is an ambient subset of N_d × N_b, which is a set of N_f.

**§5.** Each listed transfer uses a fixed formula, with parameters that are either paired or strictly below c. Internal elementarity comes from one satisfaction formula for set structures, so it covers nonstandard codes. Inaccessibility of κ and its transfer to λ are right: a short cofinal map into κ would be sent to a map with the same values that is cofinal in λ. The argument does not use N_d ≺ N_b.

**§6.** All parts of (7) follow. The union argument needs only agreement of the ranks V_{j(α)} with each other on a list closed under subformulas. B ≺ C follows by applying j to "B agrees with its relativization to A", as j(A) = B. C satisfies ZF by elementarity, although θ is singular. Every restriction of j to a member of B is in C.

**§8.1.** I compared this with the text of Hu's Lemma 15.1. His proof uses that j is a member of the target. Here it is not. The only use is to have restrictions of the lifted maps to single sets, and these come from restrictions of j to bounded sets of names. The rest of his proof works with κ, λ and C in place of his first two critical points and target. The regularity step uses cofinality of the image sequence in λ, and the dependent choice step uses that proper histories already lie on the left.

**§8.2.** For q in G_ξ the prefix of j(q) at λ is the restriction of q to κ, because Q_κ is a direct limit with conditions in V_κ. So it lies in G_λ. Both hypotheses of Hu's Lemma 16.1 hold: support bounds are uniform, since Q_ξ ∈ V_λ and each later direct limit is strongly inaccessible, and Q_ξ has size below λ after Q_λ. The size bound at α+ω transfers, and the closed tails fix the ranks concerned.

**§8.3.** The reflected sentence has parameters p, α, κ only, all in V_λ. Its witnesses in C are j(ξ), j(α), λ. B ≺ C moves the witnesses below λ, and the same inclusion returns the forcing statement to C. The size bound at β+ω protects the small embedding in the tail. Density for each α separately is enough, and i(κ) = δ > α is part of the sentence. This gives extendibility in the usual sense.

**§10.2.** Only one instance of (7) is used, with a fixed number of seeds and records. The pairing requests are scheduled fairly, and each costs one edge. The step from ZF + (7) to the target theory is a fixed set-forcing proof together with a check of proof codes in a set model.

**Small cases.** I wrote an independent script for the 32-element classical table with label 1 removed. It confirms closure, left distributivity, the preorder, and the four witness rows 17, 13, 3, 2, with row 17 passing the interval rule. It confirms the numbers in §2: 31 transformations, 25 level maps, equal level action of rows 5 and 21, 5∗5 = 6, 21∗5 = 22, 4∗5 = 13. All 961 pairs (K, L) satisfy IK = KL and the fixation bound. For all pairs and all 31 labels p the identity L_{KLp} I = I L_{Kp} behind the stored function holds on the table. This tests only the algebra, not labels or the interpretation.

## Not checked

- L and A were read in full as the interface, but not refereed. Their conclusions are assumed, as the task says. S (`F-all-finite-subtleties.md`) was read for §3 only; its descent is not used.
- Hu's preprint ([2612.03816v1](https://hexagonmath.org/pdf/2612.03816v1)): I read §§5.2–9 and 15–16 in the public PDF. I checked the statements used and followed the proofs of Lemmas 15.1, 16.1 and 16.2. I took his arithmetic in PA (§§2, 8.3) on trust.
- §7 (the measurable fallback), §9 (the correctness scheme), §10.1 and §10.3 were read but not refereed. The claim does not depend on them.
- The cited works of Solovay, Reinhardt and Kanamori, of Hou and of Bagaria were not looked up. They only name the benchmarks.
- I read the older [review by Codex](../results/f/exact-structural-reflection/F-bounded-embedding-review.md) after reaching my own verdict. I did not read the other report of this date on the same claim.

## Findings

No errors and no gaps found.

1. Place: §6, paragraph after (7), and §8.1, "The full j need not be in C".
   Problem: minor. The wording is too weak. j is never in C, because its values on ordinals are cofinal in θ. Nothing in the proof uses the weaker wording.
   Repair: say "j is not in C".
2. Place: §1 reading key, §2 formula (2), and §§3–4.
   Problem: minor. Letters are used twice. K is both the rejection operator and an action, and D is both the column P²S and a signed test. In (5) and in the fixation check these meanings stand close together.
   Repair: rename the action index or the operator.
3. Place: §4, second sentence, "a cell a above b and the old data".
   Problem: minor. Being above the old data is not defined. What the proof uses is that a is strictly above b, that a is eligible at U, and that U₀ is above the retained prefixes of O and D. It does not use that actions fixing below A^a_0 fix those prefixes.
   Repair: state these three conditions.
4. Place: §4, first bullet, reading command.
   Problem: minor. The condition that the query coordinate stays visible under J (Jt₂ < s) is only implied by "through t₂". A asks for the same condition to be written out in L.
   Repair: write it.
5. Place: opening "Status" paragraph, and the first line of "Reading key and dependencies".
   Problem: minor. The file says that there is no referee report, but one stands beside it. It also names a revision of the private source for L, S and A, which a public reader cannot open.
   Repair: a dated note that points to the report and to the public copies.

## What the result depends on

- [L, two copies of a chain](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), §§1–6 and 7A: draft. Essential.
- [A, lower referee report](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), L1–L4 and the proof templates: draft. Essential, since it repairs L and supplies the uniform treatment of proof codes.
- [S, all finite subtleties](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md), §3 only: draft. Its pairing argument is redone here for a wider range.
- Hu's preprint, §§5–9 and 15–16: outside work, not peer reviewed as far as I know. Essential.

If any of these fails in the parts named, the claim returns to open.

## Confidence and what would change it

About 88 percent that §§2–6, 8 and 10.2 are correct given the assumptions above. This number does not include the risk in L, A or Hu's preprint.

The most delicate step is §4: one record, fixed early, must answer correctly for all later inputs. My confidence would drop if a case were found where the stored function h changes at a later slot, or where complementarity of the new signs is needed at a short prefix without both seeds. A machine check of the slot law for h and of the two closures in §4 would raise it most.
