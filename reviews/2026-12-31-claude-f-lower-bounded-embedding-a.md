# Report: Full-domain triples, a bounded elementary embedding and extendibility

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/exact-structural-reflection/F-bounded-embedding.md` at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA + F proves uniform arithmetic Σ⁰₁ reflection for ZFC + "there is an extendible cardinal". This is statement (1) of the file. Before forcing, the argument produces a model of ZF that contains, as a set, an elementary embedding between ranks, statement (7).
verdict: holds as written

The verdict is conditional. It assumes the two-copies interpretation and its comparison of labels (see "What the result depends on"), which this reader was told to assume. It covers the basic bound (1) only. It does not cover the strengthening in §9. No status was changed with this report.

## The claim in this reader's words

F says: for every k there is a finite left-distributive table with k marked levels. Each increasing triple of marks a < b < c is the start of the orbit of some row. For each further mark d, such a row can be chosen that sends every level below c to a level below d.

The proof has four stages.

1. In PA, F gives arbitrarily high and long chains of columns, carrying two nested "two-copies" configurations at once. A complete theory of labels is read off from them. It interprets four transitive models N_c ≺ N_d and N_b ≺ N_f of ZF, with N_c ∈ N_d ∈ N_b ∈ N_f. They have the same natural numbers, and each is closed under subsets of its elements taken in the surrounding interpretation.
2. The row that moves the first configuration to the second gives a map from N_d to N_b, seen only from outside. One label Z is built that codes the graph of this map for all inputs, including later ones. So the graph is a set in N_f.
3. In N_f this gives sentence (7): V_κ ≺ V_λ ≺ V_θ, and an elementary j from V_λ to V_θ with critical point κ, j(κ) = λ and range cofinal in θ. Here κ and λ are inaccessible in a form that makes sense without Choice.
4. In ZF, (7) gives a set forcing after which a certain rank is a model of ZFC in which κ is extendible. Forcing does not change arithmetic, so reflection for ZF + (7) gives reflection for ZFC with an extendible.

The meaning of "extendible" agrees with `definitions/extendible.md`: for each α > κ there is an elementary i from V_α to some V_β with critical point κ and i(κ) > α.

## What was read

- Read line by line: §§1 to 6, 8, 10.1 (first paragraph only), 10.2.
- Read more lightly: §§7, 9, 10.3, 11. They are not needed for the claim.
- Read for the interface, not refereed: `results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md` (Parts 1 to 7), `results/f/full-domain-triples/drafts/F-all-finite-subtleties.md` (§§1 to 3 and the start of §4), and `results/f/full-domain-triples/reports/F-lower-bound-audit.md`.
- Looked up: the cited [preprint by Hu](https://hexagonmath.org/pdf/2612.03816v1), version 1, §§5 to 7, 8.2 to 9.3, 15 and 16. It is a preprint. Its lemmas were compared with their use here. Lemma 15.1, Lemma 16.1, Lemma 16.2 and §16.2 were also followed as proofs.
- The earlier AI report `F-bounded-embedding-review.md` was opened only after this reader had reached a verdict. It led to no change in the verdict. The point about j in finding 3 is also made there.

## Checked

**The nested seed (§2).** Starting from the same marked column S, the row R₀ gives S → R₀S → U⁰. The next fresh row P starts a new edge above all of this, and P² stays visible there by the extra fact in Part 1 of the two-copies draft. The needed edges O → T⁰ and D → T⁰ follow, and so do the corresponding edges for the second seed. The critical cell of the second seed, moved by P², is exactly b = P²c. The transported second row fixes everything below p_b. The cell d is eligible at D, because acting by P on S → O gives O → D. The cell b is eligible at the earlier anchor column P²R₀S. An action used to compare the second pair fixes all data of the first seed, and an action used to add a pair to the first seed carries the second seed along. So both pairs can live in one selection.

**The stored parameter (§2, formula (2)).** The times match because L_{Kp}K = KP. If L fixes below t and I = K▷L, then IK = KL and I fixes below Kt. Both KO₀ and KD₀ lie strictly below Kt, also when Kt is the top. So I acts trivially on every label at these two times, and the displayed computation gives F_{KL} = F_K on every input. The reindexing under a further action composes correctly. There is no circularity: the label domains are fixed first, and the record is then shown to occur in them.

**Late pairs (§3, (3) and (4)).** All coordinates of a cell below d are below p_d = O₀. So the position-seven action Q fixes that cell, and the new pair has the required qualification. In the comparison, Ix ⪯ I(Qu) = Q(Pu) uses only that Q fixes below O₀. Other old arguments must lie below c, and they do wherever (4) is used.

**The signed test (§3).** The ranks are fixed. The test persists under action and under raising the last coordinate. It is decreasing in both inputs, so the signs in (5) are increasing. This reader rederived the closure of A^ε(x,y) with the opposite sign of φ(x′,y) by way of χ. Both orders of the two upper arguments are needed, one for each ε, and both are available because (4) holds for both signs. The bound variable z is never treated as an old argument. Complementarity of the new signs follows by branching on φ(x′,y), after adding a pair at the cost of one edge. The out-of-range case is immediate.

**The record (§4).** With the parameter h, the identities for transport, for restricted rollback and for fixation are the ones Hu's Lemma 7.1 and Proposition 7.3 need. In the first closure the contradiction takes place on a chain that still carries both seeds. In the second closure only transport is used, by way of Ih = Q(Wh). Complementarity at the short prefix QC is not used. This is the step most likely to hide an error, and none was found. Formula (6) follows for all named inputs, and the value does not depend on the chosen pair.

**From labels to (7) (§§5 and 6).** The graph is cut out of N_d × N_b by comprehension for labels and belongs to N_f by closure under subsets. Internal elementarity is obtained from one fixed formula, satisfaction in a set structure, with the formula code and assignment as paired inputs. So no step goes from "each standard formula" to "all internal codes". A cofinal map from a lower rank into κ would be fixed entry by entry and yet become cofinal in λ. That is a contradiction. The chain argument for j: B → C and the proof of B ≺ C work in ZF, for internal codes too. N_d ≺ N_b is never used.

**Hu's Lemma 15.1 with V_κ, V_λ, V_θ (§8.1).** Hu uses that the whole map is an element of the target. Here it is not. The proof needs only restrictions of the lifted map to single sets, and these exist because j has cofinal range. The lemma is reflected first from V_λ to V_κ and then passed up to V_θ. Nothing in Hu's §§16.1 and 16.2 needs θ itself to be regular. Heights used at direct limits are inaccessible in V_θ by definition of the iteration. Lemma 16.2 is applied at λ, which is inaccessible.

**The bounded master condition (§8.2).** For q in G_ξ, the part of j(q) below λ is q restricted to κ, which lies in G_λ. Both hypotheses of Hu's Lemma 16.1 hold: the supports are jointly bounded at each direct limit above λ, because the forcing Q_ξ is an element of V_λ; and the family has size below λ ≤ d_τ after forcing with Q_λ. The lift then has its source inside V_λ[G_ξ] and its restriction to rank α is a set in the target.

**Reflection (§8.3).** The displayed assertion has parameters p, α, κ, all in V_λ. It holds in V_θ with η = j(ξ), β = j(α), δ = λ. So it holds in V_λ, and the reflected witnesses are correct in V_θ. The reflected condition lies in Q_λ and strengthens p, and the bound on V_{β+ω} keeps both ranks unchanged in the rest of the iteration. Density for each α is enough. No single choice of conditions for all α is used.

**Base theories (§10.2).** The order is PA + F, then reflection for ZF + (7), then a proof inside ZF + (7) that the forced set model satisfies every axiom code of the target theory, then a translation of proofs that PA verifies. No quantifier over k, over formula codes or over α changes place.

**Small computation.** An independent script built the 32-element classical table without the label 1. It confirmed the laws, 31 transformations and 25 level maps, 5∗5 = 6, 21∗5 = 22 and 4∗5 = 13. It confirmed IK = KL with the fixation bound for all 961 ordered pairs, and also L_{K(Lp)}I = I L_{Kp} for every row p. It confirmed the four marked triples and the interval condition for row 17. This tests the algebra only, not labels or records.

## Not checked

- The two-copies interpretation itself: fresh edges, compression, the filter on labels, the record construction with the changed endpoint, selection, and the ZF interpretation. These were assumed. So was the coding of proofs in the last part of the lower-bound audit.
- Hu's preprint as a whole. The parts named above were read once and seem correct. They have no other confirmation known to this reader.
- §9 (the C⁽ⁿ⁾ scheme), the finite multiplicity remark in §10.1, and the comparison with the earlier bound in §10.3.
- No part was checked in Lean.

## Findings

Errors: 0. Gaps: 0. Minor: 5.

1. Place: §3, "The generalization of S §3 costs one last edge".
   Problem: minor. A position-seven witness needs columns of height at least 7. The cited Part 6 allows height 6, and this file states no bound here.
   Repair: say that the height is at least 7 and above all ranks used. Heights are arbitrary, so nothing is lost.
2. Place: §4, the paragraph after (6), "separate from N_d × N_b using the represented relation".
   Problem: minor. Read as Separation inside N_f this is not justified, since Z is not known to be an element of N_f. The next sentences give the right argument.
   Repair: keep only the argument by label comprehension in the surrounding structure, then closure of N_f under subsets.
3. Place: §6, "It need not contain j as an element", and §8.1, "The full j need not be in C".
   Problem: minor. In fact j is never an element of C, because its range is unbounded in θ. The argument respects this throughout.
   Repair: say "does not contain".
4. Place: §8.3, the quoted assertion.
   Problem: minor. "q in Q_η strengthening p" makes sense only if η is at or above a stage containing p. The condition on η comes after the quotation, as something one "may require".
   Repair: put "η is a successor above a stage containing p" into the assertion. The witness η = j(ξ) satisfies it.
5. Place: §4, first sentence, "Take a cell a above b and the old data".
   Problem: minor. It is not said whether p_a must lie above all coordinates of the two stored prefixes, or only above the cell b. §10.2, item 2 says the former.
   Repair: state it in §4. The two-edge argument gives such a cell.

## What the result depends on

- `results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md`, Parts 1 to 6 and 7A: draft. Assumed here.
- `results/f/full-domain-triples/drafts/F-all-finite-subtleties.md`, §§2 and 3: draft. The extension of §3 to all cells below d was checked here.
- `results/f/full-domain-triples/reports/F-lower-bound-audit.md`, L1 to L4 and the uniform proof codes: draft. Assumed here.
- Hu's preprint, §§5 to 7, 9, 15, 16: outside this repository, not verified end to end.

If this report is used to set a status, the line should name these assumptions.

## Confidence

About 0.88 that the step from the assumed interpretation to (1) is correct. About 0.93 for §8 alone, from (7) to the forced model. These numbers do not include the chance that the assumed two-copies parts fail.

What would lower it: an error in the filter on labels or the changed first bit of the record, since §4 reuses both; a use of complementarity on a short prefix that this reader overlooked; or a flaw in Hu's Lemma 16.1. What would raise it: a Lean proof of the record lemma of §4 for a signed test with a stored finite function as parameter.
