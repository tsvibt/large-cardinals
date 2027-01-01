# Report: F from weaker rank embeddings (the hypotheses D, S and J)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/variable-prefixes/README.md`, `results/f/variable-prefixes/single-maps.md` and section 4 of `results/f/columns-and-reflection/C-endpoint-upper.md`, at commit f7fa3ba3827b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the sources do not name the version)
reader: Claude (claude-opus-5-6), second of two separate readers of this claim; I did not see the other report
other vendor: yes
claim: ZFC + D proves F. Over PA, arithmetic Σ⁰₁ reflection for S (finite lists of marks with locally stable maps) proves F, and so does reflection for J (one map per triple). In reflection strength D lies below the hypothesis B that was obtained from an almost 2-huge cardinal.
verdict: holds as written

The verdict assumes the tree algebra (items 1 and 2 of section 4 of the README), whose write-up is a draft. It covers the claim above. It does not cover README section 7.2 or the comparison with Laver periods (see "Not checked").

## The claim as I understood it

All maps are elementary maps u from a full rank V_r to a full rank V_s, both models of ZFC. "A map for (a,b,c)" has critical point a, u(a) = b, u(b) = c and b < r < c < s, with a, b, c inaccessible.

- **D.** There are fixed κ < λ < ν such that for every f from κ to κ there is one ξ < λ that works for all t < λ: some map j for (κ,λ,ν) has j(f)(κ) = ξ and j(t) < r. The map may change with t. The value ξ may not.
- **A(n).** There are n inaccessible marks. For each triple a < b < c and each w < b there is one γ < c such that maps for (a,b,c) with u(w) = γ have source heights cofinal in c. Target heights stay below the next mark. S is ZFC with A(0), A(1), A(2) and so on as separate axioms.
- **I(n).** There are n inaccessible marks d, each with two cuts ℓ_d < h_d < d, and one map per triple. The map satisfies the inequalities (3). At each mark strictly between b and c it has an elementary substructure satisfying (4). J is ZFC with all the I(n) as separate axioms.

The claims are: D gives a rank model of "for all n, A(n)"; A(n) proves F(n); for n ≥ 3, A(n) proves that some rank satisfies ZFC + I(n); and I(n) proves F(n). The PA statements follow by translating proofs.

## Checked

Every step named here was worked through by hand.

**The two forms of D (README, introduction).** They are equivalent. The value j(f)(κ) is always below λ, so the function g of failing inputs is total.

**From D to A(n) (README section 3).**

- The order of choices is sound. The function f is fixed first, then g, then ξ, and only then the heights t₀ and t₁. This is exactly the order of quantifiers in D.
- The negation of P gives f(p) before γ, and a bound B(p,γ) after γ. So g has domain λ, and regularity of λ bounds it.
- In (4), R₁ < r makes j(R₁) defined and below s. The comparison of V_{R_i} with V_ν is the image of the comparison of V_{t_i} with V_λ.
- In (5), H has source height R₀, and its graph is an element of V_{D₁}. Both H and U are restrictions of the same j, so U(g)(H(ξ)) = j(g(ξ)). The contradiction R₀ < j(g(ξ)) < R₀ is correct.
- In section 3.3 I computed U(B_a) and U(C_ab) explicitly. The test at κ is P(a,κ,λ) in the first case and P(a,b,κ) in the second, both evaluated in V_{D₁}. Both follow by upward absoluteness from V_{R₁}. The comparison of V_κ with V_{R₁} holds because both are elementary in V_ν.
- In section 3.4 the recursion is external and finite. Each chosen list is finite, so it lies in V_κ.

**The root built from one map (README section 4, item 3, and C-endpoint section 4).** I checked each admission test at each prefix v, including v ≤ a, v = a, a < v ≤ b, v = c and full width. The inequality q_t < t needs only q_t ≤ l < c, which holds. Neither r nor s has to be inaccessible. Equation (9) is an equality of trees, because u sends the algebra at width b into the algebra at width c.

**Absoluteness at singular heights (C-endpoint section 4).** The children of a node at width l are indexed by algebras at widths below l. Replacement inside V_a collects these, and V_a has all subsets of the resulting set of paths. The argument holds for every full rank that satisfies ZFC.

**The table from A(n) (README section 5).** I looked for circularity and found none.

- A mark can be the third mark of some triples and the second mark of others. Rows ending there are chosen first, so the algebra at that width is fixed when the next rows are prepared.
- The three cases for the other generators in section 5.1 are exhaustive.
- Each thinning has fewer than c classes, by inaccessibility of c, so one class keeps lengths cofinal in c.
- In section 5.2 the induction on terms covers a variable root as left factor with any right factor, itself included. The right factor matters only through its restriction to b, which lies in the fixed algebra G_b.
- The bound (10) is fixed before any length is chosen, so the choices at c are independent.
- The preorder test in section 5.3 and rule 2 for every realized level are correct. For n < 3 the cuts alone suffice.

**The table from I(n) (single-maps section 3.1).** I checked all four cases for a generator at a mark d. The case b < d < c is the delicate one. There the restricted child has its rank in the substructure X, because it is definable in the target rank from u(y), u(q) and d. When q = b, the parameter u(q) is c, which is in X by hypothesis. The induction for the second half of (5) uses only the first half at b, so it is not circular.

**From A(n) to a rank model of I(n) (single-maps section 3.2).** The value ℓ_d is chosen after the thinning that fixes the suprema below d, and h_d after the maps ending at d. The next families are then prepared with w = h_d. This matches what (3) and (4) require. The outer heights s_v give a rank that satisfies ZFC and contains all selected objects. The number of marks does not drop.

**Comparisons (README section 6; single-maps section 3.3).** The steps from B to B⁻, from B⁻ to B₀ and from B₀ to D hold. The proof that S-for-all-n reflects S uses one extra mark and works for nonstandard proof lengths. The strictness claims follow from the second incompleteness theorem under the stated consistency assumptions. The restriction argument in section 6.1 also shows that B⁻, and so the map in B, gives D in the universe itself. So D is weaker than B by direct implication as well as in reflection.

**Results outside the headline claim.** I also followed the adjacent-pair theorem (single-maps section 4), the two obstructions (section 5), the cost estimate in README section 7.1, and README section 8. I found no failing step. In single-maps section 4 the minimal choice of ν, the re-choice of j after T is fixed, and the transfer (9) to parameters above κ are all used correctly.

**Finite check.** With my own short script I rebuilt the Laver table of size 32 and deleted the label 1. The result is closed and left distributive, and its preorder is the one by valuation. For marks 0, 1, 2, 4 the rows 17, 13, 3, 2 witness the four triples. Row 17 passes rule 2 (so do 9 and 25). This tests the example only, not the theorem.

## Not checked

- **The tree algebra.** I took left distributivity, restriction, padding and local finiteness as given, as the assignment allowed. I read sections U1 and U2 of `results/f/full-domain-triples/reports/F-upper-bound-audit.md` for the definitions and did not referee them. The source behind them, `results/delayed-deletion/upper-bound-attempts/DD-generated-filters.md`, was not read.
- **C-endpoint-upper.md outside section 4.** The file was open in full, but only section 4 was checked. The claim does not depend on the rest. The definition of B₀ that the README uses is restated there.
- **From almost 2-huge to B.** This is in `results/f/exact-structural-reflection/F-almost-2-huge-upper.md`. I read it for the definition of B and did not referee it.
- **README section 7.2** (long extenders, ultrahuge cardinals) was read as a sketch and not verified. The README says that the main theorem does not use it, and that is right. The published definitions it cites were not looked up.
- **The comparison with LT** in README section 6.2 rests on Hu's Theorem A, which I did not look up.
- **The intermediate condition Frag_top** in README section 6.1 rests on `C-endpoint-referee.md`, which I did not read. No step of the claim uses it.
- **Single-maps section 6.2** was read for plausibility only.
- The PA translations were checked at the level of detail given. Nothing here was formalized.

## Findings

No errors. No gaps. Three minor points, none of which affects a step.

1. Place: README sections 6.1 and 8; single-maps, "Result".
   Problem: minor. The letter J has two meanings. In the README it is the one-column hypothesis of C-endpoint-upper.md. In single-maps.md it is the union of the axioms I(n). Section 6.1 also calls the first one "weaker", while section 8 says that no implication between it and D is known in either direction. A reader could take the two results to be about one theory.
   Repair: rename one of them, and say what "weaker" is measured against.
2. Place: single-maps section 3.1, proof of (5).
   Problem: minor. The rank bounds speak of "the raw code" and "raw subtrees", but the code is not fixed there. The audit describes trees through finite paths with node data. The single-maps proof reads as if a tree were the pair of its mask and the graph of its child rule. The identity must also be one fixed small symbol at all widths, or the first half of (5) would fail for it at width d. The audit does say this.
   Repair: one sentence fixing the code and the symbol for the identity. I checked that the bounds hold for both codings, since ℓ_d and h_d are limit ordinals.
3. Place: single-maps title and "Result"; the row for R(J) in `principles/f.md`.
   Problem: minor. "One map per triple" is accurate but incomplete as a summary. I(n) also asks for the cuts, the inequalities (3) and the substructures (4), chosen simultaneously. Single-maps section 2 says so. The short summaries do not.
   Repair: add "with simultaneous bounds at the marks" to the summaries.

## What the result depends on

- The tree algebra: `results/f/full-domain-triples/reports/F-upper-bound-audit.md`, sections U1 and U2. Status: draft.
- Absoluteness in possibly singular ranks: `results/f/columns-and-reflection/C-endpoint-upper.md`, section 4. Status: draft. Checked here.
- For the comparison with almost 2-huge only: `results/f/exact-structural-reflection/F-almost-2-huge-upper.md`. Status: draft.

It uses no lower bound for F, no forcing and no Lean result.

## Confidence

About 95 percent that the argument from D, S and J to F is correct, given the tree algebra. About 90 percent with the tree algebra included, since I only read that part. What would change my mind:

- a flaw in local finiteness, or in the claim that the restriction of a generated algebra is generated by the restricted generators;
- a legal tree whose restriction to b is not determined by the choices listed in README section 5.1;
- a prefix test for the root in C-endpoint section 4 that the definition in U1 demands and that I have overlooked.
