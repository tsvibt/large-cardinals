# Report: F from weaker rank embeddings (the hypotheses D, S and J)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/variable-prefixes/README.md`, `results/f/variable-prefixes/single-maps.md` and section 4 of `results/f/columns-and-reflection/C-endpoint-upper.md` at commit f7fa3ba3827b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), one of two separate readers of this claim; the other reader's report was not seen
other vendor: yes
claim: ZFC + D proves F. Over PA, arithmetic reflection for the theory S proves F, and so does arithmetic reflection for the theory J, which asks for one elementary map per marked triple. D, S and J lie below the earlier hypothesis B, and so below an almost 2-huge cardinal, in the order given by reflection.
verdict: holds as written

Counts: 0 errors, 0 gaps, 4 minor points. The verdict assumes the tree algebra (see "What the result depends on"), as this reading was asked to do.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

No status line was changed by this reader. The job that asked for the report handles statuses.

## The claim as I understood it

F(n) asks for a finite left distributive table with n marked levels. Every marked triple a < b < c needs a row x with δ(x) = a, x(a) = b, x(b) = c. For each later mark d some such row must also send every realized level below c to a level below d.

- **D.** Three inaccessibles κ < λ < ν are fixed. For each f: κ → κ there is one ξ < λ such that for every t < λ there is an elementary j: V_r → V_s between full ZFC ranks, with λ < r < ν < s, critical point κ, j(κ) = λ, j(λ) = ν, j(f)(κ) = ξ and j(t) < r. The map may change with t. The value ξ may not.
- **P(a,b,c).** For every w < b there is one γ < c such that maps for (a,b,c) with u(w) = γ have source heights cofinal in c. A(n) says that there are n inaccessible marks, all of whose triples satisfy P, with target heights below the next mark. S (written S_{<ω} in the first file) is ZFC with one axiom A(n) for each numeral n.
- **I(n).** There are n inaccessible marks with two auxiliary ordinals ℓ_d < h_d below each mark d. Each triple has one map, with the bounds (3) and (4) of the second file. J is ZFC with one axiom I(n) for each numeral n.

The proof has four parts: D gives a rank model of "for all n, A(n)"; A(n) gives F(n); A(n) gives a rank model of I(n) for n ≥ 3; I(n) gives F(n). R(S) and R(J) then give F by instantiating uniform proofs at numerals.

## What was read

- In full: the principle page for F, both files in `results/f/variable-prefixes/`, and `results/f/exact-structural-reflection/F-almost-2-huge-upper.md` with attention to sections 2, 3, 4, 5 and 7.
- `C-endpoint-upper.md`: section 4 was checked. The definitions of J, B, B⁻ and B₀ in its sections 3 and 7 were read to fix the meaning of terms. Its theorem about C was not reviewed.
- `results/f/full-domain-triples/reports/F-upper-bound-audit.md`, parts U1 and U2: read for the exact statements of the tree facts, not refereed.
- `C-endpoint-referee.md`, sections 1 and 2: read for the definition of the intermediate hypothesis mentioned in section 6.1.

## Checked

### D gives many triples (README, sections 1 to 3)

1. **The two forms of D agree.** From the first form take t = g(ξ). For the converse, let g(ξ) be a failing t for each ξ. The value j(f)(κ) lies below λ because j(f) maps λ to λ.
2. **Failure bounds.** The negation of P(p,κ,λ) inside V_ν gives one bad w, then a bound on source heights for each γ < λ. The supremum over p < κ stays below λ. So every map v for (p,κ,λ) has source height below g(v(f(p))). The quantifiers match (2).
3. **Order of choices.** ξ depends on f only, so t₀ > g(ξ) can be chosen before j. The ordinals in (4) come out in the stated order: t₀ > κ gives R₀ > λ, and R₀ > λ gives D₀ > ν. V_{R_i} ≺ V_ν follows by applying j to V_{t_i} ≺ V_λ, which is a statement about elements of V_r.
4. **Display (5).** The transferred bound is applied inside V_{D₁} to p = κ and the map H. H is a map for (κ,λ,ν) with source height R₀ < ν, and its graph lies in V_{D₁} since D₀ < D₁. U and H are both restrictions of the same j, so U(g)(H(ξ)) = j(g(ξ)) < j(t₀) = R₀. This contradicts the bound. The assertion moved by U holds in V_{R₁} because all its parameters are there and V_{R₁} ≺ V_ν. There is no hidden assumption that U lies in its own target.
5. **The measure and the set Y.** P is absolute upward between full ZFC ranks, which is what B_a and C_ab need. I recomputed U(B_a) and U(C_ab) with their parameters. The diagonal intersection then gives all triples. V_κ ≺ V_{R₁} holds because V_κ ≺ V_λ ≺ V_ν and V_{R₁} ≺ V_ν.
6. **Next-mark bounds.** Collection in V_κ bounds the witnesses for each finished triple, and Y is unbounded. The natural numbers of V_κ are the real ones of the ambient universe, so V_κ satisfies "for all n, A(n)".

### A(n) gives F(n) (README, sections 4 and 5)

7. **The row from a map.** I checked legality at every prefix v: the mask has length below v when v > a, the orbit crosses, the product equation and the exact intersection hold, and R_v u(y) = R_v u(R_{q_v} y) because v ≤ u(q_v). Values of v strictly between image points, v = a, v = b and v = c were taken separately. Singular r and s do no harm. The smaller algebras are computed by a recursion inside a full ZFC rank, which has every subset of each of its sets. This is the content of section 4 of `C-endpoint-upper.md`, and it is correct.
8. **Equation (9).** At width c the first omitted image point is u(b) = c, so the length is exactly b and the product is u(R_b y), as an equality of trees.
9. **Preparation at the second mark.** At mark b, each other generator has a fixed restriction to b. The three cases in 5.1 are exhaustive, including rows that end at b and were chosen a moment earlier. G_b is finite and lies in V_w for some w < b, so the images of its members lie in the fixed V_γ with γ < c. Fewer than c classes arise, so one class keeps cofinal lengths.
10. **The claim in 5.2.** I ran the induction on terms with every combination of left and right factor: identity, member of T, variable root. A variable root on the left needs only R_b y ∈ G_b, which holds for every y in R_c[G], also when y is itself a variable root. T is fixed before any row ending at c is chosen, so there is no circle. Each tree at width c has fewer than c descendants, so the first moves in (10) are bounded below c.
11. **Reading off the table.** L_x³(y) = e exactly when δ(x) ≤ δ(y), for x = e as well. The cuts make each mark a realized level. Triples ending at the last mark need no bound, as F asks.

### One map per triple (second file, sections 2 and 3)

12. **Display (5) of that file.** I checked the four cases for a generator restricted to d.
    - For b < d < c the needed width u(q) lies in X also when q = b, where it is c. Restriction is definable in V_{s_u}, so ranks of children lie in X ∩ d. The ranks of inputs are at most b < ℓ_d.
    - For d = c the ranks of children lie in u''b, which (3) bounds below h_c.
    - For d ≤ b and c < d the codes have rank below ℓ_d.
    - The proof puts G_b in V_{h_b} before it uses u(h_b) < ℓ_c. That order is right.
13. **Extraction from A(n).** At each mark the steps use only data fixed earlier. The first step for d thins families prepared at earlier marks. The value w = h_d is chosen before the families with middle mark d are taken. All bounds used for ℓ_d are below d by A(n), by regularity, or because γ < c. The outer heights s_v give a ZFC rank that contains every selected map, its graph and its substructures. So the model has the same number of marks.
14. **J.** A(n) implies I(n) uniformly in n, so each J proof becomes an S proof. The text is right that this does not show the arrow from R(S) to R(J) to be strict, and it says so.

### Comparison over PA and the remaining sections

15. **B gives B⁻, B₀ and D** (README, 6.1). Each step gives a full rank model. In the step from B₀ to D, ξ = u(f)(κ) serves all t, since all maps are restrictions of one u, and sources r with u(t) < r < θ exist because θ is the supremum of u''λ.
16. **Proof translations and strictness** (README, 6.2). The reflection argument for S uses one instance A(N+1) for a possibly nonstandard bound N, inside the theory that has the single sentence "for all n, A(n)". No uniformity is assumed where it is missing. Strictness follows from Gödel's second theorem under the stated consistency assumptions.
17. **Section 8 of the README.** A(3) gives D⁻ by taking z = γ. A(4) gives a rank model of D⁻.
18. **The separate theorem for consecutive first two marks** (second file, section 4). It is not needed for the claim, but I read it all. The fixed T, the bound s_k ≤ D₀ from minimality of ν, the image of a family under k taken as a set, and the universal transfer in (9) all hold. In the last one the statement has κ and λ as its parameters and quantifies over p in V_κ, so after applying U it covers all p in V_λ.
19. **Section 5 of the second file.** Both obstructions are correctly derived. They concern particular constructions, as the text says.

### Small computations of my own

- I wrote a program that builds all legal trees of widths 1 to 4 from the definition in the almost 2-huge note. It finds 2, 4, 8 and 16 labels. In all of them x*e = e, both identities in (7) and the homomorphism property of restriction hold, and left distributivity holds for every triple. This is a small test of the assumed algebra, not a proof.
- In the size-32 Laver table without the label 1, closure, left distributivity and the preorder test hold. Rows 17, 13, 3, 2 have the stated trajectories. Row 17 sends levels 0 and 1 to 1 and 2.

## Not checked

- The general proofs in the tree algebra (legality recursion, padding, local finiteness) were assumed.
- Hu's Theorem A, used only for the comparison with the Laver period principle. I did not look it up.
- The definition of C^(n)-ultrahuge cardinals in Tsaprounis's paper. I followed the argument in section 7.2 of the README and saw no wrong step, but did not compare the definition with the source. Nothing in the claim uses it.
- The priority and literature remarks.
- That an almost 2-huge cardinal gives a rank model of B. That step belongs to the earlier claim.

## Findings

All four are minor.

1. Place: README, sections 6.1 and 8, against `single-maps.md`, display (2).
   Problem: the letter J has two meanings. In the README it is the hypothesis for the one-column principle C, from `C-endpoint-upper.md`. In the second file it is the union of the axioms I(n). "R(J)" on the principle page means the second. A reader who combines the files could take R(T_J) ⇒ C for a statement about the same J.
   Repair: rename one of them, or add a sentence to each file.
2. Place: `single-maps.md`, section 3.1, the four cases under (5) and "Proper products are raw subtrees".
   Problem: the proof uses ranks of raw codes, but the coding of a tree as a set is not fixed here. It needs three facts: a subtree has rank at most that of the tree; a root code has rank at most a finite amount above its mask entries, inputs and children; the identity tag has small rank. They hold for the nested code (mask, graph of the child rule), and also for path codes.
   Repair: state the code and these facts once.
3. Place: README, Theorem 2, and `single-maps.md`, section 3.1.
   Problem: the statements are for all n, while the text speaks as if there were a triple. For n ≤ 2 there is no triple, and the algebra generated by e and the cuts already works.
   Repair: one sentence.
4. Place: README, section 5.1, "one class still has lengths cofinal in c".
   Problem: the families in (2) have cofinal source heights r, while the class is described by mask lengths l. The passage is immediate, since every l with b < l < r is allowed and the data that are thinned do not depend on l. It is not said.
   Repair: one sentence.

## What the result depends on

- The tree algebra in `results/f/exact-structural-reflection/F-almost-2-huge-upper.md`, section 3, and `results/f/full-domain-triples/reports/F-upper-bound-audit.md`, parts U1 and U2. Status: draft.
- `results/f/columns-and-reflection/C-endpoint-upper.md`, section 4, for ranks of singular height. Status: draft. The section was checked here.
- For the place of D below an almost 2-huge cardinal only: section 7 of the first file above. Status: draft.

## Confidence

About 95 percent that the claim follows from the tree algebra as stated. The steps I would most like a further reader to repeat are display (5) of the README, the induction on terms in its section 5.2, and the case b < d < c in section 3.1 of the second file. The verdict would change if one of the assumed tree facts failed, above all local finiteness, or the rule that restriction to a shorter width is a homomorphism on whole trees.
