# Report: F implies reflection for T_*, rank embeddings that preserve truth in higher ranks

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/columns-and-reflection/F-truth-above-the-image.md` and `results/f/columns-and-reflection/F-coverage-and-endpoint.md`, both as they stand at commit 6b0b1e7fca9e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), reader "a" of two. No contact with the other reader. No earlier report in `reviews/` was opened. The review notes on the principle page, which summarize reports on other bounds, were seen.
other vendor: yes
claim: PA + F proves uniform arithmetic Σ⁰₁ reflection for T_*, hence for T_s, given the earlier lower-bound chain for F. In ZFC, T_s, T_i, T_ω^rank, T_1^rank, T_deep each prove reflection for the next. A huge cardinal gives reflection for T_1^rank, and an almost 2-huge cardinal (or a pair for unrestricted Π₂ exact structural reflection) gives it for T_s.
verdict: **holds as written**, assuming the earlier chain listed under "Not checked"

Short names: **[T]** is `F-truth-above-the-image.md`, **[K]** is `F-coverage-and-endpoint.md`, **[R]** is `F-full-rank.md`, **[D]** is `F-super-A2.md`, **[B]** is `F-bounded-embedding.md`, **[Hu]** is the preprint cited by all of them.

## The claim as I understood it

For inaccessible t let s(t) be the least inaccessible d > t with V_t ≺ V_d. Write P_s(a,b) for this: a < b are inaccessible, and every x in V_b lies in the range of some elementary h : V_a → V_b that sends its critical point to a. In addition, V_{s(a)} satisfies φ(a, z) exactly when V_{s(b)} satisfies φ(b, h(z)), for all formulas φ and all finite tuples z from V_a. The map h may depend on x.

T_s is ZFC plus: for unboundedly many a there are unboundedly many b with P_s(a,b) and Φ(a,b). Here Φ(a,b) says that one fixed graph is elementary from V_b into V_d for arbitrarily high extendible d, with critical point a sent to b.

T_* asks for more. At each pair there are two families B_a, B_b of subsets of V_a, V_b, of sizes a and b, with closure conditions, chosen before x. The maps act on the families, hit any chosen member of B_b, and preserve truth in the same higher ranks with the families as extra parameters.

The claim is not that F proves these theories, or that they are consistent. It is that PA + F proves every Σ⁰₁ consequence of T_* to be true. The upper comparisons are about T_s and its weaker relatives, not about F.

## Checked

I went through every step of [T] §§1–6 and [K] §§1–5, and read [K] §6. The main points, with what I did at each:

1. **Two heights at once, [K] (1) and [T] (2).** I followed this back to the comparison in [R] §3. All coordinates of the image cell lie below the weakened threshold ℓ, so a high witness fixes both distinguished cells. That is why both heights may move together, and why a label exactly at the image cell may be used.
2. **Endpoint graph, [K] §3.** I checked each listed change against [R] §3 and [B] §§2–4: late pairing, comparison, the finite search, complementarity and the record. The record cell must lie strictly above the last cell, and the text asks for this. Labels at the cell represent exactly the subsets of V_λ. Coding a finite list of subsets by one tagged subset gives elementarity on V_{λ+1} for all internal codes.
3. **Recursion of coverage, [K] §2.** The premise C_β(κ,λ) is used at the upper pair with the graph u itself as witness. The graph is quantified and never named. The ceiling δ ≤ a is right.
4. **The low parameter, [T] §2.2.** The minimum lemma of [D] §2 on the upper pair gives an attainer y₀ in V_μ. Existence passes down to κ because the formula uses only one of the two heights. Dominance by y_* passes up with y_* fixed, and is then applied to y₀. Since y_* itself belongs to the large family, it attains the same minimum. So the interval I is defined from a flag and at most one member of V_κ, and it contains θ'.
5. **Stopping ranks, [T] §2.3.** λ' is a witness for all three b, so ρ_b ≤ λ'. For any smaller candidate, nonfailure at all t < θ' gives full dependent choice over C. The agreement lemma [D] §3.1 then applies with C as the larger universe. This does not assume in advance that the candidate's stages are the real ones. Equation (3) is an application of the translation to an inclusion. The value s(b) is then found at or below ρ_b, and the endpoint case is handled correctly.
6. **The forcing table, [T] §§3.1–3.2.** The table is one formula of the surrounding interpretation in b, y_* and the flag, so (2) applies to it. The rank V_η exists below or at θ' because C is a ZF rank containing the data. No map on the longer forcing is used. On reflecting to (κ,λ), the two tables are actual sets, so dropping the ambient quantifier is legitimate.
7. **Homogeneity before the master, [T] §3.3 and [D] §8.1.** I rechecked the coordinate-by-coordinate symmetry: the involution that swaps two values at common inputs, invariance of the collapse, both limit cases, and the absence of choice. The sentence decided has only prefix names and ground parameters. The restriction p of a deciding condition therefore forces the same sign in the unrestricted forcing. The captured map sends p into G_λ, and the table gives the sign at λ. The order of steps is the right one.
8. **From codes to a map.** Equality of values makes H a function. It extends the lift on the open rank, hits the requested value, and has its graph in M. This gives P_s(κ,λ) in M.
9. **The families, [T] §4.** Size t, closure under short coded sequences, closure under definability over V_{s(t)}, and the well-order of V_t all check. I compared the use of columns with the definition of the collapse in [Hu] §15.1: column i takes values in V_{i+1} and injects V_i, as the text needs. The two final reflections use only M_κ ≺ M_λ ≺ M.
10. **Strictness, [T] §5 and [K] §5.** I redid the rank-model lemma, including the identity f₁∘g = f₀∘(f₁|V_r) and the proof that the critical point of g goes to r. The bounds i(a) < b and i(t) < s(t) are right. The coded recursion table does fit in V_{t+1}. The second-incompleteness step is correct and is stated with its consistency assumption.
11. **Huge and almost 2-huge, [T] §§6.1–6.2.** Rank agreement, inaccessibility of the targets, membership of the graph in U, and J(s(λ)) = s(μ) computed in U are all right. Each reflection is pointwise, for one input J(x) at a time.
12. **Exact structural reflection, [T] §6.3.** I looked up Definition 1.6 and Theorem 1.7 in the corrected paper of Bagaria and Lücke. They are quoted correctly. Upward correctness for Π₂ gives the downward passage of true Σ₂ statements that the argument uses. Testing both signs avoids assuming that the small set K computes the higher ranks correctly.

**Small script of my own.** In the classical table of size 32 with label 1 deleted, left distributivity and the preorder condition hold. Rows 17, 13, 3, 2 witness the four triples, and row 17 passes the interval test. Rows 5 and 21 have the same level action but differ on label 5, as [B] §2 says.

## Not checked

The verdict assumes these. All are drafts in this repository, or outside work.

- **The signed interpretation, records and PA soundness.** I read [B] §§2–5 and §§9–10, and parts of the two-copies draft (§§2, 3, 6B, 6C, 7A) and of the lower referee report (L4 and the section on proof codes). I read them for how they are used here, not as a full audit.
- **The finite construction in [R] §§1–2.** Read, and the displayed levels followed. No machine search was made for its configuration.
- **The collapse iteration.** I read [Hu] §§15.1–16.5, [D] §§2–5, 8.1 and 10.3, [R] §§5–6 and [B] §8.1. I took on trust the supply of successor stages in [Hu] Lemma 15.1, as changed in [B] §8.1, and the closure of tails.
- **Not read:** [B] §§6 and 8.2 and most of §§7 and 8.3, the almost huge notes used inside [D], `F-uniform-reflection.md`, and the outside article of Tsaprounis.
- The one arrow in [K] §5 from a huge cardinal to Π₁ exact structural reflection is cited there to Corollary 8.5 of Bagaria and Lücke. I did not read that proof.
- The remarks on hugeness and on missing predicates ([T] end of §4, [K] §6) explain limits. The claim does not use them, and I checked them only lightly.

## Findings

No error and no gap within the two files, under the assumptions above. Five minor points:

1. Place: [T] §4, the last display, "PA + F ⊢ R(T_*) ⟹ R(T_s)".
   Problem (minor): read literally, this says only that PA + F proves an implication. The intended claim is that PA + F proves R(T_*), and that R(T_*) implies R(T_s).
   Repair: write two statements. The topic page `results/f/columns-and-reflection/README.md` has the same display.
2. Place: [T] §2.1, the sentence replacing g(t) by the least rank-inaccessible above t + ω.
   Problem (minor): that g(t) < θ' for every t < θ' is taken from [D] §10.3, which only names the ingredients in one sentence, for a slightly different setting. The step matters, because §2.3 needs the ranks V_{g(t)} to be cofinal in C.
   Repair: add the argument. For t < μ, the ordinal μ is a rank-inaccessible above t + ω inside V_{λ'}, so V_μ sees unboundedly many such ordinals. This passes up to C. The extra ordinary pair supplies g(θ').
3. Place: [T] §5, rank-model criterion, and the lemma in [K] §5.
   Problem (minor): Φ(c,r) and the property at (c,r) require c and r to be inaccessible, and this is not said for r.
   Repair: one line. f₁ sends r to a, and a cofinal map from a lower rank to r would go to a cofinal map to a with the same values.
4. Place: [K] §3, "Endpoint graph".
   Problem (minor): the proof is a list of changes to texts in two other files, so it cannot be checked alone. I made the changes in place and found that each works. Two facts should be said outright. Every label y at the last cell is eligible at the present column through the edge D' → T. The enlarged first range is still strictly below the recording cell.
   Repair: state the changed comparison and the changed record as two lemmas.
5. Place: [T] §6.3, "Both are inaccessible".
   Problem (minor): the cited paper remarks this for degree 1, and here the degree is 2.
   Repair: say that Π₂ upward correctness includes Π₁ upward correctness, so degree 2 implies degree 1.

## What the result depends on

- [R] §§1–6, [D] §§2–3, 8.1, 10.3, [B] §§2–5, 8–10: draft.
- The two-copies draft and the lower referee report: draft, with the audit as an AI report on paper.
- [Hu] §§5–9 and 15–16: an outside preprint. Bagaria and Lücke, corrected version: published work.

An error in any of the first three would remove the implication from F. It would not touch [T] §§5–6 or [K] §5, which are ordinary ZFC arguments.

## Confidence

About 85 percent that the steps in these two files are right given the imports, and about 95 percent for the ZFC comparisons in [T] §§5–6 and [K] §5. I give no number for the whole chain from F, because I did not audit it.

What would change the verdict: a failure of (2) for labels exactly at the image cell; a hidden dependence of the stopping-rank formula on a parameter above κ; a flaw in the prefix symmetry at direct or inverse limits; or a fault in the successor-stage lemma for the iteration, which I took on trust.

This report changes no status.
