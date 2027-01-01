# Report: The two-copies lower bound for F as one proof in PA (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [two-copies-uniform-proof.md](../../results/f/full-domain-triples/two-copies-uniform-proof.md). The note was not yet committed when it was read. The branch stood at commit 0aad99505639, and the SHA-256 of the note began with 339a4540dd94. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate run that took no part in the note and did not see the report of reader b
other vendor: no. Writer and reader are the same model, so they can share blind spots.
claim: There is a primitive recursive g such that PA proves, as one sentence: for every code p of a ZF proof of a Σ⁰₁ sentence s and every w with Check_F(g(p),w), s is true. If s is "there is y with θ(y)", θ bounded and relational, a witness y exists below the number of levels of the table w. Here g(p) = H+1+(m+3)(2H+4), H = 2n+12, m = (n+4)(3n+7), and n is the size of the translated refutation. So PA + F proves uniform Σ⁰₁ reflection for ZF, and for Zermelo set theory.
verdict: holds with repairs named

I found no false lemma and no circular step in the proof of the main theorem. Two passages need a repair as written. One is a mismatch of definitions in the proof of Lemma 9.3, with a one-line repair. The other is in Remark 8.7, which the main theorem does not use.

## What was read

The whole note and the whole of [the check script](../../results/f/full-domain-triples/check-two-copies-uniform.py). Also the [page for F](../../principles/f.md), the definition pages for [PA](../../definitions/peano-arithmetic.md) and [ZF](../../definitions/zf-and-zfc.md), and sections 1 to 7 of [the two-copies draft](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md). Of the earlier reviews I read only the summary for part 1, after I had gone through the proof.

## Checked

**Definitions.** F(k) in §1 agrees with the two rules on the page for F. The row in rule 2 may depend on d in both places. PA and ZF are used in the sense of the definition pages.

**§1, tables.** I derived 1.1 and 1.2 again. Strict increase is proved before extensivity, and (d) uses only what comes before it. The case J(a) = s in 1.2 is right.

**§2, columns and frames.**

- Composition and transport of edges hold with the order of words as stated.
- Lemma 2.2: every application of rules 1 and 2 is to marks in increasing order. The count 2H+4 is right. All uses of strict increase are at visible levels, including i = 0 and i = H.
- Lemma 2.3: the count ℓ+3 of blocks is right. The edge O→T⁰ comes from one action on B→P(U⁰), and P(O)→T⁰ from two actions on B→U⁰. The last action L is needed, and it puts the cutoff above B_H and the word L▷P into 𝓜.

**§§3 to 5, numbers, tests, compression.**

- Lemma 3.1 uses a witness outside 𝓜 only on a chain that starts at the base. The transported witnesses are in 𝓜.
- Lemma 4.1 needs Q(w) above T_{r−1}. This holds because w > S_{r−1}.
- Lemma 5.2 is the centre of the argument. The image JQ(T^m_H) is visible also for m = 0. The values agree because Q fixes everything below T⁰₀. The two copies and every retained source lie below T⁰₀, so they stay visible, and Q does not move 𝔠 or 𝔡.
- Corollary 5.3 has the right quantifiers. The main theorem does not use openness.

**§6, labels.** The recursion is well founded: each filter asks only about the candidate, lower cells at the same time, and later times. The convention for slots with v = t agrees with (4.1). In 6.1 the filter (L2) is applied to JX with J▷L, and the ranges JL(c) and J(c) coincide because L fixes the cell.

**§7, signs.** I went through 7.2 case by case and computed the costs again: m+2 for both signs, m+3 for both rejections, and so 3d+1. In 7.4 the pair u need not be low-qualified.

**§8, records.** I checked every membership in 𝓜, every visibility and every time at which a label lives. The five places that the note lists as delicate:

1. In 8.5(a) the order is T⁰₀ < F₀ < C₀ < W(T⁰₀) < s. The value of JWu and the extension of J(u|_{C₀}) are compared at the same time JW(T⁰₀).
2. In 8.3(b) the stored pair keeps its cells under Q, because these lie below p_c ≤ a_c. So the enlarged range of L(c) does no harm.
3. In 9.5 only positions below r = 2e+8 are used, and r ≤ H.
4. In 5.2 past data move together with the chain, as said above.
5. In 8.6(a) the source is fixed before the pair u is named, so 5.2 applies to u.

The bits are defined from finished sets Λ, so 8.4 is not circular. Its proof is one descending induction on v for all sources at once. In 8.5(b) I is in 𝓜 although W fixes only the levels below a_c.

**§9, costs.**

- The rules are correct, with the costs in the table.
- In the descent of 9.4, C has rank at most 2e+9 and the chain has height H−1 ≥ 2e+11. The raised entry Z^k_{r+1} exists and lies below Z^{k+1}₀. The number n may be nonstandard, and the induction is on a bounded statement about one table.
- In 9.5, with I = Q▷P, one has I(𝔠) = Q(𝔡). The tuples y⃗ and Iy⃗ meet all premises of 𝒞 for the action Q. A second occurrence of 𝔡 would break this step, as the note says.
- I wrote a separate short program for the constants: 3e+1, g, N, K = 3g+8, all ranks and positions against H, the largest leaf cost, the bound m, and (11.1). It agrees for all n below 400.

**§10, interpretation.** I checked each claim about ε, well-founded labels and ~. I also checked each axiom of Z, Lemma 10.2, and collection. In 10.3 the formula ψ^{(t)} and the formula θ(t;s,q⃗) have only parameters below 𝔠 and contain neither constant, so (A5) applies both times.

**§11.** With Lemma 10.1 a witness in ω is ~ to a number of the structure, and this contradicts N_θ. Theorem 9.7 then gives y < s. Corollaries 11.2 and 11.3 follow.

**Logical form and base theory.** Everything is computed from w, H, the base column and the codes by primitive recursions. For a given w the statements "this condition has no realization of length m in w" are primitive recursive, because frames, labels and values in w are bounded. The induction on the nodes of π and the one on formulas in 7.2 are inductions on such statements. The formula code is a variable throughout. No instance of F other than F(g(p)) is used, and no infinite structure or truth predicate for it. PA is enough. I saw nothing that needs more than induction for Σ₁ formulas, but I did not check that claim of §13 separately.

**Script.** I read it and ran it. It took 0.6 seconds, reported no failure, and gave the numbers stated in §13: 29 tables with a total order of levels, 7 Laver tables, 20,000 formulas. It tests what §13 says and no more.

## Not checked

- Hu's preprint was not opened. The column "what changed" in §0 and remarks about what Hu does are taken on trust. The proof does not depend on them.
- The translation of proofs in Proposition 10.4 is described by templates. I checked that each template is uniform in the supplied formula. I did not write out the primitive recursive function. The same holds for standard facts that are used without proof: turning a Hilbert proof into a sequent refutation with cut, bringing a Σ⁰₁ sentence to the form of §11 inside PA, and the recursion for + and · on ω in Z.
- The claims of §12 about ZFC, Mahlo cardinals and finite subtleties. The note marks them as not proved there. This verdict does not cover them.
- The Lean package was not compared. Lean was not run.

## Findings

1. Place: §9, proof of Lemma 9.3, with the definition of 𝔅 before Lemma 9.2 and (A1).
   Problem: the proof says that N_θ and axioms about numbers have their matrix in 𝔅. But "x is a number" abbreviates "the cell of x is bottom". In 𝓛 this is ∃c(cell(x)=c ∧ c is bottom), since there is no term for the cell of a label. 𝔅 has no quantifier over cells. So the matrices of N_θ and of the clauses "for numbers x,y" are not in 𝔅, and Lemma 9.2 does not literally apply to them. The same holds where the proof of 9.4 says "otherwise 9.2 closes".
   Repair: read "x is a number" as the atom x =_N x, which is false unless x is a number. Or add the quantifier ∃c(cell(x)=c ∧ δ) to 𝔅. Its true case uses (∃−) with the actual cell of x, which is eligible because this is part of G_x. Its false case is (∃+). The costs in 9.2 stay as they are.

2. Place: §8, Remark 8.7, "Everything above holds with these changes" and "so this game gives the main theorem for Z".
   Problem: the first game needs p_c < a_c for every cell. The proof of (A2) in 9.3 uses a cell d with p_d = a_d = T¹₀, which that game does not contain. So one more change is needed for the claim about Z.
   Repair: in that game take p_d = T⁰₀ and A^d_i = T¹_i. All coordinates of c and c' lie below T⁰₀, and T⁰₀ < T¹₀. The cost stays 2. The main theorem is not touched, because it uses the second game, and Z is contained in ZF.

Minor points. No step fails because of them.

3. Place: §9, rule (∃−), "v a name in Γ, or 𝔠, 𝔡", and "It is complete for classical logic".
   Problem: if Γ has no name of the label sort, the rule has no label to put in, since 𝓛 has no constant for a label. Then the calculus alone does not refute D^− of "there is a label with φ or not φ".
   Repair: allow any name v. The last two sentences of the proof of 9.1 already show that this is correct, with the value 0 or **0**. Or cut with the axiom that a number exists.

4. Place: §9, proof of Lemma 9.6, case 2, "this D^+ closes by 9.2".
   Problem: the conjunction contains φ, which need not be in 𝔅.
   Repair: say "by (∧+) and 9.2 for the false range atom", as in the first case.

5. Place: Theorem 9.7.
   Problem: "size of π" is not defined. The bound needs that n is at least the number of nodes, every |χ| at a leaf, and every depth.
   Repair: define n as the number of symbols of π, with all formulas written out in the primitive connectives.

6. Place: whole note.
   Problem: some letters have several meanings. e is the identity of the table, a bound on depth, and the function e(n). g is a cost and the final function. O is the first of the two copies and also the start of a record source, and both occur together in 8.5 to 9.6. A, C, N and Q are also reused.
   Repair: rename at least the source columns in §8 and the cost g.

## What the result depends on

The main theorem uses only the statement of F. Lemma 2.2 and the method of two copies come from the two-copies draft, but they are proved again in the note. The claims of §12 depend on drafts: section 7 of [the two-copies draft](../../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), [the audit](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md), and [the finite subtleties draft](../../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md).
