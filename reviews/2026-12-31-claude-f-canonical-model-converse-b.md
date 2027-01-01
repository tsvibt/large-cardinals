# Report: F and the canonical model, and the failure of the converse

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/canonical-model/README.md` and `results/f/canonical-model-converse/README.md` at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: Assume the outside manuscript "A canonical model of set theory" and the project's earlier interpretation of F. (1) PA + F proves reflection for ZFC with a proper class of extendible cardinals and a transitive set model of Z_can. (2) For the theory T extracted from F, and if S is consistent, PA + R(T) does not prove F. (3) One further extension of one map would give F.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 5. The verdict is conditional on the inputs listed under "Not checked". Two of them matter most: an unrefereed manuscript dated 27 December 2026, and the project's own lower-bound drafts, one of which has open repairs.

In this report [G] is `canonical-model/README.md`, [Conv] is `canonical-model-converse/README.md`, and [CM] is the outside manuscript.

## The claim in my own words

R(T) is the arithmetic sentence "every Σ⁰₁ sentence proved by T is true". N is the inner model of [CM], built from canonical sets of ordinals and club filters. Z_can is ZF with determinacy for games on reals, supercompactness of ω₁, and unboundedly many pairs r < a of rank-inaccessibles with a fine normal r-complete ultrafilter on the subsets of a of order type r.

1. The earlier drafts turn F into a ZFC model M with ranks M_a ≺ M_b ≺ M_μ ≺ M and many maps J between families B_a and B_b. [G] shows that N at rank a+1 lies inside B_a, and likewise at b. So J acts on all of N at rank a+1, its graph lies in N, and it yields the measure. Then N at rank a is the set model wanted.
2. [Conv] adds to ZFC a sentence that lists much of what M knows about these maps. This is T. S is T plus "some inaccessible γ has V_γ ⊨ T". M satisfies S, so PA + F proves R(S). S proves R(T). If PA + R(T) proved F, then S would prove F, hence R(S), hence Con(S). Gödel's second theorem forbids this when S is consistent.
3. If one of the maps h_r extends to an elementary u on the rank α of the larger canonical model, with u(a) = b, then arrays of rows with any finite number of marks exist. A finite algebra for F can be extracted from them.

## Checked

I went through both files line by line.

**[G] §2, capture.** I checked that the two unions D₀ and D₁ are equal, including the ranks of the names. I checked that the Galvin-Hajnal rank in a union is the stable rank of the stages, that truncation at η is harmless, and that failed and passed tests of canonicity both persist. Theorem 2.24 of [CM] is used for countably closed forcings of size below μ, over stages where μ is still supercompact. That is within its hypotheses. Only copy 0 needs the lower master condition, and the argument uses nothing more of copy 1. The last step, that a set of old elements lying in both single extensions is in the shared prefix extension, is the usual argument and does not use choice.

**[G] §3, approximation.** I compared the local proof with Theorems 3.3, 3.6 and 3.7 of [CM]. The generic ultrapower at ν has representatives in V_χ because χ is inaccessible above ν. The set k''N_α is small in the target because α < χ < k(δ) and because the restriction of k was first shown to lie in N[χ']. The choice of η before χ is consistent.

**[G] §4.** I checked (5) in both directions. It uses that M_{s(t)} satisfies ZFC with a proper class of extendibles, which follows from M_t ≺ M_{s(t)}. I checked that the coded set C has rank at most a, that its fibers move correctly, and that fineness, completeness and normality of U only test sets of rank at most a+1. The reflection from N to N_a keeps r fixed and varies a first, then r. This order is right.

**[G] §5.** I checked the argument that no large family is well-orderable, with and without small forcing. The claims above do not depend on it, except for the test by the ω-club filter.

**[Conv] §2.** I checked that Q holds at the original pair. A club D in a has rank below b, so it can be coded, and its preimage is a club in r fixed point by point. I checked the three reflections behind (3) in order: first b, then a, then r. Each uses only parameters inside the rank reflected to. M_μ satisfies T because M_μ ≺ M and μ is inaccessible in M. The incompleteness argument and its iteration through R(T_n) are correct. The base theories do not change silently: PA + F proves R(S), and S extends both PA and T.

**[Conv] §3.** I checked both inclusions in (6). The second uses a surjection from a small rank and the agreement of X and Y below a.

**[Conv] §4.** The coded relation lies in N at rank b+1. So each set of z belonging to a fixed pair (r, m) is measured by the ω-club filter. There are fewer than b pairs, so one club works for all. C lies in N although the club may not. The statement pulled back along J is about the ambient universe, where J preserves truth. Statement (8) then follows for every z in C, by maps that need not be the original ones.

**[Conv] §5.** I checked:

- the prefix, crossing, intersection and product tests for the top row, with the boundary widths r, a, z and b, and the equality of whole trees in (13);
- that the three lines of the table together with (r, a, b) cover every new triple, and that f fixes p and q while g fixes p and r;
- equation (14) for both maps, and the support condition at every earlier mark;
- the step back through (7), where n, r and m are parameters and a is the endpoint;
- the base case n = 2, which has no triples;
- that every generator restricted to width c is supported below m_c, for rows ending before, at and after c, and for cuts. This gives (15), and the interval test follows for all realized levels;
- the identification of the preorder, including the case of the identity.

**Small case by script.** In the table of size 32 without the label 1, the operation is left distributive, the preorder is the order of the valuations, and rows 17, 13, 3, 2 witness the four triples. Row 17 sends every level below 2 to level at most 2, so it passes the second rule.

**Citations looked up.** I read the frozen copy of [CM] that [G] links to, all 20 pages. Definitions 2.1 and 2.2, Theorems 2.3, 2.7, 2.8, 2.13, 2.15, 2.24, 2.27, 2.31, 3.3, 3.6 and 3.7, Corollaries 2.9, 2.11 and 2.14, and Propositions 2.4, 2.28, 3.1, 3.2 and 3.12 say what the two files use them for. Its standing assumption is ZFC with a proper class of supercompact cardinals. That holds wherever the theorems are applied.

## Not checked

- The proofs in [CM]. I read them and did not verify them. The manuscript says that AI was used significantly, and it is not published in a journal.
- The construction of M, the maps J with (1), and the proof translation into PA. I read `columns-and-reflection/F-full-rank.md` and `F-truth-above-the-image.md`, and §§3, 4 and 6 of `F-coverage-and-endpoint.md`, to see that they state what is used. I did not referee them.
- Relied on without reading: `exact-structural-reflection/F-super-A2.md`, `exact-structural-reflection/F-bounded-embedding.md`, `full-domain-triples/drafts/F-two-copies-Mahlo.md`, `full-domain-triples/reports/F-lower-bound-audit.md`, and Hu's preprint.
- The tree algebras. I read §U1 of the upper referee report and §§3 to 5 of `F-almost-2-huge-upper.md`. I used the facts stated there.
- I did not read the other report on this claim.

## Findings

1. Place: [Conv] §5, first paragraph (the abstract condition).
   Problem: minor. Two hypotheses are missing from the list. The proof needs a < θ. It also needs α to be rank-inaccessible in Y, or at least that the algebra of width z+1 lies in Y_α. §5.3 applies u to that algebra, and z+ω < α alone does not ensure this.
   Repair: add both. They hold in §4, where θ = s(a) and α is inaccessible in M.

2. Place: [Conv] §2.2, equation (5), against the wording of the claim.
   Problem: minor. (5) is stated for the strong theory T. The theory in conclusion (A) of [G] is a different and simpler one. The text covers it only through the remark on weakenings "whose proof translation into T is verified in S". It does not say so.
   Repair: one sentence. Let T_A be the theory in (A). M_μ is a model of T_A, since N_a is in M_μ. So the argument works with S_A = T_A + "some inaccessible γ has V_γ ⊨ T_A".

3. Place: [Conv] §2.2, equation (4), and [G] §4, "Arithmetic bookkeeping".
   Problem: minor here, because both files say it openly. (4) is not a consequence of (A). It needs the earlier proof translation to be run again with a new final conclusion. A short statement of that translation as one lemma ("if the final model satisfies a fixed sentence σ, then PA + F proves R(ZFC + σ)") does not appear in the two files.
   Repair: state the lemma once and cite it in both places.

4. Place: [G] §2.2, the claim that each canonical function is below η on a club or outside η on a club, "by canonicity of the ordinal η".
   Problem: minor. The reason is not cited. It is Theorem 2.3 (1) and (2) of [CM], applied to η as a set of ordinals.
   Repair: cite it.

5. Place: [Conv] §4, the paragraph "A single test height".
   Problem: minor. The order of choices is easy to misread. C and z are chosen first, then r, then ρ and m. The point m depends on r and ρ, while z does not.
   Repair: say so. The proof uses the right order.

## What the result depends on

- The outside manuscript [CM], not verified.
- `results/f/columns-and-reflection/F-truth-above-the-image.md`, `F-full-rank.md` and `F-coverage-and-endpoint.md`: draft.
- `results/f/exact-structural-reflection/F-super-A2.md`: draft.
- The first interpretation of F (`F-two-copies-Mahlo.md`, §§1 to 4): draft. Its [summary](2026-12-31-claude-f-lower-two-copies-columns-summary.md) asks for repairs.
- The tree algebras in `full-domain-triples/reports/F-upper-bound-audit.md`, §U1: checked by a second reader. Only part 3 uses them.
- Hu's preprint on Laver tables, not verified.

Part 3, in its abstract form in §5, depends on none of the lower-bound drafts and not on [CM].

## Confidence

About 88 percent that the two files prove what they claim from their stated inputs. About 95 percent for the abstract condition in [Conv] §5 with finding 1 repaired. I give no number for the inputs.

What would change the verdict: an error in Theorem 2.24 or 2.27 of [CM], or a failure of countable closure of the later part of the iteration, would break capture and with it parts 1 and 2. A failure of the proof translation into PA would break (A) and (4). The argument that S proves R(T) would survive, and part 3 would not be touched.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.
