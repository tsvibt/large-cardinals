# Report: a full rank embedding from F, and reflection for T-plus

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-full-rank.md](../results/f/columns-and-reflection/F-full-rank.md) and the sections of [F-super-A2.md](../results/f/exact-structural-reflection/F-super-A2.md) that it imports, at commit d6163e714dbb. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not talk to the other reader
other vendor: yes
claim: Assuming the earlier lower-bound chain for F, PA + F proves uniform arithmetic Σ⁰₁ reflection for T⁺ (formula (14)), and on the way for E_full (formula (1)).
verdict: holds as written

The verdict is relative to the imports listed under "Not checked" and "What the result depends on". Most of them are drafts. It is not a verdict on the whole chain from F.

## The claim as I understood it

**F.** For every k there is a finite left-distributive table with left identity and right zero e. Triple application of a row gives a total preorder of levels, and k levels below the top are marked. Every marked a < b < c has a row that starts at a and sends a to b and b to c. For a further mark d > c, some such row sends every level below c below d.

**E_full.** ZFC, and there are inaccessibles λ < μ with a nontrivial elementary u from V_λ to V_μ such that u(crit u) = λ.

**T⁺.** ZFC and one sentence: above every ordinal there is an inaccessible p that has unboundedly many good partners q. Here q is good for p if p < q, q is inaccessible, and one fixed graph f is an elementary map from V_q to V_d with critical point p and f(p) = q, for unboundedly many extendible d.

**The implication.** PA proves: if F holds, then every halting assertion proved in T⁺ is true. The method is an interpretation built from tables. It contains a ZF structure N with a full rank embedding u and a second, aligned embedding j′ above it. A set forcing over N then gives a model of T⁺ with the same arithmetic.

## Checked

Every line of F-full-rank.md, §§1 to 6.1, and F-super-A2.md, §§1 to 4.1 and the first paragraph of §10.3. By hand:

- **§1, both calculations.** I recomputed the start, the images and the visibility of each transported row. This includes U₀ = u, U₁ = M₁, the bounds Xx < Dc and X²x < Dd in (3), and all positions of the list (s, L₀, …, L_H) in (4).
- **§2, the crossing.** The input conditions for the second calculation hold. Transport by D gives (5). Dropping the first coordinate shifts position i+1 to position i, as claimed. The separate witness at position one really fixes everything below U₀: it uses the exact value U₁ = M₁ and the inequality Dk < Dm. The bound (7), the two arrows in (8), the order of the three cells, and the alignment of the next pair at the cell 𝔟 all follow. The count 3H+11 is right.
- **§3, the comparison.** This is the new step that carries most risk. The high witness Q fixes only levels below ℓ, so it need not act by extension at O₀. The text does not assume that it does.
  - Q fixes both source cells and all source input cells. Hence I𝔠 = Q𝔡 and I𝔡 = Q𝔟 follow from IQ = QP.
  - In (9) both comparisons point to the common upper label Im. That label is fully qualified at T because the position-one witness extends it and because it has the same cell as x. It then passes along the true edge QD′ → QT.
  - For old arguments, Q▷Q₁ fixes below T₀ and has the two images needed for low qualification.
  - The prohibition is applied at the permitted image Q only. No complementarity is used at an arbitrary prefix.
- **§3, late pairing and the list of substitutions.** I compared the list with §§2 to 4 of the bounded-embedding draft. The fixation proof for the stored functions uses only that both times are past. The complementarity proof compares two images of one representative, which are two pairings with the same left side. The record argument uses later true edges. I looked for another use of fixation at O₀ in those sections and found none. Numbers, as bottom labels, are also covered by late pairing.
- **§4.** The satisfaction test at the second cell moves from 𝔡 to 𝔟, which §3 permits. It gives elementarity of the full map from V_λ to V_μ for all internal codes. Critical point, inaccessibility of κ, λ, μ, and V_κ ≺ V_λ ≺ V_μ follow. The next pair gives the inaccessible above θ′+ω.
- **F-super-A2 §§2 to 4.1.** The least failure index is reached at an old parameter y₀, and it cannot be θ, since its cofinality would have to be both κ and λ. With g(t) the least rank-inaccessible above t+ω, as in §10.3, the two bounds on g hold. The dependent choice assertion (3), the agreement of least choices, the master condition and the lift (5) follow.
- **§5.** The prefix of u(q) at λ is q↾κ. I checked both hypotheses of Hu's Lemma 16.1 against its text, including the support bound at the direct limit μ itself. The lower master has empty prefix at λ and lies below λ′, so both masters fit in one condition. The forcing translation is used only at the regular endpoints λ and μ. The graph of U has rank below μ.
- **§6.** I checked each of the five reflections and its parameters. The same graph U serves for unboundedly many d because U, κ, λ and γ all lie in M_μ. The comparisons T⁺ ⊢ R(E_full) and E_full ⊢ R(D_ω) hold.
- **§6.1.** The range statement and its density argument hold, including the preimage condition q₀ and the smaller critical point p₀.
- **The named consequence.** I read Lemma 8.1 in the corrected Bagaria and Lücke text. Its hypotheses are those of the map f: V_q → V_d. I also went through its tower-of-measures argument. It gives p almost huge with target q.

Looked up in the source: [Hu](https://hexagonmath.org/pdf/2612.03816v1), Lemmas 5.4, 6.1, 15.1, 16.1, 16.2 and §16.4, with their proofs; [Bagaria and Lücke](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf), Lemma 8.1. Hu's text is a preprint.

**Small computation, no evidence gained.** I searched the classical Laver tables of sizes 256 and 1024 for an instance of the first calculation with H = 1. Neither search, which tried at most six rows per trajectory, found one. So the finite part rests on the hand check alone.

## Not checked

- The base interpretation as a whole. I read the two-copies draft and its audit for the facts used here, but I did not re-prove the enumeration of labels, the arithmetic of the bottom sort, or the treatment of proof codes inside PA.
- The bounded-embedding draft beyond what the new steps touch. I read it in full and checked §§2 to 5 and §8.1 against the changes made here.
- The bounded forcing test and the passage from choice on a ground set to full dependent choice. I read them in §2 of the almost-huge draft and §4 of its continuation, and did not recheck the coding of names.
- In F-super-A2.md: §§4.2 to 9, §§10 to 10.2, §§11 and 12, and the rest of §10.3. The result does not need them.
- Kanamori's Theorem 24.11, which Lemma 8.1 cites, and the definition in Tsaprounis, taken on trust.
- Any Lean file. None covers this bound.

## Findings

Errors: 0. Gaps: 0 in the new argument. Minor points: 5.

1. Place: §6, "Uniformity".
   Problem (minor): the text calls the new part a fixed derivation inside the ZF envelope N. One input is not obtained there. The dependent choice bound (F-super-A2 (3)) is proved by comparing formulas in the surrounding Zermelo interpretation W, which N cannot do for itself.
   Repair: name the single sentence S that holds in N: the two aligned embeddings, the inaccessible above θ′+ω, and the forced dependent choice for V_{g(θ′)} at every successor stage below θ′. State that W is used for finitely many fixed formulas to get S, and that ZF + S then proves soundness of T⁺ for halting assertions.
2. Place: §5, "Iteration imports".
   Problem (minor): the list "D §§2–4.1 and 10.3" is not the full dependency. Those sections use the iteration in §8.1 of the bounded-embedding draft, the bounded test in §2 of the almost-huge draft, and the transfer to full dependent choice in §4 of its continuation. Only the first paragraph of §10.3 is needed.
   Repair: list these places.
3. Place: §3, "Graph and segments".
   Problem (minor): the graph proof is given as changes to two other drafts. The reader must replay those drafts to see that nothing else uses fixation at O₀. I did so and found no such use, but the text does not say that this was the test.
   Repair: one sentence that lists every use of the arrow from O to T: late pairing, the comparison, and eligibility of 𝔠 and 𝔡 at T.
4. Place: §2, "Aligning the next pair".
   Problem (minor): the pair after the X pair is only said to be available. Its critical cell must start at P²X²S for the inaccessible above θ′+ω used in §4.
   Repair: say that an older pair rooted at S is carried by P²X² and so has its critical cell there.
5. Place: §§1 to 3, notation.
   Problem (minor): D, K, J, P and t each have two or more meanings, and D′ in §3 is a column while D′ᵢ in §1 is an action. The text warns about some of these, not all.
   Repair: rename.

The most serious point is the first. It asks for a clearer statement and does not put the conclusion in doubt.

## What the result depends on

| result | status now |
|---|---|
| [two copies](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), §§1 to 7A, with [its audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md) | draft |
| [bounded embedding](../results/f/exact-structural-reflection/F-bounded-embedding.md), §§2 to 5, 8.1, 9.1, 10 | draft |
| [super A₂](../results/f/exact-structural-reflection/F-super-A2.md), §§2 to 4.1 and the start of 10.3 | draft |
| [almost huge](../results/f/exact-structural-reflection/F-almost-huge.md), §2, and [its continuation](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md), §§3 and 4 | draft |
| [uniform reflection](../results/f/columns-and-reflection/F-uniform-reflection.md), §§4 and 6 | draft |
| Hu's preprint, §§5 to 9, 15 and 16 | outside text, not peer reviewed as far as I know |

If a status line is ever raised on the strength of this report, it should say: assuming the finite interpretation, its PA uniformity and the forcing imports, which are drafts.

## Confidence

About 90% that the new steps are right given the imports. About 70% that the full implication from PA + F holds, since the base interpretation and its uniformity have no complete independent check known to me. These numbers are judgments.

What would change my mind: a use of fixation below O₀ in the graph or record proof that I missed; a failure of the fixed-cell lemma for cells whose threshold equals their first coordinate; or an error in the PA treatment of proof codes in the base interpretation.
