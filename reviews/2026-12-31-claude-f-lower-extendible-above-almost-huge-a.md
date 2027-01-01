# Report: Keeping the almost huge tower while recovering extendibles above it

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-almost-huge-with-extendibles.md](../results/f/exact-structural-reflection/F-almost-huge-with-extendibles.md) (all of it) and [F-bounded-embedding.md](../results/f/exact-structural-reflection/F-bounded-embedding.md) (sections 9, 10.1 and 10.3) at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA + F proves uniform arithmetic Σ⁰₁ reflection for ZFC + "there is an almost huge tower and an extendible cardinal strictly above its height". It proves the same for the stronger theory that also has, for each positive n, a proper class of C(n)-extendible cardinals, and an inaccessible rank above the tower that satisfies this whole scheme.
verdict: holds as written

The verdict is conditional. It assumes three drafts of this repository: the rest of the bounded embedding note (called D), the almost huge note (called H), and the two-copies note (called L) with its audit. It also assumes sections 15 and 16 of Hu's preprint. This report changes no status.

Errors: 0. Gaps: 0. Minor points: 8.

## The claim in my own words

F gives finite tables with arbitrarily many marked levels. One row follows marks a < b < c and keeps every level below c under the next mark d. The claim is about proofs from the theory T_ext = ZFC + "an almost huge tower of height λ and an extendible ζ > λ". PA + F shows that every Σ⁰₁ sentence proved in T_ext is true. This is one statement about all proof codes.

The route has four stages.

1. **Assumed.** F gives an interpreted Zermelo universe W and in it a transitive ZF universe N. In N there are two separated pairs. Each pair consists of ranks A = V_κ ≺ B = V_λ ≺ C = V_θ and an elementary j from B to C with critical point κ, j(κ) = λ and j''λ cofinal in θ. The second pair, written with primes, has θ < κ'. For the first pair, W cannot tell κ from λ by a fixed formula with other parameters in A. This is display (3).
2. **New, section 2.** One fixed sentence Φ holds in C. It says: after any set forcing P that keeps enough dependent choice below d, a further closed forcing gives a rank V_η of ZFC with an extendible cardinal, as high as one likes. The further forcing adds no sequences of ordinals shorter than d.
3. **New, sections 3 and 4.** Some inaccessible height Δ\* above θ satisfies Φ. The cofinality argument of H is run again with V_Δ\* in place of V_θ. So the forcing that builds the tower keeps dependent choice below λ inside the extension of V_Δ\*.
4. **New, section 5.** Φ is applied inside V_Δ\* to the forcing that built the tower. The new forcing leaves V_λ and the tower alone and adds an extendible cardinal above λ. The result is one set model of T_ext.

For the stronger theory, Φ is replaced by a sentence Φ⁺ that also asks for correct images. Section 9 of D supplies the correctness argument.

## What I read

- The first file, whole.
- D, whole. Sections 9, 10.1 and 10.3 are under review here. I used sections 2, 3, 5, 6, 8 and 10.2 as inputs. I did not referee them again.
- H, whole, as an input. I rechecked its section 2 because section 3 of the first file reruns it.
- L, sections 6B to 6D and 7A, and in the [audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md) the parts on names and sets, on copying a later input (in part), and on proof codes.
- [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1), sections 15 and 16 in full. I opened the document and checked the statements and proofs of Lemmas 15.1, 16.1 and 16.2 against the changed starting point.
- In the [iterated ineffability draft](../results/f/full-domain-triples/drafts/F-iterated-ineffability.md), the definition of the theory used in section 10.3 of D.
- The principle page of F, `AGENTS.md` and `reviews/README.md`.

**Earlier reports.** The argument itself cites parts of two earlier reviews as inputs: [the review of D](../results/f/exact-structural-reflection/F-bounded-embedding-review.md), sections 4 and 5, and [the review of H](../results/f/exact-structural-reflection/F-almost-huge-review.md), sections 2 and 6. I read them with the argument, and more of both than is cited. I read the [joint review](../results/f/exact-structural-reflection/F-new-bounds-referee.md), which covers the first file, after I had gone through the argument and before I wrote this report. Minor point 2 was raised there first. I also read the first part of one report on H, to see the format, and the summary of the reports on T⁺. I have not read the other report of this pair.

## Checked

### Section 10.1 of D: several pairs in one universe

I did the induction on the number of nested configurations by hand. Assume the old configuration sits over the base column S, with S → U⁰ and with an edge to U⁰ from both past columns of every old pair. Take a fresh row P above all of it, and put T = P²U.

- D = P²S has an edge to T⁰, by acting twice on S → U⁰.
- S → PS is an edge. So S → PU⁰ is an edge by composition, and acting with P gives PS → T⁰.
- Then S → T⁰ by composition, so the next step can start again at S.
- The old pairs are moved by P², so they keep their edges into the new chain.
- The critical cell of the lowest old pair has coordinates from S. Its image under P² is the cell b = P²c of the new pair. So the top μ of one pair is exactly the critical point κ' of the next.

This gives κ < λ < μ = κ'. The values of j on ordinals lie below μ. There are λ < κ' of them, and κ' is regular. So θ < κ'. This is the separation used in the first file.

A pairing step for one pair moves the data of the other pairs. This does no harm, because pairings and records are kept by every admissible action applied to the whole finite list. The comparison argument for one pair uses only that pair and the common chain.

### Section 2 of the first file: the sentence Φ

- **Logic of the reduction.** It is enough to treat P, d, b in A. The witnesses κ and λ lie in C. By A ≺ C there are witnesses in A, for every such triple. So A satisfies Φ, and then C does. The argument uses j, but Φ does not mention it.
- **Start of the iteration.** I reread Hu sections 16.1 and 16.2 with Q₀ = P and d₀ = γ₀ = d. The invariant at zero is the hypothesis on P. The first new height is above the rank of P. The support bound uses a ground function on μ × P with μ < d, and its domain has rank below every later direct limit. This is all that Hu's closure proof needs. That d may be uncountable changes nothing in the limit cases.
- **Stabilization.** Hu's Lemma 16.2 starts with the empty rank and uses a later collapse at each step. It does not need the first extension to be well-orderable.
- **Fixed parameters.** P and d are in A, so j fixes them and all conditions at stages below κ. Hence j(Q_ξ) = Q_j(ξ). For q in the generic at stage ξ, the part of j(q) below λ is the part of q below κ, with its P coordinate.
- **Extendibility.** The master condition uses only j restricted to Q_ξ, which is in C. The reflected statement has parameters P, d, p, α and κ. All lie in B. The actual witnesses are j(ξ), j(α) and λ. After reflection to B the new graph, both ranks and the size bound lie below λ, so the rest of the iteration keeps them. This gives density for each α.
- **Item 1 of Φ.** The iteration from stage zero to λ is a set in the extension by P. It is closed there below d. With dependent choice below d, it adds no short sequences of ordinals.

### Section 3: the cofinality argument in a larger rank

This is the step I tried hardest to break.

- **The height function g.** For τ < κ, the rank C sees κ as a strongly inaccessible height with V_κ satisfying Φ. So g is total on κ by A ≺ C, and then total on θ by the same inclusion upward. Hence τ < θ implies g(τ) < θ. Also g(θ) ≤ κ', since κ' is a limit above θ + ω and V_κ' satisfies Φ.
- **Agreement.** All maps that test inaccessibility of Δ are subsets of V_Δ. So W, N and, below θ, also C agree on g.
- **Which ordinal is minimized.** The test is D'(y,τ) = D(y, g(τ)). If (6) fails, the least τ is exactly θ, whose cofinality is λ. Had one minimized g(τ), the value Δ\* would be regular and the argument would collapse. The text minimizes τ, as it must.
- **Two comparisons.** The first formula has only t as a parameter. It gives m(κ) with cofinality κ. A pair y that attains the minimum is in A. The second formula has the parameters t and y. It gives the same ordinal cofinality λ. This is a contradiction. I looked for hidden parameters (j, θ, Δ\*, N, anything primed) in D', g, S and m, and found none.
- **Existence.** m(κ) may be at least θ, and may lie outside N. Nothing in the argument uses its position.

### Section 4: dependent choice inside the selected rank

- The second forcing has its conditions coded in V_θ. So the two-step presentation lies in V_Δ\*.
- For a length μ < λ, pick a successor stage with closure bound above μ. Sequences that test the closure of the rest have rank below θ. Pairs of a ground tail and an element of X = V_Δ\* are again elements of X. Then (6) solves the rule on pairs, and a last lower bound forces the solution. The same argument passes the second forcing, by its closure below λ.
- A nonempty set Y in X[J] is the image of X in the outer extension. Pull the rule back, solve it, and push the solution forward. The solution has rank below Δ\*, so it belongs to X[J]. This proves dependent choice below λ for all sets of X[J], not only for the ground set. Φ needs exactly this.
- Display (7) follows by forcing over N below a supposed bad condition.

### Section 5: one rank with both witnesses

- Φ is applied with d = λ and b = λ + ω. So λ + ω < ζ < η < Δ\*.
- No new sequences of ordinals of length below λ are added. Every rank below λ has a well-order of length below λ. By induction on rank, V_λ does not change, and λ stays regular and a strong limit.
- The tower is a set of rank below λ + ω, so it lies in V_η. Its clauses speak only about single measures, functions and short sequences in V_λ. This includes the clause that fixes the target to be exactly λ. New subsets of λ do no harm.
- V_η satisfies ZFC, so the ultrapower argument of H, section 6, applies in it. The code in L[z] is indeed not needed here.

### Section 9 of D and section 6 of the first file: correct images

- I checked each clause of the translated formulas in section 9.1: atoms, conjunction, negation and existence. They give forcing for truth in the stable rank at a height that is strongly inaccessible, is a direct limit and computes the earlier stages correctly. The existence clause uses that every element of the rank has a name from a bounded stage, densely often.
- If V_δ and B agree on the translations of a formula and of its negation, then a condition that decides the formula for the smaller rank decides it for the larger one. With a universal Σ_n formula this gives Σ_n correctness of δ in the final rank.
- In section 9.2 the extra demands on the image are true of λ in C by B ≺ C. After reflection the image δ < λ meets them relative to B. This is the right comparison, since the final rank has height λ.
- The stable rank at κ is elementary in the stable rank at λ, by the same translation and A ≺ B. With κ as a witness this gives the proper class for every n, first in the smaller rank and then in the larger.
- With two more parameters P and d in A nothing changes. The argument is uniform in n, because A, B and C are sets and N can speak about their satisfaction relations. Φ⁺ is one sentence, since it uses satisfaction only in the set V_η.
- In section 6, V_ζ ≺ V_η turns "above each b < ζ there is a C(n)-extendible" into the proper class statement in V_ζ, and then in V_η. So V_ζ is the extra inaccessible rank above λ.

### Comparisons of strength: section 7 and section 10.3 of D

- If ζ is extendible above λ, then V_ζ satisfies ZFC and contains the tower. An extendibility embedding from a rank above ζ + ω shows that measurable cardinals are unbounded below ζ. So V_ζ satisfies every axiom of the earlier scheme, and T_ext proves reflection for it.
- The same argument in section 10.3 covers the iterated ineffability scheme. At a measurable cardinal every set in a normal measure passes every stage of that recursion, by induction on the stage. The answer to a list is the diagonal intersection of the majority choices.
- A converse provable in PA would make the stronger theory prove its own consistency. This needs the stronger theory to be consistent, and the text says so.

### The facts that the T⁺ note imports

The [T⁺ argument](../results/f/columns-and-reflection/F-full-rank.md) cites section 9.1 of D. It also uses [an earlier note](../results/f/exact-structural-reflection/F-super-A2.md) that cites sections 3 and 4 of the first file. According to the [summary of its two reports](2026-12-31-claude-f-lower-t-plus-summary.md), what it takes from sections 3 and 4 is small: that the bounded test for failure of dependent choice is absolute, and how a rule is pulled back along a surjection. These two facts and section 9.1 hold as stated here. I did not read those two notes, so I did not check how they use them.

## Not checked

- Sections 2 to 8 of D and all of H, except as listed above. Other reports read them. Both notes are drafts.
- The passage from F to W and N in PA. I read the parts of L and of the audit named above to see what they deliver. I did not verify them.
- Hu's preprint outside sections 15 and 16.
- [Bagaria's paper](https://arxiv.org/pdf/1908.09664). I used the definition of C(n)-extendible as D states it. I did not check the remark that this scheme matches the first-order Vopěnka scheme. No proof uses it.
- The remark in section 10.1 of D that (7) has the shape of the axiom called A₂ in the literature. No proof uses it.
- Claims of priority, and the closing remarks on further work.
- No program was run. The smallest tables have too few marks for two nested pairs, so a small computed case would test nothing here.

## Findings

All are minor. None changes a conclusion.

1. Place: first file, section 1, the inequality θ < κ', and D, section 10.1, its last sentences.
   Problem: regularity of κ' and the length λ < κ' are not enough. One also needs that the values of j on ordinals lie below κ'. "By nesting" hides this. D lists κ < λ < κ' but not μ ≤ κ'.
   Repair: say that the lowest old critical cell becomes b = P²c, so that μ = κ'.
2. Place: first file, section 2, "Keep the initial forcing as a separate prefix".
   Problem: Hu's conventions put an empty prefix before any tail. That needs a greatest condition in P, and Φ allows a P without one.
   Repair: add a greatest condition to P. This changes no forced statement.
3. Place: first file, display (5).
   Problem: g(τ) must exceed τ + ω. The bound g(θ) ≤ κ' therefore uses θ + ω < κ', and the text only has θ < κ'.
   Repair: note that κ' is a limit ordinal above θ.
4. Place: first file, the statement of T_ext, with H, section 6.
   Problem: the first-order tower axiom should say ω < κ < λ. Otherwise the clauses can be empty. The review of H already asks for this, and the first file does not repeat it.
   Repair: add the inequality. The construction gives it.
5. Place: first file, section 2, item 2 of Φ, and the last bullet of the proof.
   Problem: the proof gives extendibility with the requirement that the image of the critical point is above the source height. The text does not fix this form for the word "extendible" in Φ. D does so at the end of section 8.3.
   Repair: cite that sentence.
6. Place: D, sections 9.1 and 9.2, "induction on codes".
   Problem: the induction that makes the argument uniform for all internal n is described but not displayed. The notation V_κ[G_κ] can also be misread as the usual small-forcing extension.
   Repair: insert the displayed equivalence from section 5 of the review of D, which the first file already cites.
7. Place: D, section 10.1, "The compression bounds for each comparison are unchanged".
   Problem: the reason is not given. A reader has to check that a pairing step for one pair keeps the data of the others.
   Repair: add the edge calculation above and the remark that all data move together under one action.
8. Place: first file, section 6, "Require the height to contain P, d as well".
   Problem: this is automatic, since the image δ is above α > κ and P, d are in V_κ. It suggests a condition that does no work.
   Repair: say so, or drop it.

## Confidence

About 88 percent that the parts read here are correct, given the assumed notes. My confidence in the full claim is lower, because it also carries the risk of D, H, L, the audit and Hu's preprint.

These things would change the verdict:

- a parameter hidden in the formulas of section 3 that is not in V_κ and is not the cutoff itself;
- a failure of display (3) for formulas that quantify over all of W;
- a place in Hu's sections 16.1 or 16.2 that uses the trivial first stage or d₀ = ω in a way I missed;
- a failure of Hu's Lemma 15.1 in C when j is not a member of C. Section 8.1 of D treats this, and I took it from there.

## What the result depends on

| result | status |
|---|---|
| [bounded embedding](../results/f/exact-structural-reflection/F-bounded-embedding.md), sections 2 to 8 and 10.2 | draft |
| [almost huge](../results/f/exact-structural-reflection/F-almost-huge.md), sections 1 to 6 | draft |
| [two copies](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md), sections 1 to 6 and 7A | draft |
| [all finite subtleties](../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md), section 3, through D | draft |
| [lower bound audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), proof codes | draft |
| [Hu's preprint](https://hexagonmath.org/pdf/2612.03816v1), sections 15 and 16 | outside preprint |
