# Report: Where the sufficient hypotheses for F lie among the large cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/f/exact-structural-reflection/F-almost-2-huge-upper.md` and `results/f/variable-prefixes/README.md` at commit 6b0b1e7fca9e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not see the other reader's report
other vendor: yes
claim: in consistency strength, 2-huge is above almost 2-huge, which is above B, which is above D, which is above S, and B is above huge. Each step is a rank model proved to exist in the stronger theory (sections 6 and 7 of each file).
verdict: holds as written

Count: 0 errors, 0 gaps, 4 minor points.

## The claim as I understood it

R(T) says that every halting statement proved by T is true. Write T_2, T_a2, T_B, T_B0, T_D and T_1 for ZFC with, in turn, a 2-huge cardinal, an almost 2-huge cardinal, B, B₀, D, and a huge cardinal. S_∀ is ZFC with one axiom saying that A(n) holds for every n. S_<ω has a separate axiom A(n) for each numeral n.

1. T_2 proves that some V_ν is a model of T_a2. T_a2 proves that some V_ν is a model of T_B. T_B proves that some V_α is a model of T_1.
2. T_B proves that a rank models ZFC + B⁻, which in turn has a rank model of T_B0, which has one of T_D. T_D proves that V_κ is a model of S_∀. S_∀ proves R(S_<ω).
3. So PA proves R(T_2) ⇒ R(T_a2) ⇒ R(T_B) ⇒ R(T_B0) ⇒ R(T_D) ⇒ R(S_∀) ⇒ R(S_<ω) ⇒ F, and R(T_B) ⇒ R(T_1).
4. PA does not prove the reverse of an arrow between two R's if the theory on the left is consistent. The reverse of R(S_<ω) ⇒ F is left open.
5. Section 7 of the second file adds that the upper hypotheses are still high. Already three marks, the theory S_3, give a rank model with a proper class of superhuge cardinals, and of C⁽ⁿ⁾-ultrahuge cardinals for each fixed n.

"Lower" here means lower than B. It does not mean lower than huge (finding 1).

## Checked

I went through these steps line by line.

**First file, section 6.**

- 6.1, the tower. The seed at stage ρ is j″ρ, by fineness, normality and coherence. The first condition then gives j(τ) ≥ ζ. Condition (11) says that every ordinal below j(τ) is the order type of some j″δ with δ < ζ, so it gives j(τ) ≤ ζ. Well-foundedness and closure under sequences of length below ν both use a common stage, which the regularity of ν supplies. The converse also holds: for f at stage ρ with value δ at the seed, any stage η < ν above ρ and δ works.
- 6.2, the cut at χ. ν is Mahlo in V, because M contains every subset of ν and sees ν as measurable. There are fewer than ν functions at each stage, so the closure points form a club. At an inaccessible closure point χ above λ, both conditions hold for (κ, λ) and for (λ, χ). The tower below χ lies in V_ν.
- 6.2, arithmetic. I checked both directions of the proof translation and both uses of the second incompleteness theorem. The consistency assumptions are the right ones.

**First file, section 7.**

- 7.1. All four kinds of new triple have witnesses in V_β. For (p, κ, ν) the map with source V_α is allowed, since λ < α < ν. The old bound at λ becomes a bound by ν, which holds because the old heights are below α.
- 7.2. Equation (15) is true for the tower embedding, since a function from P(ρ) to ν has bounded range. The bound τ is for one set chosen inside M, so the regularity of j(ν) in M applies. The order λ < α < ν < j(α) < j(ν) holds as needed. The sentence "V_ν satisfies B" is transferred by j with parameter ν only.
- 7.3. The measure derived from u″λ has rank below α. It satisfies the published definition of H(1), which I looked up (see below). Only (12) is used, not (13).
- 7.4. Each arrow and each strictness claim follows from the rank model named for it.

**Second file, sections 2, 3 and 6.**

- The equivalence of the two forms of D, including the choice of g when D fails.
- Theorem 1. I checked that the failure bound is the exact negation of (2), and that ξ is fixed before the heights t₀ and t₁. In (5) both maps are restrictions of the same j, and the source height R₀ of H contradicts the bound. The three diagonal steps use upward absoluteness correctly. V_κ is elementary in the rank at R₁ because both are elementary in V_ν. So V_κ is a model of S_∀, with its own integers equal to the real ones.
- 6.1. B gives B⁻ in V_β, B⁻ gives B₀ in V_β, and B₀ gives D in V_σ. For the last step the single value ξ = u(f)(κ) serves every t, and ranks above u(t) that model ZFC are cofinal below θ. The side remark about the intermediate hypothesis called Frag_top also holds.
- 6.2. A proof from S_<ω uses finitely many axioms, and the rank at the last mark of A(N+1) satisfies all of them. This works for nonstandard N too.
- Theorem 2 (sections 4 and 5). I read it because R(S_<ω) ⇒ F needs it. The order of choices is sound: rows ending at a mark are chosen before rows with that second mark are prepared. The claim in 5.2 covers a variable row as left factor and as right factor.

**Second file, section 7.**

- 7.1. V_a, V_b and V_c form an elementary chain. Hence a is superhuge in V_b, and V_a has a proper class of superhuge cardinals.
- 7.2. The height δ = u(τ) has cofinality above b. So countable lists and b-long lists of supports are coded by one seed. The evaluation map fixes V_δ, which gives i(a) = b and the required containment. The combined function in the closure step returns the ρ-th element at the ρ-th place, because the order type of i″b below i(ρ) is ρ. Correctness of b comes from V_b being elementary in V_c.

**Done independently.**

- Each step above "has a rank model" also gives a plain implication in ZFC. If an inaccessible-height V_ν, V_β or a full ZFC rank V_σ satisfies B or D, the same witnesses work in V. So almost 2-huge implies B, B implies B₀, and B₀ implies D. The files do not say this; it agrees with their order.
- In section 8 of the second file I checked that S_3 proves D⁻, that S_4 proves R(ZFC + D⁻), and that the two conclusions drawn there follow.
- A short script rebuilt the Laver table of size 32 without the label 1. It confirmed closure, left distributivity (in the full table), the level order, and the rows 17, 13, 3 and 2 at marks 0, 1, 2, 4. Row 17 sends levels 0 and 1 to 1 and 2.

**Published statements looked up.** Hu's preprint, Theorem A and Definition 14.1: both are as the files use them. Tsaprounis, *Ultrahuge cardinals*, definitions in section 2.1, 3.1 and 4.1, and the statements of Theorems 3.4 and 4.3: they agree with the use made here. Theorem 3.4 there puts ultrahuge cardinals below almost 2-huge, which fits the order claimed.

## Not checked

- The tree algebra (sections U1 and U2 of the [upper audit](../results/f/full-domain-triples/reports/F-upper-bound-audit.md)). I read it once and took it on trust. Only the arrows into F and the statements that F does not imply some R(T) depend on it. The rank models do not.
- Sections 1 to 5 of the first file: I read them. I checked section 2 because section 7 uses it. I did not check sections 3 to 5 again in detail.
- `results/f/variable-prefixes/single-maps.md`, which I did not read. The hypothesis J is used here only in a remark of section 8, and for that I read its definition in [C-endpoint-upper](../results/f/columns-and-reflection/C-endpoint-upper.md). I also read sections 1 and 2 of [C-endpoint-referee](../results/f/columns-and-reflection/C-endpoint-referee.md).
- The proof of Hu's Theorem A. It is a preprint. It is used only to show that PA does not prove F ⇒ LT.
- The lower bound for F quoted at the end of section 7.4 of the first file. It is not part of this claim.
- Priority and novelty remarks.

## Findings

1. Grade: minor.
   Place: the short form of the claim, "the hypotheses D and S lie lower still".
   Problem: it follows a sentence that ends at a huge cardinal, so a reader may think D and S are below huge. They are not. Section 7.1 of the second file shows that S_3 already gives a rank model with a proper class of superhuge cardinals. The files themselves say this correctly.
   Repair: write "D and S lie below B and still above huge" wherever the short form is used.
2. Grade: minor.
   Place: second file, section 6.1, the restriction u = v|V_θ.
   Problem: it is not said that θ > λ. This is needed for u(λ) = ν to make sense and for B₀.
   Repair: add that v(κ+1) = λ+1 < θ. The source cited there has this line.
3. Grade: minor.
   Place: first file, section 7.3, "Hu's H(1)".
   Problem: the statement of H(1) is not written out, and the audit gives only the case n = 2. A reader cannot compare the derived measure with the target without the preprint.
   Repair: state it. For uncountable κ < λ it asks for a proper fine normal κ-complete ultrafilter on P(λ) that concentrates on sets of order type κ. This is what the proof produces.
4. Grade: minor.
   Place: second file, section 7.2, the definition of C⁽ⁿ⁾-ultrahuge.
   Problem: the file asks for each η > a. The cited definition asks for each η ≥ a.
   Repair: one clause. A witness for a larger η is also a witness for η = a.

## What the result depends on

- The order of the theories (items 1, 2 and 5, and the arrows between R's): only standard set theory and the two files read here. No draft elsewhere is needed.
- The arrows into F, and the claims that PA does not prove F ⇒ R(T_a2), F ⇒ R(T_B) or F ⇒ R(S_∀): the tree algebra of the upper audit, whose header says "checked by a second reader".
- The claim that PA does not prove F ⇒ LT: also Theorem A of Hu's preprint, and the proof of F from a 2-huge cardinal, whose header in the audit says "checked by a second reader".

## Confidence

About 95 percent for the order of the theories, and about 93 percent for the C⁽ⁿ⁾-ultrahuge estimate of section 7.2, which is the most technical step. A failure of one of these would change the verdict: the closure point χ not giving condition (11) for the pair (λ, χ); the internal bound τ in section 7.2 of the first file; the choice of ξ before t₀ in Theorem 1 of the second file. I looked for a failure at each and found none.
