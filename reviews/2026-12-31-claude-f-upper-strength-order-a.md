# Report: where the sufficient hypotheses for F lie among the large cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-almost-2-huge-upper.md](../results/f/exact-structural-reflection/F-almost-2-huge-upper.md) ("N"), sections 6 and 7, and [the README of variable-prefixes](../results/f/variable-prefixes/README.md) ("V"), sections 2, 3 and 6 to 8, at commit 955a9dd2d97b. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not talk to the other reader
other vendor: yes
claim: A 2-huge cardinal gives a rank model of an almost 2-huge cardinal, that gives a rank model of B, and B gives a rank model of a huge cardinal. The hypotheses D and S lie below B. So the matching reflection principles are strictly ordered over PA, if the theories are consistent.
verdict: holds as written

## The claim as I understood it

A "rank model" of a theory is some V_η, a set, in which the theory holds. R(T) says that every halting assertion proved in T is true.

- **Almost 2-huge**, as an axiom, is the tower of N, section 6.1: inaccessibles κ < λ < ν and a coherent system of fine normal κ-complete ultrafilters on the full power sets of the ordinals ρ with κ ≤ ρ < ν. Two conditions make the limit embedding send κ to λ and λ to ν.
- **B** is one elementary u from V_α to V_β, all heights inaccessible, κ < λ < α < ν < β. It first moves κ, sends κ to λ and λ to ν, and its values below λ are bounded below α. Also V_β sees maps with the same two images, from inaccessible heights cofinal in ν, that agree with each other on V_λ.
- **B₀** keeps one map, cut at the supremum of its values below λ. Source and target ranks need only satisfy ZFC.
- **D** fixes κ < λ < ν. For each f from κ to κ there is ξ < λ such that for each t < λ some map between ZFC ranks has the two images, has j(f)(κ) = ξ, and can act twice at t.
- **S** stands for two theories. S_∀ says: for every n there are n inaccessibles such that every triple has the local extension property P. S_<ω has one axiom for each numeral n.

The steps are: T proves that some rank is a model of T′. Then T proves R(T′), so PA proves R(T) ⇒ R(T′). If PA also proved the reverse, T would prove its own consistency. So the reverse fails when T is consistent. The chain read here is

2-huge ⇒ almost 2-huge ⇒ B ⇒ B⁻ ⇒ B₀ ⇒ D ⇒ S_∀ ⇒ S_<ω, with B ⇒ huge as a side branch.

## Checked

Every line of N, sections 6 and 7, and of V, sections 2, 3, 6, 7 and 8. All by hand.

**N, section 6.1 (the tower).** The limit is well founded because countably many stages have a common bound below ν. The seed of stage ρ is the pointwise image of ρ. The first condition gives j(τ) ≥ ζ and (11) gives j(τ) ≤ ζ, for both pairs. The list function at stage ρ > μ gives closure under μ-sequences. In the other direction, a witnessing embedding gives these measures, because each seed has size below ν and so lies in M.

**N, section 6.2 (2-huge to almost 2-huge).** ν is Mahlo in V, because M has all subsets of ν and sees ν measurable. There are fewer than ν functions at each stage, for both pairs, so the closure function is defined on ν. At an inaccessible closure point χ above λ, condition (11) for the second pair has its ordinal and its stage below χ. For the first pair the target stays λ. The shortened tower and all its tests lie in V_ν.

**N, section 7.2 (almost 2-huge to B).** Continuity (15) holds: a function from the power set of ρ to ν is bounded, since ν is inaccessible. The set of maps is chosen inside M, so its rank is below some τ < j(ν) by regularity of j(ν) in M. The order of choice is right: τ first, then α with j(α) > τ. All parts of B lie in the rank j(ν) of M. The sentence "V_ν satisfies B" then comes back by elementarity. The remark that other embeddings can fail (15) is also right. For a 2-huge embedding the image of ν is a set in M of size ν, hence bounded below j(ν).

**N, section 7.3 (B to huge).** The source height α is above λ and inaccessible, so all sets and functions that test the measure are in V_α. The seed has order type λ = u(κ). Fineness, normality and completeness follow. The measure lies in V_α.

**N, sections 6.2 and 7.4 (arithmetic).** Each strictness claim names the consistency of the theory on its left. That is the right hypothesis. For F the argument is the same, since the left theory proves F.

**V, section 6.1 (B to B₀ to D).**
- From B to B⁻ in V_β: the common restriction has bounded values by regularity of ν, and a map with higher source exists.
- From B⁻ to B₀: V_θ is a union of elementary submodels of V_ν, so it satisfies ZFC.
- From B₀ to D in V_σ: ξ = u(f)(κ) is below λ and depends on f alone. Every f is in the source. Each cut map has its graph in V_σ.
- The extra intermediate level: I read its definition and the two rank-model steps around it in [C-endpoint-referee.md](../results/f/columns-and-reflection/C-endpoint-referee.md), sections 1 and 2. Both steps hold.

**V, section 3 (D to S_∀).** I checked this again, because the order depends on it. The negation of P gives f and then g with the stated dependence. ξ is fixed before t₀ and t₁. In (5) the map H is an element of the target of U, it has the required type for (κ,λ,ν), and its source height is R₀. The chain R₀ < j(g(ξ)) < j(t₀) = R₀ is a contradiction. The three measure-one sets are computed correctly with upward absoluteness. V_κ, V_λ and the cut rank are elementary in V_ν, which gives (3). Collection in V_κ then gives the bounds on the targets. The second form of D in the introduction is equivalent, as claimed.

**V, section 6.2 (S_∀ to S_<ω).** A proof in S_<ω uses finitely many axioms. The rank at the last of N+1 marks satisfies all of them, because every earlier target lies below the next mark. This works for all proof codes at once.

**V, section 7.1.** One map for a triple (a,b,c) makes V_a, V_b, V_c an elementary chain and makes a huge with target b in V_c. Reflection gives a proper class of superhuge cardinals in V_a.

**V, section 7.2.** I followed each of the three bullets. The supports of a b-sequence have a code in V_δ because the cofinality of δ is above b. The evaluation map is defined on the part of the limit below the image of b. It contains V_δ in its range, so the collapse fixes V_δ. The combining function gives closure under b-sequences. The step by step check with long codes is standard and I found no wrong step.

**V, section 8.** S₃ proves D⁻ by taking w = t and z = γ. The fourth mark gives the rank model. The consequences for D⁻ follow.

**Looked up.** A secondary source ([a mirror of Cantor's Attic](https://neugierde.github.io/cantors-attic/Huge)) gives the definition of ultrahuge and the measure form of n-huge. Both agree with the use made here.

## Not checked

- N, sections 1 to 5, and V, sections 1, 4 and 5, line by line. I used N, section 2.2, and checked the facts taken from it: closure, inaccessibility of ν and the restrictions in M. N, section 7.1, and Theorem 2 of V (section 5) I only read through. They show that the hypotheses give F. They play no part in the order of the hypotheses. They do enter the last arrows, "⇒ F".
- The tree algebra, the lower bound cited in N, section 7.4, and the earlier reviews of these files. I saw a few lines of two earlier summaries in a search before I wrote this.
- Hu's Theorem A, used at the end of V, section 6.2. Taken on trust from a preprint.
- The exact definition of C⁽ⁿ⁾-ultrahuge in the cited paper. The file could not be read by my tool. The bound in V, section 7.2, is checked against the definition as V states it.
- Hypothesis J and [single-maps.md](../results/f/variable-prefixes/single-maps.md). They are not in the claim. I read the definition of the other J in [C-endpoint-upper.md](../results/f/columns-and-reflection/C-endpoint-upper.md) only for the last paragraph of V, section 8.

## Findings

No error and no gap. Four minor points.

1. Place: the short form of the claim, "D and S lie lower still"; also the row for D on the [principle page](../principles/f.md), which does not compare D with huge.
   Problem (minor, wording): read after "B gives a rank model of a huge cardinal", the phrase can suggest that D and S are below huge. They are not. By V, section 7.1, already S₃ proves that there is a rank model of ZFC with a proper class of superhuge cardinals. So D and S are below B and still above huge. The result files say this correctly.
   Repair: say "D and S lie below B and above huge, even above a proper class of superhuge cardinals".
2. Place: V, section 6.1, "This gives B₀ in V_β".
   Problem (minor): the text does not say why λ < θ < ν or why the cut map lies in V_β, except by assertion. The reasons are short: v(κ+1) = λ+1, ν is regular, and v(θ) < β. The cited section 7 of C-endpoint-upper.md gives them in part.
   Repair: one sentence.
3. Place: V, section 7.2, third bullet, the code v.
   Problem (minor): the list of supports has length b in the target, but a code at the source must be a list of length a. This is right, since u(a) = b and X has order type a, but it is not said.
   Repair: state the length of the coded list.
4. Place: N, sections 6.2 and 7.4, "by proof translation over PA".
   Problem (minor): N does not spell out the translation. V, section 6.2, does, in two sentences.
   Repair: refer to it, or copy it.

## What I verified independently

After reading the text I rederived the steps with the most room for error from the definitions: the closure point that shortens the tower (N, section 6.2), the order of choosing τ and α (N, section 7.2), and contradiction (5) of V from the quantifiers of D and P. No script was useful here.

## What the result depends on

- Standard facts on measurable, Mahlo and huge cardinals, direct limits of ultrapowers, and the second incompleteness theorem.
- For the order of the hypotheses: nothing else in this repository beyond the two files and the definitions in C-endpoint-upper.md, section 7 (status draft).
- For the arrows into F: the tree algebra of [the upper referee report](../results/f/full-domain-triples/reports/F-upper-bound-audit.md) (checked by a second reader), N, section 7.1 (checked by a second reader, assuming that algebra), and Theorem 2 of V (draft).

## Confidence

About 95 percent that the order of the theories holds as stated. About 88 percent for the side remark on ultrahuge cardinals, which the order does not use. I would change the verdict if one of these failed: that the witness set in N, section 7.2, can be chosen inside M with rank below j(ν); or that H in V, (5), is among the maps that the transferred bound covers. I checked both and see no doubt there.

I changed no proof, no principle page and no status.
