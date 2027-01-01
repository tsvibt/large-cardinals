# Report: F and truth above the first image (reflection for T_s and T_\*)

Written by Claude (claude-opus-5-6) on 2026-12-31 from [F-truth-above-the-image.md](../results/f/columns-and-reflection/F-truth-above-the-image.md) and [F-coverage-and-endpoint.md](../results/f/columns-and-reflection/F-coverage-and-endpoint.md) at commit 6b0b1e7fca9e. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: PA + F proves uniform arithmetic Σ⁰₁ reflection for T_\*, and so for T_s. The note also claims strict comparisons of T_s with the earlier bounds, and upper comparisons of the extracted theories with huge and almost 2-huge cardinals.
verdict: holds as written

The verdict is conditional. It assumes the earlier lower-bound chain for F (the signed interpretation, the graph record, the ZF envelope and the translation of proofs into PA), which consists of drafts, and it assumes lemmas of a preprint by Hu. Within that assumption I found no false step and no missing step. I found 0 errors, 0 gaps and 5 minor points.

Short names below: **T** is F-truth-above-the-image.md, **K** is F-coverage-and-endpoint.md, **R** is [F-full-rank.md](../results/f/columns-and-reflection/F-full-rank.md), **D** is [F-super-A2.md](../results/f/exact-structural-reflection/F-super-A2.md), **B** is [F-bounded-embedding.md](../results/f/exact-structural-reflection/F-bounded-embedding.md), **L** is [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md).

## The claim in my words

For an inaccessible t let s(t) be the least inaccessible d > t such that V_t is an elementary submodel of V_d. P_s(a,b) says: a < b are inaccessible, and every x in V_b is in the range of an elementary h from V_a to V_b which sends its critical point to a. Moreover h preserves truth one level higher. A statement about a and a tuple z holds in V_{s(a)} exactly when the same statement about b and h(z) holds in V_{s(b)}. The map h may depend on x.

T_s is ZFC plus one sentence. There are arbitrarily large a, each with arbitrarily large b, such that P_s(a,b) holds and so does Φ(a,b). Here Φ(a,b) says that one fixed graph is elementary from V_b into V_d for arbitrarily large extendible d, with critical point a going to b.

T_\* asks in addition for families B_a and B_b of subsets of V_a and V_b. They have sizes a and b and strong closure properties, and they are fixed before x is chosen. The maps now act on members of the families, hit every member of B_b, and preserve truth with the families as parameters.

The claim is that PA + F proves the one arithmetic sentence "every Σ⁰₁ sentence provable in T_\* is true".

## Checked

**The idea of the proof.** F gives, inside a Zermelo interpretation W, a comparison (T (2)). A fixed formula about (κ, λ, x) holds in W exactly when it holds about (λ, μ, u⁺(x)), with old parameters from V_κ kept fixed. The formula may quantify over all of W. The note applies this to the formula "condition p forces that V_{s(b)} satisfies φ". Homogeneity of the forcing lets p be taken from the early stage.

1. **Comparison at the endpoint cell (K §3, modifying R §3).** I went through the comparison in R §3 with input cells equal to 𝔡. The high action fixes the cell 𝔡, because all its coordinates are below ℓ. The common upper argument in R (9) still works, and the image cell is exactly 𝔟. Late pairing survives for the same reason. The recording cell is strictly above 𝔟, so no label is read on itself. Every subset of V_λ has a representative at the cell 𝔡, because L §3 and L §5 give comprehension at a specified cell, with parameters from any cell.
2. **Coverage and depth (K §§1 and 2).** The ceiling δ ≤ a holds by induction. The step from C_β(κ,λ) to coverage by children with C_β uses u itself as the upper witness and keeps β < κ fixed. That is a legal use of (2). The tables needed are bounded, so they agree in W and in the envelope N.
3. **The low parameter (T §2.2).** D §2 puts a minimizing pair y₀ in the family at μ. Existence of a success passes from μ to λ and then to κ by omitting one height at a time. The dominance statement for y_\* in V_κ then passes back up, and applied to y₀ it shows that y_\* attains the same minimum. So the interval I is defined from a flag and one member of V_κ.
4. **The stopping rank (T §2.3).** λ' is a witness for each of κ, λ, μ, since V_b ≺ V_λ' and no pair passes inside I. A smaller candidate has no failures below θ', so D §3.1 applies over V_θ' and the candidate computes the true iteration. M_b ≺ M_{ρ_b} follows from the formula translation along the inclusion of ranks. Hence s(b) in the final model is at most ρ_b and is computed at that stage. The endpoint ρ_b is allowed, as it must be.
5. **The forcing table (T §§3.1 and 3.2).** Evaluation inside the least suitable ZF rank V_η is well defined, with η at most θ'. Only one formula is forced, with a variable code. The step to (κ,λ) has u⁺ as its upper witness, and (5) supplies the preservation of the tables. The quantifier over h is inside the formula, so u⁺ is never a named parameter.
6. **Density and homogeneity (T §3.3).** The captured condition lies in G_λ because its preimage is spliced below the master. If a condition in the generic at ρ_κ decides a sentence about prefix names, its restriction to κ already decides it (D §8.1). This is used for the unrestricted forcing, before any master is chosen, which is the right order. Transfer by the table and capture then give (6) for both signs. Equality codes make H a function, and the codes of bounded names show that H extends the lift of h.
7. **The families (T §4).** Size, closure under short sequences, closure under definability over V_{s(t)} and the well-order of V_t all check. For the definable subsets I checked that the family itself may be a parameter, since it has a prefix name. The two final reflections through M_λ and M_κ are correct and use only κ as a parameter.
8. **Rank-model criterion and strictness (T §5, K §5).** I rederived it. The identity f₁∘g = f₀∘(f₁ restricted to V_r) gives full elementarity of g. Every adjacent pair of heights fits: L(b) is above K(b) with room for the tables, and i(t) < s(t) and i(a) < b hold as argued. For the height t+1 the recursion tables can be coded by subsets of V_t. The strictness argument from the second incompleteness theorem is the usual one.
9. **Large cardinals (T §6).** I rederived §§6.1 and 6.2. Closure under λ-sequences gives the correct V_{λ+1}. Closure below μ gives the correct V_μ, so λ is measurable outside and s(λ) < μ. Each comparison needs two pointwise reflections, and both are legal.
10. **Exact structural reflection (T §6.3).** I compared it with the corrected paper of Bagaria and Lücke. Definition 1.6 and Theorem 1.7 say what T uses. Upward correctness for Π₂ formulas is the same as downward passage of true Σ₂ statements, which is the direction needed. K §5 uses the same theorem for n = 1, correctly.
11. **Small case.** With a script of my own I computed the classical table of size 32, deleted the label 1, and confirmed the preorder rule, the four witnesses 17, 13, 3, 2, and the interval test for 17. I also confirmed the transport law R (2) for all pairs of rows there. This tests the algebra only.

**Attempts to break it.** I looked for a use of I as an absolute notion, for u⁺ or N or X_\* named on both sides of (2), for homogeneity used below a master, and for a stopping rank that is too low. I found none. I also asked whether the closure of B_t in T_\* could be contradictory. It would be, if some enumeration of B_t in type t were definable over V_{s(t)} from t, B_t and members of B_t: the diagonal set would be definable and outside B_t. In the forced model homogeneity rules this out. See finding 1.

## Not checked

- L, its audit, and B were read only in part: L §3, the start of L §4 and most of L §§6B to 6D, and B §§2 to 6, 8 and 10.2. The finite chain calculation in R §2 was read but not rederived. The selection argument and the proof in PA for all formula codes are taken on trust. They are the main assumption of this verdict.
- D was read in full, but only §§2, 3, 4, 8.1 and 10.3 were checked for use here. D §§5 to 7, 9 and 11 are not needed.
- Hu §§15 and 16 were looked up. Their statements match the use made of them. Hu §§5 to 9 and 14 were not read. Hu's text is a preprint, not a published theorem.
- K §3, the part on the measure, and K §6 beyond the name codes are not used for T_s or T_\*. I read them without a full check. T_measure is therefore not covered by the verdict.
- The sources by Tsaprounis and Friedman were not looked up. They serve for conventions and related work only. Corollary 8.5 of Bagaria and Lücke, used in K §5 for the arrow from huge to ESR, was looked up but its proof was not checked.
- No other report on this claim was read. I saw the verdict lines of four summaries about earlier steps of the chain, and the opening of the one on T⁺.

## Findings

1. Place: T §4, definition of P_\*, and T §6, last sentence.
   Grade: minor.
   Problem: the upper comparisons are for T_s only. The note says so in one sentence, but the reason is useful and is missing. The closure of B_t under definability over V_{s(t)} excludes every well-order of the subsets of V_t that is definable there from t, B_t and members of B_t. Otherwise the least enumeration of B_t would give a definable diagonal set outside B_t. So the direct argument of §6.2 does not produce the families.
   Repair: state this consequence, and say that the only upper comparison for T_\* goes through F itself.
2. Place: T, Result, and the row for T_\* on the principle page.
   Grade: minor.
   Problem: strictness is proved for T_s over T_i, T_ω^rank, T_1^rank and T_deep. T_\* is only shown to be at least as strong as T_s. No comparison is given with bounds outside this line, such as the canonical model theory listed on the page. "Strongest" should be read in this limited sense.
   Repair: one clause in the Result section.
3. Place: T §2.2, last lines, and T §2.3, item 2.
   Grade: minor.
   Problem: the formula for I differs in the success case and in the no-success case. In the first it has the parameter y_\*, in the second it has none. The later formulas inherit this split. It is harmless, since each case uses fixed formulas, but the proof in PA has to treat both, with closure costs for both.
   Repair: one formula with a flag as a further old parameter, written out.
4. Place: K §3, first list, used in T (2).
   Grade: minor.
   Problem: the endpoint comparison is given as a list of changes to two other files. The comparison itself is never restated for input cells equal to 𝔡. A reader has to rerun R §3, as in item 1 above.
   Repair: restate the comparison with "below or equal to 𝔡" and mark the lines that change.
5. Place: T §1, notation.
   Grade: minor.
   Problem: T_s also names a different theory in D, about super A₂ cardinals. The note warns of this, but the two files cite each other.
   Repair: a different name.

## What the result depends on

- [F-full-rank.md](../results/f/columns-and-reflection/F-full-rank.md), draft. Two readers of one vendor read it, and both say "holds as written" under the same assumption ([summary](2026-12-31-claude-f-lower-t-plus-summary.md)).
- [F-super-A2.md](../results/f/exact-structural-reflection/F-super-A2.md), §§2 to 4, 8.1 and 10.3, draft.
- [F-bounded-embedding.md](../results/f/exact-structural-reflection/F-bounded-embedding.md), draft ([summary](2026-12-31-claude-f-lower-bounded-embedding-summary.md)).
- [F-two-copies-Mahlo.md](../results/f/full-domain-triples/drafts/F-two-copies-Mahlo.md) with [its audit](../results/f/full-domain-triples/reports/F-lower-bound-audit.md), draft. Repairs are asked for in its first part ([summary](2026-12-31-claude-f-lower-two-copies-columns-summary.md)).
- Hu's preprint, for the label calculus and the collapse iteration.

Sections 5 and 6 of T are ordinary ZFC arguments and do not depend on this chain.

## Confidence

About 90 percent that T and K are correct for T_s and T_\* given the imports. About 95 percent for the comparisons in T §§5 and 6. My confidence in the full implication from F is lower, about 75 percent, because it rests on the draft chain and on the uniform proof in PA, which I did not verify end to end.

What would change the verdict: a flaw in the comparison of R §3 when the input cell is 𝔡 itself, a failure of prefix homogeneity for Hu's iteration at some coordinate, or a place where a formula used in (2) depends on data that is not fixed by u⁺.
