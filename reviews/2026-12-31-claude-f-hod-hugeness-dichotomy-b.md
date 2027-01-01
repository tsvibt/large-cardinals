# Report: F and the HOD Hypothesis, soundness for superhuge cardinals or for a theory where the hypothesis fails

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/f/hod-and-hugeness/README.md](../results/f/hod-and-hugeness/README.md) at commit f06dc310cabe. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: T_\* together with the HOD Hypothesis proves that there is a transitive set model of ZFC with a proper class of superhuge cardinals. Hence PA + F proves that uniform Σ⁰₁ reflection holds for one of two theories, without saying which: ZFC with a proper class of superhuge cardinals, or T_\* with the failure of the HOD Hypothesis.
verdict: holds as written

The verdict covers sections 1 to 4, which hold the whole argument for this claim. The first sentence of the claim is a theorem of ZFC plus stated axioms, and its proof uses only published theorems. The second sentence is conditional. It assumes that PA + F proves R(T_\*), which rests on a chain of drafts. I found 0 errors, 0 gaps and 4 minor points.

## The claim in my words

HOD is the class of hereditarily ordinal-definable sets. The HOD Hypothesis, HH, says that arbitrarily large regular cardinals are not ω-strongly measurable in HOD. R(T) is the arithmetic sentence "every Σ⁰₁ sentence provable in T is true".

For an inaccessible t, let s(t) be the least inaccessible c > t with V_t ≺ V_c. T_\* is ZFC plus one sentence. It gives arbitrarily large inaccessible a, each with arbitrarily large inaccessible b > a, such that:

- one map is elementary from V_b into V_d for unboundedly many extendible d, and sends its critical point a to b;
- there are families B_a and B_b of subsets of V_a and V_b. Each contains every subset of V_t that is definable over V_{s(t)} from t, B_t and members of B_t;
- each x in V_b is hit by some J from B_a to B_b. J sends its critical point r to a. It carries truth in V_{s(a)} about a, B_a and members of B_a to truth in V_{s(b)} about b, B_b and their images.

The first statement says: if T_\* and HH hold, then HOD computed in V_a is a model of ZFC with a proper class of superhuge cardinals. The second statement is a consequence about proofs. T_\* can split into the case HH and the case not HH, so a false Σ⁰₁ theorem from each of the two theories would give one false theorem of T_\*.

## Checked

1. **The input from T_\*** (section 1). I compared clauses 1 to 3 with the definitions of Φ, P_s and P_\* in [the lower paper](../results/f/columns-and-reflection/F-truth-above-the-image.md), sections 1 and 4, and in [the full-rank paper](../results/f/columns-and-reflection/F-full-rank.md), section 6. They follow. The families may depend on the pair (a,b), and the proof uses one pair at a time.
2. **Correctness of V_a.** The map of clause 1 gives V_a ≺ V_b. Applying the map to this inclusion, for each formula code, gives V_b ≺ V_d. With d extendible, V_a is Σ₃-correct. I rederived Σ₃-correctness of extendible cardinals from their supercompactness. Finding 1 concerns the next sentence of the text.
3. **HH reaches the ranks.** The test "singular cardinals above δ are singular in HOD, with the right successor" is Π₃ in δ. I recounted the quantifiers: being ordinal definable is Σ₂, so the absence of an ordinal-definable map is Π₂, and failure of the test is Σ₃. So the test passes from V to V_a. It then passes to both larger ranks by elementarity. Theorem 19 is applied in V and again inside each rank, each time with an extendible δ of that model.
4. **Agreement lemma (5).** I did both directions. N₀ ⊆ N₁ holds because definitions over a V_α use the same V_α in both ranks. For the converse, X lies in W₀ because its rank is at most a. The captured preimage X̄ has rank below δ. Its image is bounded below a since a is regular and the set has size less than δ. Then X̄ is computed in N₀ from the restricted map and a bounded piece of X. No comparison of W₀ with W₁ beyond V_a is used, and none is available.
5. **Step 1.** The first missing member of N_i ∩ V_{t+1} is definable over W_i from t and B_t alone. This deals with ordinal parameters of any size. Both parameters of the definition are allowed in clause 2. A map J that covers α has critical point above α, because it has no value in [r,a).
6. **The map (6).** The source is V_{a+1} of N₀ by definition and of N₁ by (5). Membership in HOD and satisfaction in the two sets are formulas over W₀ and W₁ with parameter a or b, so (3) gives elementarity for all formula codes at once.
7. **Step 2.** The code C is a subset of V_a in N, so j(C) is defined. The map j fixes each x in V_{ā+1}, because ā < δ ≤ α < r. The fiber of j(C) at x is π_t(j̄(x)). Since π_t is one-to-one and lies in N, N recovers j̄, and then j = π(j̄) lies in N. The step never uses j as an element of N before this is proved.
8. **Step 3.** The seed j″a lies in N, is bounded in b and has order type a = j(r). The ultrafilter on sets of order type r is r-complete, fine and normal. Each regressive function and each short sequence has a code inside V_{a+1} of N. This is the standard criterion for r to be huge with target a. For each β < a the target a lies above β. So N sees a target above β for r, and N_\* ≺ N gives one inside N_\*. The cardinal r stays the same while β varies, so r is superhuge in N_\*. Since r > α and α < a was arbitrary, there is a proper class.
9. **The model.** N_\* is HOD of V_a, a transitive set model of ZFC because a is inaccessible.
10. **Section 4.** Inside T_\* + HH, a proof in S of a Σ⁰₁ sentence gives its truth, since the model is transitive and has the true numbers. This is one uniform theorem, so it also covers nonstandard proof codes in PA. Two failures of reflection, one on each side, give T_\* ⊢ σ ∨ τ with both false. The case split is classical logic in PA. Formula (7) follows.
11. **The finite statement.** The form of F in section 1 agrees with the [principle page](../principles/f.md).

**Attempts to break it.** I looked for a tacit use of W₀ ≺ W₁, for J applied outside B_a, for a superhuge witness whose critical point changes with the target, and for a place where HH in the outer universe is used as HH in a model. I found none. I also asked whether the families force a conflict with HH. They give |HOD ∩ V_{a+1}| ≤ a, so HOD computes the successor of a too small. This is no conflict that I can see, because the test in Theorem 19 speaks of singular cardinals only and a is regular.

**Verified independently.** A script of mine computed the classical table of size 32 and deleted the label 1. The order rule holds on the other 31 labels. Rows 17, 13, 3, 2 serve the four triples, and row 17 keeps every level below 2 at level 2 or less, hence below 4.

**Looked up.** Woodin, Davis and Rodríguez, *The HOD Dichotomy*, in the [arXiv version](https://arxiv.org/abs/1605.00613): Definitions 9, 11 and 15 and Theorems 19, 21 and 22 with their proofs. They say what the text uses. The numbers agree. The address given in the text did not answer.

## Not checked

- **PA + F proves R(T_\*).** I read the lower paper in full for its definitions, but I did not review its proof. I took it from the [summary of two reports](2026-12-31-claude-f-lower-t-star-summary.md), which is itself conditional on earlier drafts. The papers on the endpoint (K) and on the iteration (D) I did not read.
- Sections 5 and 6 and the matching parts of section 7: the criterion in ZF with a stationary partition, and the theory Z. They are not part of this claim. I read them once without checking them.
- The book of Kanamori, for the number of the cited proposition and for the ultrafilter criterion of hugeness. I know both facts as standard.
- No part is checked in Lean.

After forming my verdict I opened the start of one earlier report on the lower paper. I did not look for or read any other report on this claim.

## Findings

All four are minor.

1. Place: section 1, "Locating the HOD Hypothesis", the sentence "Hence V_a sees a proper class of extendibles".
   Problem: Σ₃-correctness of V_a does not give this by itself. "There is an extendible above α" is an existential statement over a Π₃ one, so it is Σ₄.
   Repair: use the elementary inclusion that was just proved. Take extendible d < d′, both as in clause 1, with d > α. Then V_{d′} is Σ₃-correct, so it sees d as extendible. V_a ≺ V_{d′} gives an extendible above α inside V_a. Σ₃-correctness of V_a then makes it extendible in V.
2. Place: the paragraph after (2), "would entail arithmetic soundness", and the short form "arithmetically sound" used for this claim elsewhere.
   Problem: what is proved is R, truth of provable Σ⁰₁ sentences. Arithmetic soundness usually means truth of all provable arithmetic sentences, which is much more.
   Repair: write "Σ⁰₁ soundness".
3. Place: "unconditional disjunction", before (2).
   Problem: the word can be read as "proved without assumptions". The status paragraph says that (2) depends on the unverified earlier chain. Only (1) is free of that chain.
   Repair: say that the disjunction needs no hypothesis about HOD, and name the dependence on the lower paper there.
4. Place: citations in sections 1 and 3.
   Problem: the cited paper calls HH the "HOD Conjecture" (Definition 11), and the text does not say so. Section 3, step 3, calls its conditions "the usual huge ultrafilter conditions" with no reference.
   Repair: one clause for the name, and one reference for the criterion.

## What the result depends on

- [F-truth-above-the-image.md](../results/f/columns-and-reflection/F-truth-above-the-image.md), for R(T_\*) from F: draft. Two reports say "holds as written", assuming the earlier chain.
- Through it, [F-full-rank.md](../results/f/columns-and-reflection/F-full-rank.md), [F-coverage-and-endpoint.md](../results/f/columns-and-reflection/F-coverage-and-endpoint.md) and [F-super-A2.md](../results/f/exact-structural-reflection/F-super-A2.md), with their own sources: drafts.
- Statement (1) depends on none of these proofs. It uses only the definition of T_\* and the published theorems named above.

## Confidence

About 95 percent for (1), and for the step from R(T_\*) to the disjunction. I give no number for the earlier chain, which I did not review.

What would change it: an error in the agreement lemma (5), or in the use of Theorem 21 inside V_{s(a)} and V_{s(b)}. Those two carry the argument. For (2), a failure in the proof of R(T_\*) from F would remove the conclusion and leave (1) standing.

## Status

I changed no status line, no principle page and no proof. A later job can set the status and should name the draft that (2) rests on.
