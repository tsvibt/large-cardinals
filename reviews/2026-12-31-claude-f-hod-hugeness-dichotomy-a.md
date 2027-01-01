# Report: How close is F to reflection for a huge cardinal? (sections 1 to 4)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/f/hod-and-hugeness/README.md](../results/f/hod-and-hugeness/README.md) at commit f06dc310cabe. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: T_\* with the HOD Hypothesis proves that there is a transitive set model of ZFC with a proper class of superhuge cardinals. So PA with F proves R(ZFC + a proper class of superhuge cardinals) or R(T_\* + the HOD Hypothesis fails), without saying which, if PA with F proves R(T_\*).
verdict: holds as written

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

Count: 0 errors, 0 gaps, 4 minor points. The verdict covers statements (1), (2) and (7), that is, sections 1 to 4. It assumes the draft result PA + F ⊢ R(T_\*), which I did not check, and the published theorems named below.

## The claim as I understood it

R(T) says that every Σ⁰₁ sentence proved by T is true. HH, the HOD Hypothesis, says that there are arbitrarily large regular cardinals that are not ω-strongly measurable in HOD. T_\* is ZFC plus: for arbitrarily large a, and for each such a arbitrarily large b > a, both inaccessible,

- one map is elementary from V_b to V_d for unboundedly many extendible d, with critical point a sent to b;
- there are families B_a and B_b of subsets of V_a and V_b, closed under definability over the higher ranks V_{s(a)} and V_{s(b)}, and for every x in B_b a map from B_a to B_b that hits x and preserves truth in those higher ranks.

There are two statements.

1. In ZFC, T_\* + HH gives a transitive set that models ZFC with a proper class of superhuge cardinals. The set is HOD as computed in V_a.
2. In PA, R(T_\*) implies R(S) or R(T_\* + not HH), where S is ZFC with a proper class of superhuge cardinals. With the earlier chain for F, PA + F proves the same disjunction.

"Arithmetically sound" here means true on Σ⁰₁ sentences only. The disjunction does not say which side holds.

## Read

- The whole result file. Sections 1 to 4 line by line. Sections 5 to 7 once, without judging them: the claim does not use them.
- The definitions of T(P), P_s, P_\* and T_\* in [F-truth-above-the-image.md](../results/f/columns-and-reflection/F-truth-above-the-image.md), sections 1 and 4, and of Φ in [F-full-rank.md](../results/f/columns-and-reflection/F-full-rank.md), section 6. I compared them with clauses 1 to 3 of the result file.
- The paper of Woodin, Davis and Rodríguez in its [arXiv version](https://arxiv.org/pdf/1605.00613): Definitions 9, 11 and 15, and Theorems 19, 21 and 22 with their proofs.
- [Osiński's dissertation](https://jonathanosinski.github.io/dissertation.pdf#page=53), section 1.3, for the theorem that extendible cardinals are in C⁽³⁾ (credited there to Kanamori, Proposition 23.15).

## Checked

**Clauses 1 to 3 against T_\*.** They follow from the definitions. A map that hits x in V_b has its preimage in V_a, because membership in V_a is a test over V_{s(a)} with parameter a.

**Where HH holds.**

- V_a ≺ V_b ≺ V_d follows from the single map as described. With V_d ≺_{Σ₃} V this gives V_a ≺_{Σ₃} V.
- "δ is extendible" is Π₃.
- For extendible δ, Theorem 19 makes HH equivalent to correctness about singular cardinals and their successors above δ. I recounted the quantifiers: a failure is Σ₃, so the test is Π₃ and passes down to V_a.
- V_a is a model of ZFC with δ extendible, so Theorem 19 applied inside V_a gives HH there. Elementarity carries it to V_{s(a)} and V_{s(b)}.

**Agreement lemma (5).**

- N₀ ⊆ N₁ holds because a definition over a rank below s(a) is the same definition in the larger rank.
- For the other direction, N₀ and N₁ have the same part below rank a, so each X ∩ V_t with t < a is in N₀.
- The image of N₀ ∩ V_ā has size below δ < a, so it is bounded below a by regularity. The formula for the preimage X̄ uses only sets in N₀.
- X̄ has rank below τ̄, so (4) returns X to N₀.
- The case s(a) = b causes no trouble. Only W₀ uses the map (4) here, and W₀ is a model of ZFC containing V_{a+1}.

**Theorem 21 in the two ranks.** W₀ and W₁ are models of ZFC in which δ is extendible and HH holds. N_i is the HOD of W_i, a definable class of it. The theorem is applied inside W_i, within its hypotheses. Statement (4) is what it gives.

**Step 1.** The first member of N_i ∩ V_{t+1} outside B_t would be definable over W_i from t and B_t. The closure clause excludes that. The order of HOD needs no parameter, so the ordinals in the HOD definitions do no harm.

**The map j in (6).**

- Its domain is inside B_a by step 1, and equals V_{a+1} of N₁ by (5).
- Its values lie in N₁ and it is elementary, both by (3), since N₀ ∩ V_{a+1} is definable over W₀ from a.
- Every formula code is covered, because relativization turns a code into a code.
- If α < a is in the range of the map on V_a, then α lies below the critical point r. So r can be taken above any α < a.

**Step 2, j ∈ N₁.**

- C is a subset of V_a of N, because ā + 1 < δ < a and a is a limit.
- C ∈ N, because π_s ∈ N. So j(C) is defined.
- j fixes every element of V_{ā+1} of N, since ā + 1 < r.
- The fiber of j(C) at x is j(π_s(x)) = π_t(j̄(x)). As π_t is one-to-one and in N, N recovers j̄. Its rank is below τ̄, so j = π(j̄) ∈ N.
- This differs from the published proof of Theorem 22, which moves the map itself. The change is needed at successor ranks and it is correct.

**Step 3.**

- I and all its subsets in N are in the domain of j. The seed j″a is in N, is bounded in b, and has order type a = j(r).
- I checked the ultrafilter property, fineness, r-completeness and normality. Each coded object is a subset of V_a.
- The result is the standard measure for a huge embedding with critical point r and target a, inside N.
- For fixed r and every β < a, N sees a huge target above β. Since N_\* ≺ N and r, β ∈ N_\*, N_\* sees the same. So r is superhuge in N_\*. As r is above any given α < a, N_\* has a proper class of them.

**Section 4.** If S proves σ and T_\* + not HH proves τ, both Σ⁰₁, then T_\* proves σ or τ. On the HH side the model is transitive, so its arithmetic is the true one. Two false sentences would give one false Σ⁰₁ theorem of T_\*. The transformation of proofs is primitive recursive, also for nonstandard proofs, because σ enters T_\* only through the verified fact that S proves it and one Σ⁰₁ truth formula. Statement (7) follows, since S proves that a huge cardinal exists.

**Independent checks.**

- I reproved that an extendible cardinal is Σ₃-correct, instead of relying only on the citation.
- A short script of my own confirmed the example in section 1: in the size-32 table without the label 1, rows 17, 13, 3, 2 realize the four triples of levels 0, 1, 2, 4. Row 17 sends every level below 2 to a level below 4.

## Not checked

- PA + F ⊢ R(T_\*), and everything behind it: the interpretation, the forcing, and the translation of proofs into PA. I read the definitions in the source of T_\*, not its proof.
- Sections 5 and 6 (the small splitting criterion, the theory Z), the files F-coverage-and-endpoint.md and F-super-A2.md, and the papers of Goldberg and of Bagaria and Lücke. The claim does not need them.
- Kanamori's book was not opened. The characterization of hugeness by normal ultrafilters is used from memory.
- The address of the Woodin, Davis and Rodríguez paper given in the file did not answer. I used the arXiv version, where the theorem numbers agree.

## Findings

No error and no gap. All four points are minor.

1. Place: section 1, "Locating the HOD Hypothesis", "Hence V_a sees a proper class of extendibles".
   Problem: minor. The sentence follows the remark that "extendible" is Π₃ and that V_a is Σ₃-correct. That is not enough: "there is an extendible above α" is Σ₄.
   Repair: take two extendibles d < d′ from clause 1. V_{d′} is Σ₃-correct, so it sees d as extendible. Since V_a ≺ V_{d′}, V_a sees an extendible above each α < a.
2. Place: main conclusion, "the resulting unconditional disjunction" before (2).
   Problem: minor, wording. Statement (2) depends on the draft PA + F ⊢ R(T_\*). "Unconditional" means only that HH is not assumed. The status paragraph says this correctly.
   Repair: write "a disjunction without HH as a hypothesis, resting on the earlier draft".
3. Place: section 1, the use of Theorem 19 of Woodin, Davis and Rodríguez.
   Problem: minor, citation. The cited paper calls this statement the "HOD Conjecture" (Definition 11). The result file calls it the HOD Hypothesis and does not mention the other name. A reader who looks it up may take it for a different statement.
   Repair: one clause naming the difference.
4. Place: section 3, steps 2 and 3.
   Problem: minor, unstated facts. Step 2 uses that j is the identity on all of V_{ā+1} of N, not just on ordinals. Step 3 uses the characterization of huge cardinals by normal ultrafilters without a source.
   Repair: say that J fixes V_r pointwise by induction on rank, and cite the characterization.

## What the result depends on

- PA + F ⊢ R(T_\*), [F-truth-above-the-image.md](../results/f/columns-and-reflection/F-truth-above-the-image.md), section 4: **draft**. It rests on earlier drafts and on a preprint by Hu. Only statements (2) and (7) need it. Statement (1) and the implication from R(T_\*) do not.
- Published: Woodin, Davis and Rodríguez, Theorems 19 and 21 (looked up); extendible cardinals are in C⁽³⁾ (looked up, and reproved).

## Confidence

About 95 percent that statement (1), and the implication from R(T_\*) to the disjunction, are correct as argued. I give no figure for PA + F ⊢ R(T_\*). Three things would change the verdict: a fault in the agreement lemma (5) or in the placing of C in the domain of j, which I looked at hardest; a fault in the published Theorem 21; or a finding that the T_\* obtained from F lacks the closure of B_t under definability over V_{s(t)}, since step 1 fails without it.
