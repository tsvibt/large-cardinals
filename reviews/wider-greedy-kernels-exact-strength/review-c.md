# Report: Greedy kernels on a countable order, and the exact strength of Greedy Words (reader c, the revised text)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/vopenka/greedy-kernels/README.md) at commit c0e60cebe753. The SHA-256 of the text I read begins with c87506269528. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6); the repairs by a separate job of the same model
reader: Anthropic Claude (claude-opus-5-6), a third run. It wrote no part of the text it read, and it opened reports a and b only after it had its own verdict. It made the small additions listed in section 11 of the note afterwards
other vendor: no. The writer, the reviser and all three readers are the same model, so they can share blind spots
claim: (Theorem 1) ZFC proves, for every m ≥ 1, that GK_m holds if and only if U_m is consistent, where U_m is GBC with greedy kernels for class graphs on Ord^d for each standard d, the class Vopěnka principle, and at least m−1 Vopěnka cardinals. (Corollary 2) The place of GK_m strictly between "ZFC, the Vopěnka scheme and m−1 Vopěnka cardinals" and "ZFC and m Vopěnka cardinals". (Corollary 3) The same for Greedy Words, GW_m
verdict: holds as written

| part | verdict |
|---|---|
| Section 4, steps (i) to (vii) | holds as written |
| Lemma 4, Lemma 5 and the direction from GK_m to Con(U_m) | holds as written |
| Lemma 6, which is new, and the direction from Con(U_m) to GK_m | holds as written |
| Corollary 2, both parts | holds as written |
| Corollary 3 | holds as written, assuming the equivalence of GW_m with the countable form, which I did not read again |
| Section 9, item 1 | could not be checked: it is a sketch and claims no proof |

## Checked: Lemma 6

Work in GBC with the class Vopěnka principle.

- **Step 1.** The λ that fail form a class, since "there are θ and j" ranges over sets. If they were bounded there would be a λ₀. The structures for different λ are different. The case θ < λ is excluded because j(θ) would be an ordinal below θ. This is right for every λ, limit or not, since being an ordinal is absolute for transitive structures.
- **Step 2.** The map is taken on V_{λ+1}, and λ+1 ≥ λ₀. The cofinal function h is a subset of V_λ, because λ is a limit, so it is a member of V_{λ+1}. If all ordinals below λ are fixed, then j(h) = h. "h is cofinal in λ" has bounded quantifiers, so h is cofinal in j(λ), and j(λ) = λ. This contradicts j(λ) = η > λ. Finding 1 is about the last sentence.
- **Step 3.** F is defined at every singular λ ≥ λ₀. The function b is a class. The sequence γ_n is a class function on ω, because "there is a finite sequence of least choices" ranges over sets. Its supremum has cofinality ω and is above ω, so F is defined there. From κ < γ_n follows b(κ) < γ_{n+1} ≤ γ, while γ itself lies in the class whose supremum is b(κ). No stationary class and no pressing-down lemma is used. The quantifier order is right: the contradiction is with "for every κ the class is bounded".
- **Step 4.** λ is a limit, so V_λ computes V_{λ'} for λ' < λ, and the restriction is elementary. I read the proof of Lemma 1 of [Hamkins](https://arxiv.org/pdf/1606.03778#page=2) line by line. It works with two predicates in place of one. The least failing α exists, because the property is a class. The witnesses for all β < α lie in one V by Replacement. Kunen's theorem is applied to a set map on V_{δ+2}. Findings 2 and 3 are about this step.
- **Step 5.** β+1 is a member of C below λ, so below j(κ). The statement "C has a member below κ" has κ as its only parameter. So C has a member below κ, and κ > β.

I tried to break it at the smallest places: λ₀ = 0, β far above the first critical points, empty A, values κ with an empty class (then b(κ) is 0), and singular ordinals that are not cardinals. All are harmless.

**How it is used.** The relation R has a standard number of arguments and is a class of tuples. The same c serves for every t ≥ c, as "good" demands. For a Vopěnka cardinal δ of the model, Lemma 6 is one sentence proved from finitely many axioms. So it holds in the set model on V_δ with all its subsets. The trace of R on δ is a class there even if parameters of R lie above δ. The values of f stay below δ.

## Checked: the rest

- **Section 1.** All hand examples.
- **Section 4.** (i): words with first coordinate at most α have no arrows. (iv): the truth of each gate is an induction on a finite list with the S_r already fixed, so there is no circle. The guard comes out right for the negated recursive atom. (vii): both halves and the bound on components. Each jump has all its arguments in its domain.
- **Lemma 4.** The parameters and arguments of atoms with A and E lie below b ≤ α. Calls inside one stage go to an earlier phase or an earlier word. In the last clause a smaller word v < w can have coordinates above c. The closure of c under least reasons is what brings v below c, and the text takes care of this. K_e is defined from A and E, and A and E are defined from bounded kernels only, so there is no circle.
- **The model.** Every axiom of GBC, the map o onto the ordinals, Rec_d for standard d, and the passage from jumps to sets.
- **Lemma 5.** The order of exclusions (finite, successor, ω, singular, not a strong limit), then elementarity. η' = g(γ) is different from γ, and the list has no repetitions.
- **Corollary 2.** Both uses of the second incompleteness theorem, with the consistency hypotheses in the right place. The truth class also makes axioms of nonstandard length true.
- **The remark in section 3** that the schemes of kernels and of recursions agree as wholes, in both directions.
- **The remark in section 8** that one kernel on L² gives truth for all formulas: put the number of the formula first and the code of the assignment second.

**A mechanical check.** I wrote a short script, which is not in this repository. It tested the last remark on 150 random lists of 8 formulas in two variables on 3 points (10800 truth values). It also tested step (iv) for an index in L² on 60 random instances on 5 points, where the recursive call goes to an arbitrary earlier index (7500 values). There was no disagreement. Finite orders are well-founded, so this tests the arrows only.

## The earlier reports

Every named gap is closed in the present text.

| finding | closed by |
|---|---|
| a1, the pressing-down lemma for classes | Lemma 6, step 3. I saw the step in the printed proof, in (2)⇒(3). On this point report a is right and report b missed it |
| a2, segments below a Vopěnka cardinal | section 6, "The other segments" |
| a3, A(α) at the same stage | "written out by its definition" in Lemma 4 |
| a4, standard n | J(Ord) and the sentence on n ≤ 4 in Lemma 5 |
| a5, the Σ⁰₁ step | section 7, part 2 |
| b1, b2, b3, b4 | sections 1, 4 (vii), 3 and 7 |

## Not checked

- The equivalence of GW_m with the countable form. I compared the two statements of the condition and took the proof from its [summary of two reports](../2026-12-31-claude-gw-equivalent-forms-summary.md).
- Section 9, items 1 to 3, the size bound mentioned in section 2, and whether the exact value is new.
- The proofs of Kunen's theorem, completeness, compactness and the incompleteness theorem.
- The paper of Gitman, Hamkins and Karagila beyond its abstract page, through an automated summary. Only the reason for writing Lemma 6 rests on it, not the lemma. The paper of Gitman and Hamkins was not opened.

## Findings

All are minor. None is a gap in the sense of a step that could fail.

1. Place: Lemma 6, step 2, "Restrict j to V_λ".
   Problem: it is not said why the restriction is elementary into the structure on V_η.
   Repair: V_λ is the largest member of V_{λ+1} under inclusion, so it goes to V_η. Added to the note.
2. Place: Lemma 6, step 4.
   Problem: an A-extendible κ is by definition a cardinal, and this is not said.
   Repair: one sentence. Added to the note.
3. Place: the proof of Lemma 1 in the cited paper.
   Problem: from "α is not closed under j" the paper takes β < α with α < j(β). Only α ≤ j(β) follows.
   Repair: this is enough, because j(β) < j(h(κ)). A remark was added to the note.

## What the result depends on

- Theorem 1 and Corollary 2: Lemma 1 of Hamkins, which I read, and standard theorems. Nothing else in this repository.
- Corollary 3: also the first theorem of [quantifiers.md](../../results/vopenka/greedy-words-swaps/quantifiers.md), for each fixed m. Status: checked by a second reader, the same model.
