# Report: Inner Moves for a fixed n (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/laver/inner-moves/inner-moves-fixed-n.md), read before it was committed (git blob a5d54c3c508a, on top of commit e1f89bf68d8d). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that took no part in the note and did not see another report on it
other vendor: no. Reader and writer are the same model, so they can share blind spots
claim: Over ZFC, for each n ≥ 3 the theory T_{n-3} proves I(n), so ZFC proves I(3) (Theorem A). If T_{n-3} is consistent, ZFC + I(n) proves Con(T_m) for no m ≥ n-3 (Corollary A). For n ≥ 4, I(n) follows from a theory S_n whose consistency T_{n-3} proves (Theorem B), so if T_{n-3} is consistent, ZFC + I(n) does not prove Con(S_n) (Corollary B).
verdict: holds as written

The verdict covers Theorems A and B and Corollaries A and B. It rests on "Inner Moves" (IM), sections 1, 3 and 4. Section 5 and the sketch in section 6, item 5, are marked by the note as unproved. They are not part of the verdict. The findings below are optional improvements, not gaps.

## Checked

**The count of requests.** I compared it with the wording of rule 2. Requests for block i are made at the stages l with i+2 ≤ l < n-1, which are n-3-i stages. The last block, i = n-3, has none. The table is right.

**Theorem A.**

* *The last block.* Rule 2 asks that the domain of f_a meets X_{i+2}. It does not ask that a member moves anything, so a family with only the empty map is allowed. Preservation is then trivial.
* *The bounds on names.* For i = n-4 the name is below the successor of κ_{n-3}, which is b_{n-2} = b_{i+2}. For i = n-3 it is below b_{n-2}, and only "below b_{n-1}" is needed. For i ≤ n-5, κ_{i+2} is a limit cardinal by IM, Lemma 2, whether or not i+2 is the last index.
* *The smallest case, n = 3.* The chain is one ordinal and needs no hypothesis. The only name enters at l = 1, so it is in X_2, as rule 2 asks. No request is ever made.
* *The size rule.* The five items are at most those counted in IM, so the bound is unchanged.

**Corollary A.** A chain of length m contains one of length n-3, and this step is provable in T_{n-3}. The use of the second incompleteness theorem is right. For n = 3 the hypothesis is the consistency of ZFC.

**Theorem B (a).**

* *No circle in the definitions.* The labels and K are defined on all ordinals before any family is chosen. So U and the family for block n-4 may speak about K.
* *The only member in X_{n-2}.* I went through all five items for the step from X_{n-3} to X_{n-2}. Old letters, values and witnesses are at most λ. Answers to requests made at l = n-3 belong to blocks i ≤ n-5, so they are below κ⁺ ≤ λ. The index of a triple with last entry λ is at least λ, because e maps λ onto L_λ. So each member letter is at least λ+1. The name and the record λ⁺ are not members. Only the empty member is left. For n = 4 the step is from X_1 to X_2, and there are no requests at l = 1.
* *Unwanted members in X_{n-1}.* Witnesses for rejected words may bring further members into X_{n-1}. They do no harm: every member of the family preserves K for all words over κ and its input, and no request is made at stage n-1.
* *The answer survives the restriction.* The answer r is in X_{n-1} and x is in X_{n-2}, so y is in X_n, and the pair stays in f_r.
* *Order of the extended map.* x ≥ κ and y > x, so the map with the identity below κ is strictly increasing and sends words to words.

**Theorem B (b).**

* *Cutting λ down.* The argument of IM, Lemma 3(a), needs only that κ is a cardinal, that j is the identity on L_κ, and that λ is a cardinal of L. All three hold. λ' is a limit of cardinals of L.
* *U(κ, μ_1).* The set t is a constructible subset of L_{μ_1}, of size at most κ, so it is in L_{μ_1}. For a word w over κ and x, j(w) is w with x replaced by j(x). So j(x) is a witness in L_λ. The parameters are in L_{μ_1}, and L_{μ_1} ≺ L_λ gives a witness below μ_1. I looked for a slip at x = κ and at x just below μ_1 and found none. The bound y < μ_1 comes from elementarity, not from j(x), which is at least μ_1.
* *Pulling back.* The displayed statement has the parameters j(κ) and κ_{n-5}, both in the range of j. Its pull-back has κ and κ_{n-5}. The indices are right: κ_0, ..., κ_{n-5}, κ' is a chain of length n-4. For n = 4 the clause about κ_{n-5} is absent, and κ' is only an uncountable cardinal.
* *The model.* μ_1 is inaccessible in L and above κ, so L_{μ_1} satisfies ZFC + V = L and computes K below κ and the chain correctly.

**Corollary B.** The step from "T_{n-3} is consistent" to "S_n is consistent" uses only that a refutation is found by a finite search. It is right.

**Small cases by computer.** The note has no script. I ran the script of IM, and it printed what IM reports. I then wrote a throwaway script, not kept in the repository, that builds the stages as in the proofs on finite chains and tests all three rules with the checker of IM.

* n = 3, with a chain of 13 letters, random maps below b_1 and a family with only the empty map: 3000 random cases with d = 2 and 150 with d = 3 passed.
* n = 4, d = 2, with one-point maps chosen by the property in U on a finite block: of 400 random cases 316 passed. In the other 84 the finite block had no y for a requested x, so the hypothesis U failed. X_2 always held only the empty member. No case brought an unwanted member into X_3, so that point was checked only on paper.
* In a first run 2 of 400 cases failed, because the checker computes the greedy set again on the restricted chain. The proof restricts the old K instead. With the restricted K nothing failed. This is a property of the checker, not an error in the note.

These runs test the bookkeeping of the stages. They do not test the set theory.

## Not checked

* IM, Theorem 2 (the lower bound), which the note does not use.
* Section 5 and the sketch that S_4 proves Con(ZFC), beyond a reading for plausibility. In that sketch x is the largest letter that is available, so the coded formulas have to be bounded by x itself. I found no obstacle. As the note says, the coding is not written.
* The remark in section 6, item 2, that one approach to I(4) in ZFC fails. I tried a counting argument with few K-types and stationary sets and met the same obstacle. I did not settle I(4).

No literature is cited in the note, and I looked nothing up.

## Findings

None of these affects a proof.

1. Place: section 2, case n = 3.
   Problem: none. The statement can be stronger.
   Repair (optional): I(3) needs no set theory. Take a finite chain with b_0 < b_1 < q < q' < a < b_2 < b_3, where a carries q ↦ q', all other maps are empty, and K is the greedy set of all words on this chain. The stages of the proof then give I(3) with its size rule. So a weak arithmetic suffices. IM, Proposition 1, already has this idea, but without the size rule.
2. Place: section 5, item 1, "is evaluated correctly on X_l only if about k further stages are present".
   Problem: "only if" says more than is shown. The proof in IM uses about k further stages. That they are needed is not proved.
   Repair: write "the argument of IM evaluates it correctly on X_l if about k further stages are present".
3. Place: section 2, restriction, or section 4, last line of part (a).
   Problem: a reader who tests the construction may compute K again on the restricted chain, and then rule 1 can fail.
   Repair (optional): say that K is the old set restricted to words over X_n.
4. Place: section 6, item 6, "no second reader has read this note".
   Problem: this is out of date once the reports are linked.
   Repair: update it together with the status line.

## What the result depends on

* [Inner Moves](../../results/laver/inner-moves/README.md): the principle, Lemmas 1 to 3 with the remark after Lemma 1, and the proof of Theorem 1. Status there: checked by a second reader, the same model as the writer. I read these parts again for this report and found no error.
