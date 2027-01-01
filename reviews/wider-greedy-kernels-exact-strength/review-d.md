# Report: Greedy kernels on a countable order, and the exact strength of Greedy Words (reader d, an attempt to break it)

Written by Claude (claude-opus-5-6) on 2027-01-01 from [results/vopenka/greedy-kernels/README.md](../../results/vopenka/greedy-kernels/README.md) at commit f3f83c37e7f5. Not peer reviewed. This is an adversarial reading in limited time: the aim was to break the claim.

writer: Anthropic Claude (claude-opus-5-6), with later additions by other runs of the same model
reader: Claude (claude-opus-5-6), a fresh run that wrote no part of the note
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: (Theorem 1) ZFC proves, for every m ≥ 1, that GK_m holds if and only if U_m is consistent. (Corollary 2) The place of GK_m strictly between "ZFC, the Vopěnka scheme and m−1 Vopěnka cardinals" and "ZFC and m Vopěnka cardinals", if the latter is consistent. (Corollary 3) The same for Greedy Words, GW_m
verdict: holds as written

I could not break it. I tried the guarded recursion on orders that are not well-founded, the bounded kernels of Lemma 4, axioms and arities that are standard only from outside, the critical points in Lemma 6, soundness against consistency in Corollary 2, and the passage between GW_m and the countable form.

The verdict covers the whole argument of sections 1 and 3 to 7 of the note, which I read step by step. It does not cover section 9, item 1, which is a sketch. Corollary 3 also rests on the first theorem of [quantifiers.md](../../results/vopenka/greedy-words-swaps/quantifiers.md). I read that proof too, but faster (see "Checked"). I formed this view before opening report c, and I did not open reports a and b. I had seen the summary first, because it states the claim.

## Checked

**The recursion, section 4, step (iv).** This was my first suspect, because the order L can be ill-founded. The only induction is on the finite list of subformulas, with the relations S_r already read off from the one kernel. So nothing is assumed about L. Every arrow goes to an earlier word, also the recursive call, which may raise the second coordinate because the index has dropped. The guard comes out right: "not S_r(i′,x′)" is kept exactly when i′ is not below i or the called word is not kept.

**Steps (i) to (iii) and (v) to (vii).** In (i), words with first coordinate between α and β may be kept or not, and this does not matter. In (v), the tags are fixed but the parameters of the tests may lie anywhere. In (vii), the jump over (c,c) needs c > 0 and p(c,0) < c. Both are given.

**Lemma 4.** Three places could fail, and none does.

- *A circle between A, E and the kernel symbols.* A and E are defined only from bounded kernels at the same or smaller first index. The full kernels are defined afterwards. An atom E(x,y) inside a bounded formula is stored at index y < b ≤ α.
- *A reason v < w with a coordinate above c.* A word below another in lexicographic order can have large later coordinates. The closure of c under the coordinates of the least reason removes this case.
- *The comparison of K_e^c with K_e.* It needs both to be in the family, so that a least difference exists. The kernel computed at the stage α = p(l_u, p(c, q̂)) is in the family, by (iv).

**The model.** All axioms of GBC, the isomorphism with the ordinals, and Rec_d. For Power Set the jump goes over (c,y) with y ≥ c, so y is in its domain, and all possible members of y are below c. The map o is strictly increasing, so o(s) ≥ s. This is what rules out an ordinal that contains every o(s).

**Lemma 5, standard and nonstandard.** Formulas of the model's own language can be nonstandard, and the numbers n and i are numbers of the model. This is harmless, because truth is one relation with three arguments and only four places are used. Inaccessibility is shown before the bijection of δ with V_δ is used, as it must be.

**Lemma 6.** Step 3 has the right order of quantifiers, and the supremum γ is singular also when λ₀ = 0. In step 2, h is a member of V_{λ+1} because λ is a limit. In step 5 the set C does force κ above β.

Step 4 cites Hamkins, Lemma 1, for "one can have j(κ) > λ′". I had no access to the paper, so I proved this step again, for 𝔙_α with the predicates A and C as in the note. Let κ be the critical point of elementary maps on 𝔙_λ for every λ > κ. Suppose that for some α > κ every elementary j : 𝔙_α → 𝔙_θ with critical point κ has j(κ) ≤ α.

1. Let S be the set of all these values j(κ). So S ⊆ α+1. Take a limit λ > α such that V_λ contains a witness for each member of S. Then S is definable in 𝔙_λ from α and κ.
2. Take j : 𝔙_λ → 𝔙_θ with critical point κ. Each ν in j(S) is i(j(κ)) for an elementary i on 𝔙_{j(α)} with critical point j(κ). The composition of i with j restricted to V_α has critical point κ and sends κ to ν. So j(S) ⊆ S.
3. Let ρ = sup S. Then j(ρ) = sup j(S) ≤ ρ, so j(ρ) = ρ. Also κ < j(κ) ≤ ρ ≤ α < λ.
4. So j restricted to V_{ρ+2} is a nontrivial elementary map of V_{ρ+2} to itself. This contradicts Kunen's theorem.

All quantifiers are over sets, so GBC proves it. The cited step is therefore right with both predicates.

**From U_m to GK_m.** One c serves for all t, as "good" asks. Maps are listed by their exact domain t+1, so H gives no extra pairs. Below a Vopěnka cardinal δ only the trace of the test on δ is used. Lemma 6 is applied to V_δ with all its subsets, and the maps have values below δ.

**Corollary 2.** Con(U_m) implies Con(T_{m−1} + VS) because U_m proves each axiom. The statement that the converse is not provable needs more, namely that U_m itself proves Con(T_{m−1} + VS). The truth class gives this, also for axioms of nonstandard length. In part 2, V_δ for the largest δ with all its subsets is a model of U_m, so T_m proves Con(U_m). No step uses soundness where only consistency is assumed.

**Corollary 3.** I compared GK_m with the closure condition in quantifiers.md, clause by clause. They agree with the two readings that the note names. I then read the proof of the equivalence.

- *From the order to GW_m.* The critical points of a stage are chosen after the letters of the stage before, so one frozen first letter can be treated as a fixed parameter. The names of the maps may lie in a higher interval, and GW_m allows that.
- *From GW_m to the order.* In the limit one keeps the stages with standard index. A rejected word keeps its first blocker, because its letters enter at the next stage. So being kept means the same in the finite scan and in the limit. The computation resets the first letter to the minimum, and the phase drops at the same time, so the target is always earlier. This is the place where the older source had a gap.

**A mechanical check.** A short script, not kept in the repository, tested step (i) on 300 random relations on 2 to 5 points. It tested step (iv) on 60 random relations on 6 points, for a recursion whose recursive call sits under a quantifier. There was no disagreement. Finite orders are well-founded, so this tests the arrows only.

## Not checked

- Section 9, item 1 (a sketch) and item 2 (open), and the remark that the exact value seems to be new.
- The remark in section 3 that the schemes of kernels and of recursions agree as wholes. I followed only the part used in Corollary 2, a recursion of length Ord for truth.
- In the proof from GW_m to the order, I did not write out a pattern list. I followed the order of the registers and the types of edges. The other forms of GW_m were not read.
- The printed proofs of Hamkins. The non-provability result of Gitman, Hamkins and Karagila was not checked. The note uses it only to explain why Lemma 6 is there.
- Kunen's theorem, completeness, compactness and the second incompleteness theorem are taken as standard.

## Findings

No error, no gap and no needed repair. There is no step that I suspect and could not settle. One optional remark:

1. Place: section 6, Lemma 6, step 4, the citation of Hamkins, Lemma 1.
   Problem: none in the mathematics. It is the only part of Theorem 1, apart from textbook theorems, that the note does not prove.
   Repair: not needed. The four steps above could be put there, and the note would then need no outside proof for this step.

## What the result depends on

- Theorem 1 and Corollary 2: standard theorems, and Lemma 1 of Hamkins, for which a proof is given above. Nothing else in this repository.
- Corollary 3: also the first theorem of [quantifiers.md](../../results/vopenka/greedy-words-swaps/quantifiers.md), for each fixed m. Status there: checked by a second reader ([summary](../2026-12-31-claude-gw-equivalent-forms-summary.md)), the same model as this reader.
