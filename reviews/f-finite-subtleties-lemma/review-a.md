# Report: The finite subtleties as one cheap sentence

Written by Anthropic Claude (claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [f-finite-subtleties-lemma.md](../../results/f/full-domain-triples/f-finite-subtleties-lemma.md), read before its first commit on top of commit 528de8b87d9b (the SHA-256 of the text begins with ff67bd02f9c6). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a, a separate job. It did not write the note and has not seen the other report
other vendor: no. Writer and reader are the same model, so this is not an independent reading
claim: Let Θ be the sentence of 𝓛 that says: for every positive number m, every m-list on κ (the ordinal height of the smaller cutoff 𝔠) has a homogeneous set that is stationary in κ, in the interpreted universe. There are fixed numbers e₀ and c₀ such that PA proves: for every table and every height H ≥ 2e₀+12, D^−_Θ closes at cost c₀ at height H (Theorem 5.1). Consequences: Theorem 6.1 (soundness with costs for 𝒜+Θ), Lemma 6.2 (𝒜+Θ proves that the constructible sets of the smaller segment satisfy "above every ordinal there is a δ that is m-subtle for every positive m"), Corollaries 6.3 to 6.5.
verdict: holds as written

For 6.3 to 6.5 the verdict assumes the standard primitive recursive translation of ZFC proofs into ZF proofs, which the note cites and does not prove. Everything assumes sections 1 to 11 of [the two-copies note](../../results/f/full-domain-triples/two-copies-uniform-proof.md), called U here as in the note. I found no error and no gap that needs a repair. Findings 1 to 4 are remarks on wording.

## Checked

I read the whole note and the whole of U, and did each step again by hand.

**Lemma 1.1 (Pair is a test).** Raising: T_r occurs only in clause 2 at a=r, as an upper bound. Covariance: the image anchor is (J(O), J▷P). All its levels are visible, because O_r ≤ P(O_r) < T_0. Clause 3 follows from the slot law: both sides are x̄ at the slot (J(T_0), JP), since (J▷P)J=JP. Clause 1 gives the image of 𝔡 under J, which is what the constant becomes. Pair does not ask O to be available, and availability of O is not used later.

**Lemma 1.2 (a late label gets a copy).** The composed witnesses exist for any increasing list O with O_r < T^0_0. I checked the strict step of U 2.1(b) for this case. The cut at T^m is legal: Q(T^m_H) < Q(E_0) ≤ Q(E_6) ≤ E_7 < s. Full qualification of z̄ at Q(O) reads positions 0 to 6 only, where Q(O) equals E. The new copy uses the same anchor as the old ones, as one test Pair for the longer tuple needs. The case m=0 works.

**Lemma 2.1 (agreement).** I looked here for a wrong direction of a comparison. Ix ⪯ I(x̄|_{T_0}) = I(Qx̄), and its extension to Q(T_0) is x̄ at the slot (Q(T_0), QP), which is Qx'. So the sign that was moved from 𝔠 can be raised to Qx' by U 7.1. Only Ix ⪯ Qx' is needed, and that is the direction that holds. Ranks: 𝒞 has rank at most 2e+7=r−1, and its instance needs Q(T_{r−1}) < s, which the witness at position r gives. Neither Q(T_r) nor the last entry of Q(T) is used.

**Corollary 2.2.** The rules of U §9 are proved from U 5.2 and 7.2, which allow other tests in the condition. Names that are dropped at a rule get the value 0 or the bottom cell. The costs depend on e and on the refutation, and not on H.

**Lemma 3.1 (descent).** Rank of Kα is R+1 and rank of C is R+2, so C can be read on columns of height H−1. In the step, J with J(Z_{R+2}) < s is in the range of C, and Kα(i+1) moves to J(Z) by covariance. Then Kα(i) holds with its last entry raised, and U 4.1 passes it. The lemma uses only covariance, raising and passing. It never uses a law about two signs or filter (L3) at height H−1. So the note is right that the change of the game in the earlier draft is not needed. With α of rank r+1, C has rank r+3 ≤ H−1.

**Section 4, in the base theory 𝒜.** I checked that the argument uses only the axioms of 𝒜.
* The facts of 4.1 need (A3) at the cells 𝔠 and 𝔡, and (A5) for formulas without 𝔠, 𝔡. Relativizing to t is harmless, since a bad row and a bisimilarity code can be cut down to a cell c' < t. For t=𝔡 the cell c' comes from (A5) applied to the statement "every label below t lies below some cell below t".
* κ < λ follows from closure under subsets.
* Of the formulas in 4.2, only Mem, Valid, Full, Update and Avoid are transferred, and none of them mentions 𝔠 or 𝔡 apart from the variable t. Hit and Section mention κ and are never transferred.
* (4.b): I did the cases ℓ>0 and ℓ=0 separately. (4.c): the bound in Update cuts g'(s) back to g(s) in both cases. (4.d): arity 0 makes every set homogeneous, so the reservoir itself is not stationary.
* The arity is a variable of 𝓛 in all four facts. So finitely many refutations are enough, also for an arity that is a nonstandard number of the interpreted universe.

**Theorem 5.1, logical skeleton.** Order of choices: first the finitely many refutations, which are formulas of 𝓛 and do not mention Pair, r or H; then e₀; then r and H. There is no circle. In step (2) the logic is: α(i) and Γ_{i+1} lead to Γ_i for a new pair, which α(i) forbids. So α(i) gives α(i+1). That is C. In step (3) the three tests α(0), Kα(m), C hold at one available full column at a fixed place, and Lemma 3.1 excludes this. The number m is not bounded by H or by the length of the chain, and need not be.

**PA.** Theorem 5.1 is Π⁰₁ once e₀ and c₀ are fixed numerals. The search for an anchor is bounded by the table. The only induction with an unbounded parameter is the one in 3.1, on a primitive recursive property. PA has to verify only finitely many fixed refutations.

**Theorem 6.1.** n(3n+5)+4(3n+4)+10+2n ≤ (n+4)(3n+7) holds for all n, and c₀ is added once, at the leaves. Using e=n for U 9.7 and e₀ for 5.1 on the same frame is allowed: labels and filters depend on H, and not on e.

**Lemma 6.2.** Finite subsets of κ in V, with their enumerations, lie in the constructible sets M of the larger segment. So a list of M is a list in V, and the homogeneous set of m+1 points lies in M although the stationary set may not. The regularity argument is right (ξ < μ < h(ξ) makes {ξ} a legal value). The last use of (A5) is for a formula without 𝔠, 𝔡, with the parameter α below 𝔠.

**Corollary 6.5.** I checked the proof that a 1-subtle κ > ω has Mahlo cardinals above each α < κ. The two cases are kept apart by the tags 0 and 1. In the regular case closure puts β into D_γ, a contradiction. In the singular case h_γ would be bounded by β.

**The definition.** "Homogeneous" in 4.2 agrees with [the definition page](../../definitions/n-ineffable-and-n-subtle.md). For a set of m+1 points it is the usual condition in the definition of m-subtle.

**Programs.** I reran [check-subtle-step.py](../../results/f/full-domain-triples/drafts/check-subtle-step.py) (49,696 instances) and [check-two-copies-uniform.py](../../results/f/full-domain-triples/check-two-copies-uniform.py). Both pass. A separate program of my own, not kept, tested three things:
* the ranks of §§1, 2 and 5 for e below 400;
* the inequality of 6.1 for n below 3000;
* (4.b) and (4.c) on random lists of arity 1 to 4 on 3 to 6 points, with one or two points above, with about 12,600 homogeneous sets larger than the arity.

It found no failure. Finite orders test the restrictions and the intersections only. They say nothing about stationary sets, columns or labels.

## Attempts to break it

* *A copy whose anchor is not available.* No step needs it to be.
* *Two copies from different anchors.* (4.c) needs one anchor for x and z together. Lemma 1.2 gives this, and the subtuple is taken only after (4.c).
* *A bad state met after an action, whose copy is not the image of the earlier copy.* α speaks of all pairs after all permitted actions, so this is covered.
* *A nonstandard arity.* The descent runs over the actual number in the table, and the arity in 𝒜 is a variable. No step is repeated outside.
* *Finite cofinality or a trivial meaning of "stationary".* No step assumes that κ is regular in V. Regularity is proved in 6.2, and only in M.

## Not checked

* The finitely many refutations were not written out as formal objects, by the writer or by me. So e₀ and c₀ are known to exist and have no value. The note says so.
* The translation of ZFC proofs into ZF proofs of the relativized sentences was taken as standard. I read the sketch in item 5 of "L3 continued" in [the audit](../../results/f/full-domain-triples/reports/F-lower-bound-audit.md) and did not verify it.
* U 10.4 (the translation of proofs by templates) was read and not written out as a program.
* No table was computed that carries a frame. I know of none that is small enough.
* No outside work was looked up. The note cites none for a step of the proof.

## Findings

All are remarks on wording. None changes a statement, a rank or a cost.

1. Place: Corollary 2.2, "with free variables u⃗, among them perhaps x⃗, x⃗'".
   Problem: the leaf for Agr_φ needs G for x⃗ and x⃗', and the corollary asks for G only for u⃗. The statement is still true. Clause 3 of Pair, with passing, gives G for x⃗'. If some x_i is not among u⃗, it can be replaced by x̄_i|_{T_0}, which is fully qualified and also paired with x'_i. In every use in §5 all these names are qualified anyway.
   Repair: none is needed. Writing "u⃗ contains x⃗ and x⃗'" would save the reader this step.
2. Place: §5, step (1), "Γ_0(x,x')" and "Bad(𝔠,x,0)".
   Problem: 𝓛 has no constant 0. What is meant is a name i with value 0.
   Repair: say that the true test Zero(i) is added to the condition before 2.2 is used, as U 9.4 does in its step for α(0).
3. Place: Lemma 6.2, "the set C∖β is a club, so A∩C has elements above β".
   Problem: C∖β may contain β itself. Unboundedness follows all the same, as β is arbitrary and κ is a limit.
   Repair: write "at or above β".
4. Place: 4.1, item 1, "The same holds for 𝔡, by (A5)".
   Problem: the formula is not named. For one label it is "for every x◁t there is a cell c' < t, not bottom, with x◁c'". For a finite list, (A2) relativized to t is used as well.
   Repair: name the formula.

## What the result depends on

* [U, sections 1 to 11](../../results/f/full-domain-triples/two-copies-uniform-proof.md): checked by a second reader of the same model.
* For 6.3 to 6.5: the translation of ZFC proofs into ZF proofs, standard, cited and not proved in this repository. The audit that sketches it is a draft.
* It does not depend on [the draft on all finite subtleties](../../results/f/full-domain-triples/drafts/F-all-finite-subtleties.md) for any step. The idea and the set calculation come from there and are proved again.
