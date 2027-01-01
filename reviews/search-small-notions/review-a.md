# Report: Two Ramsey lengths, a countable statement for weakly compact cardinals, and its exact strength

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from `results/weakly-compact/ramsey-lengths/README.md`, which was not yet committed when it was read (repository at commit 194511b; SHA-256 of the file read starts with 45de02ec5150). Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), reader a. A fresh run that took no part in the note and has not seen the report of the other reader. Reader and writer are the same model, so this reading is not independent in the sense of two vendors.
other vendor: no. No reader of the other vendor has read the note.
claim: Theorem 1 (over ZFC, RL_m holds if and only if W_m is consistent), Theorem 2 (over ZFC, W_m is consistent if and only if M_m is consistent) and Corollary 3, parts 1 to 4, for every m ≥ 1.
verdict: holds as written

**How to read this verdict.** It covers Theorems 1 and 2, Lemmas 1 to 8 and Corollary 3. I found no gap in them. The findings below concern a sentence of the header, two places where a short step is left to the reader, the advice in section 10 and an open question in section 11. None of them is needed for the theorems. Finding 1 is the one that matters: the question that section 11 calls the smallest open one has a short answer, and the answer is no, if ZFC with one weakly compact cardinal is consistent.

## Checked

I read the whole note and redid every proof by hand. I also reread steps (i) to (iv) of section 4 of the note on greedy kernels. They use greedy closure alone, as the note says, and no regularity of the order.

**Small cases.** Right. A finite segment with three or more points fails also by Lemma 1 (b), since it has a last point.

**Lemma 1.** In (c) the function b is total on I because the values are unbounded, and b∘f maps I into I because a lies in I. The color test uses h and a as parameters, which is allowed. The step from k−1 to k arguments needs the supremum over the last argument to lie in I, and the case k = 1 gives that.

**Lemma 2.** Both cases of the least bad δ are right. The function s is definable, so it is in the family, and Lemma 1 (c) applies to it. The change of membership at δ′ happens at a point of I, and I has no last point.

**The point ω_L.** It exists, since a proper Ramsey segment has no last point. Every Ramsey segment has h ≥ ω_L. So among m segments at most the first is L below ω_L, and m−1 segments are left for the weakly compact cardinals. This count is right.

**Lemma 3.** Needs ω_L in I, which is assumed there. The recursion for s is total by a least counterexample, and c = s(ω_L) works also for functions of several arguments.

**Lemma 4.** The recursion has index (max(a,b), a, b) in the third power, and this is the order ◁. It gives at most one value to each pair, and values never stop inside I. "Onto" and "components" are right. Since components are never above the code, p maps the square of I onto I. Lemma 6 needs this.

**Codes, joining.** This is the part given in outline. It can be completed as described.

- Truth depends only on entries with number below n. This goes by induction on n, for all sequences at once. It uses that upd keeps agreement on the first k entries.
- Shifting by k satisfies: truth of the shifted formula at s is truth of the formula at s with its first k entries removed. This passes the quantifier step.
- A general renaming is not needed. To plug a new variable into places 0 and 1 of a shifted formula, quantify over the shifted places and add equalities. Equality is definable from <.
- Codes n ≥ ω_L need a separate case: replace them by one code of a false formula. This is a definition by finitely many cases.

**Lemma 5.** The statement (+) does hold for all x < a at once. The values j(x) are bounded by one δ in I, and from s(δ) on the sets r_{f(ξ)} agree with U below δ. The usual induction for 𝔄\* runs over standard formulas only, so it is an induction outside the order. Item 2 uses (+) with a = x, item 4 with a = ω_L. Both are points of I. The sequence in item 4 is a guarded recursion along ω_L and it is total.

**Section 5, the recursion.** With index (α, phase, n) every appeal goes down. Sat(γ, n, ·) at α = p(γ, …) has γ ≤ α, and in the case γ = α the phase is smaller. The assignments s are free arguments and not part of the index, so the passage to upd(s, v, z) is harmless. I checked (5.1) also for γ = 0.

**Lemma 6.** A bijection that carries ◁ to < sends each pair to the least point above the earlier values, and J is an initial segment of the real order. So p′ = p on J. The rest follows by a least disagreement in the same index. The converse holds since J is closed under p, dec and upd.

**Lemma 7.** All members of X have a description below δ′, and if the order type of X were at least h, then a partial function of two arguments below δ′ would be onto I. This contradicts Lemma 1 (c) for I. The equality ext(z₀) = ext(z) also needs that points of ext(z₀) lie below δ. They do: if x is in ext(z₀), then g(x) is in ext(z), so x ≤ g(x) < δ.

**(5.2) and Lemma 8.** Every axiom of GBC was checked. Power set uses the stabilization lemma for I = L and does not use Lemma 7.

**(5.3).** The proof that Z is the set of all ordinals below c is right. Once o(r) is undefined, all later values are undefined too, so "the segment is L below t" covers the case of a partial o.

**Section 6.** Rec_d, Ram and the claim b̂ ∈ 𝕃 are right. The place where weak compactness is won is the sentence "for every δ there is a". It holds in 𝔄 by Lemma 7, passes to 𝔄\*, and is then applied to δ = h. The collapse of 𝔄\* ends at some θ in L because Lemma 1 (c) holds for L. I looked for a circle between Lemma 7, the claim and the regularity of o(h), and there is none.

**Section 7.** Tests may have parameters above the segment. Their restriction to the segment is a set by Separation. The classes form a countable family that contains <, and all tests are classes.

**Theorem 2, W_m to M_m.** The maps e, f and the structure 𝔄\* are classes, so Replacement applies to the function from α cofinal in Ord. The induction is over standard n and quantifies over all classes C. That is why it stays outside the theory, and why W_m does not prove the whole scheme as one sentence. D′ is a closed unbounded class. The degree goes up by one, as the definition of (n+1)-Mahlo asks.

**Theorem 2, M_m to W_m.** Each duty is one sentence, so it passes from V_κ to an elementary V_κ′. The guide κ′ is used in the old P_i, inside V_κ, and the set Z is a member of V_κ′ by regularity. So the next value exists below κ′. The new class satisfies its duty in V_κ′ because every value y of h answers as κ′ does for all earlier values. With r thinning duties one needs an r-Mahlo cardinal, and r is standard. A class with parameters is a section of some P_i, so one thinning duty serves all parameters. The weakly compact cardinals survive because each κ′ is chosen above them.

**Corollary 3.** Both uses of Gödel's second theorem are right. M_m is given by a computable list of axioms, and ZFC proves the equivalence of part 1 for it. That M_m is consistent if T_m is can be seen in a weak theory: T_m proves Con(W_m), so T_m proves Con(M_m), and a contradiction in M_m would be seen by T_m.

**Base theory.** All steps of Theorems 1 and 2 work in ZFC. Nothing beyond completeness, compactness and countable models is used for them.

**Literature.** I looked up the restatement of Enayat's theorem in the HTML version of arXiv 2008.07706, through an automated summary. Theorem 2.4.12 there says what the note says: the same sentences about sets follow from GBC with "Ord is weakly compact" and from ZFC with the scheme of n-Mahlo κ for which V_κ is Σ_n-elementary in V. This fits Theorem 2 for m = 1. It is not used in the proof.

## Not checked

- Remark 3.3 of Enayat and Hamkins (I saw only the abstract page), Enayat's 2004 paper, and Friedman's announcements. For the last I compared the note with the literature page here only.
- The claim of novelty.
- Whether a theory weaker than ZFC suffices. The note does not claim it.
- The note has no script. I ran no computation.

## Findings

None of these touches Theorems 1 and 2 or Corollary 3.

1. Place: section 11, item 2 ("smallest open sub-question"), and the advice at the end of section 10.
   Problem: the question can be answered in a few lines. Call P_m the statement that a greedily closed family has at least m+1 *proper* Ramsey segments, with nothing asked of L. Then **P_m is equivalent to RL_m**.
   - *From P_m to RL_m.* Let h be the largest of m+1 chosen points. Replace L by the points below h and restrict all relations to it. A graph on a power of this segment is a graph on the same power of L without further arrows, so its kernel restricts. All Ramsey clauses are unchanged. The new order is infinite, because it is Ramsey and has no last point by Lemma 1 (b).
   - *From RL_m to P_m.* Add one point ∞ on top of L. Code x in L by the pair (0, x) and ∞ by (1, 0), where 0 and 1 are the first two points of L. This keeps the order, and it embeds the power (L+1)^d, lexicographically, into L^{2d}. Take as family all relations on L+1 whose coded form is in the old set of tests. Kernels come from L^{2d}: words that are not codes have no arrows, and no arrow points to them. On L the new tests are the old ones. So the old m segments and L itself are m+1 proper Ramsey segments of L+1.
   So two proper Ramsey segments have exactly the strength of RL_1. By Corollary 3 (3), ZFC does not prove that they give Con(T_1), if T_1 is consistent. This also shows that the last sentence of section 10 is not enough as advice. In L+1 the second length does sit strictly inside the board, and it still has only Mahlo strength. What the proof uses is a *regular* order above the cardinal: a further Ramsey length, in the role of L.
   Repair: replace item 2 by this answer. In section 10 say that another Ramsey length must lie above the cardinal. The same for "because the order goes on above h".

2. Place: header, "No published theorem is used in the proofs", and section 9, part 2.
   Problem: that the sets in V_{κ_m} with all subsets as classes satisfy GBC needs that κ_m is strongly inaccessible. The note defines weakly compact by the partition property. That this implies inaccessibility is a classical theorem, and it is not named.
   Repair: name it. Or avoid it: in T_m take L = κ_m with all relations on it, and pass to a countable elementary substructure that contains κ_1, …, κ_m. Kernels exist by well-ordering, and the Ramsey clauses for ω, κ_1, …, κ_m are the partition properties. This proves RL_m directly, and Con(W_m) follows by Theorem 1.

3. Place: section 6, Rec_d, last sentence ("So the image of K′ is amenable").
   Problem: for d ≥ 2 the members of the image are codes of tuples, and one wants the part with codes below γ. A line is missing.
   Repair: components of a tuple are smaller points than the tuple, and o(x) ≥ x. So for c ≥ γ every tuple with code below γ has its arguments below c. Then the part below γ is the part of the set k below γ.

4. Place: section 5, the sentence on quantifiers in Sat ("ranges over z < γ").
   Problem: it should be z < γ *in A*. With all z < γ allowed, negated atoms would be true for points outside A. The definition of Sat just before is right.
   Repair: add "in A".

## What the result depends on

- Steps (i) to (iv) of section 4 of `results/vopenka/greedy-kernels/README.md`. Its header says "checked by a second reader", of the same model. I read these four steps again and found them right.
- No other result of this repository.
