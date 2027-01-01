# Report: A search from subcompact cardinals: finite threads for square-like colourings (reader b)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [the note](../../results/supercompact/subcompact-search/README.md). The note was not yet committed when I read it. The repository was at commit 69f6259, and the SHA-256 of the file begins d08ad113e4b0. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that took no part in the writing and had not seen the other report
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: over IΣ₁, ST (long min-homogeneous sets for subadditive colourings with c(a,b) ≤ a), the same statement RT without "subadditive", and the totality of F_x(x) are equivalent, so PA proves ST and IΣ₁ does not. ν_s(k) ≤ F_{2k-2}(3) for k ≥ 2, and ν_s(2K³+K+1) > F_K(K) for K ≥ 2. With r colours the least N for a homogeneous k-set is (k-1)^r + 1. ZFC proves CL, with S* = S and also with lifts of exactly ⌊N/2⌋ elements. Theorem 1 and the Fact in section 6 on supercompact and subcompact cardinals hold in ZFC
verdict: holds with repairs named

I found no false statement among the theorems and no failing proof. The repairs are small: one claim inside the proof of Theorem 3 is applied to a situation that its wording does not cover (finding 1), its form in IΣ₁ should be stated (finding 2), and the script prints a wrong label (finding 3). Findings 4 and 5 are additions, not corrections.

## Checked

I read everything. The computations, small cases and definitions got the most time.

**Section 1.**

* The definition of a subcompact cardinal is the case α = κ⁺ of Definition 3 of Brooke-Taylor and Friedman, who say that this case is Jensen's original notion. The elementary embedding makes their cardinal below κ equal to μ⁺.
* The test (∗) is right, and is even an equivalence: for colours 0 to 5, all 216 triples (x,y,z) agree.
* The bound N ≤ w(h+1) for the literal copy is right.
* Theorem 1 (a): δ lies above every j(α) and below j(κ⁺), and j fixes χ and all colours. The second inequality is used in the right direction.
* Theorem 1 (b): χ′ < μ follows, the colours are fixed by π, and sup π″μ⁺ < κ⁺. The set D need not be in H_{μ⁺}, and the proof only uses its initial pieces, which are. One ξ serves all η, because the sentence that is moved by π has the quantifier over η inside.

**Section 2.**

* The example for k = 3 is right. By trying every colouring, N = 3 has a good one and N = 4 has none, with and without subadditivity. So ν and ν_s agree at 2 and 3, as section 7 says.
* Theorem 2: the induction with Dilworth's theorem is right, including i = 0 and k = 2. I checked the digit colouring by machine for (k,r) = (3,4), (4,3), (5,2), (3,5). It was subadditive, and its largest homogeneous sets had k-1 points. Without subadditivity, two colours and k = 3 allow N = 5 and not 6, so the value 5 in Theorem 2 really uses subadditivity.

**Section 3.**

* Step 1: on 200 random colourings of [25], every path reached its point and was min-homogeneous, the paths formed a tree, and a parent with a colour determined the child.
* Step 2: the count z + Σ(y+1) ≤ z + x² holds because b ≥ 1. The recursion for z_i and the p+1 ≤ z+1 applications of g_d are counted correctly. I played the slot game by machine, always using a slot with the fewest levels. For one and two levels and z ≤ 6 the times stayed far below Q_d(z). For z = 1 and two levels the time was 4, and Q_2(1) = 451.
* Step 3: the inequality y·2^y ≥ (y+1)² + y holds from y = 3 on and fails at y = 2, so the restriction z ≥ 3 is needed. The last line handles it by Q_{k-1}(1) ≤ Q_{k-1}(3).

**Section 4.**

* Lemma 1: all four cases of (ii) and both cases of (iii) hold. I wrote the colouring again, from the formula and not from the script, and added the part c(a,b) = a below m. For eight pairs (K,m) with K ≤ 5, it satisfied c(a,b) ≤ a and both inequalities on all of [N], and min-homogeneous sets from m on had at most K+1 points.
* Lemma 2: q(p·u) = 2K·u, and the case j = 2 held in all tried cases with K ≤ 11 and u ≤ 29.
* The proposition: the count (m-1) + (K+1) = 2K³ + K is right, and N = E_K(m) - 1 gives the strict inequality.

**Section 5.** The direction from ST to totality does not assume that E_K(2K³) exists: the table of cut off values is computed first. Since q(m) ≥ 1 for m ≥ K, the cut off blocks do cover everything up to N. Lemma 1 for finite coded colourings is a bounded statement once exponentiation is available, and IΣ₁ proves that exponentiation is total. The argument also works for a nonstandard K. In the other direction see finding 2.

**Section 6.** The Fact is right. In Theorem 5 the infinite form, the compactness step and the lifts of prescribed size are right. In the last part s ≥ n + k and N - n ≥ s, so the sets R_i exist. F′ ≤ min(S ∪ T), because every R_i lies above n and S is not empty. I built these lifts by machine for (n,k) = (4,2), (5,3), (6,4) and four values of N each.

**The script.** I read [check_subadditive.py](../../results/supercompact/subcompact-search/check_subadditive.py) and ran a copy. It took just under two minutes and printed the numbers that section 9 reports.

**Sources.** I opened pages 1 to 4 of both the Brooke-Taylor and Friedman paper and the Kojman and Shelah paper. What the note attributes to them is there. The remark that the colouring of Kojman and Shelah uses a level and a count of steps is right.

## Not checked

* The paper of Lambie-Hanson and Rinot was not opened. No proof rests on it.
* Taken as standard: that every provably total computable function of IΣ₁ is primitive recursive, that F_x(x) is not primitive recursive, and that PA proves it total.
* I did not try to complete the search for k = 4, and I did not search for earlier appearances of Theorem 2.

## Findings

1. Place: section 3, step 2, the claim, and its use "by the claim for d the time stays at most Q_d(z_i)".
   Problem: the claim assumes that all slots have at most d levels. It is then used at a time when top slots with d+1 levels are still free. So its hypothesis is not met as worded. The argument is sound, because those slots stay unused in the period considered.
   Repair: state the claim for a chosen set of slots. "Suppose that at time b ≤ z we mark at most z free slots, each with at most d levels. As long as only marked slots and slots created from them are used, all times reached are at most Q_d(z)." The proof does not change.

2. Place: section 5, "Steps 1 and 2 speak of one finite colouring and of numbers below a fixed bound, so they use bounded induction only".
   Problem: the claim of step 2 speaks of Q_d(z) for every z, and in IΣ₁ such a value need not exist. As worded, the induction on d is not about numbers below a fixed bound.
   Repair: put B = Q_{k-1}(1), and prove the claim only for those d and z for which Q_d(z) exists and is at most B. This is enough: if Q_{d+1}(z) ≤ B, then all z_i and all Q_d(z_i) that are used are at most B as well. The same reading is needed in step 3, where the values F_e(y) are found inside the computation of F_{e+2}(z).

3. Place: check_subadditive.py, the word "finished" or "cut off" in the last part of the output.
   Problem: the test `pts[-1]+1 == end` is also true when the block was cut exactly at the bound. So the script prints "block finished" for (K,m) = (2,40), (3,9) and (4,8), although these blocks were cut off at 110, 120 and 200. Their true ends are larger. Four of the seven blocks are cut off, not one. The sentences in section 9 are still true. The checks of c(a,b) ≤ a, subadditivity and min-homogeneous sets are not affected.
   Repair: print "finished" only if `end < cap`, and say in section 9 that four of the seven blocks were cut off.

4. Place: section 7, "It is not shown how much is needed for Theorem 5".
   Problem: none, but for the version with S* = S more can be said at once. Let c be a colouring of e-element sets with c(S) < min S. Put F(S,T) = c(S) if S = T has e elements, and F(S,T) = 0 otherwise. A set E for this F is min-homogeneous for c. So CL with S* = S implies the Kanamori–McAloon principle for all exponents, which PA does not prove (Theorem 2 (2) in the paper of Kojman and Shelah, credited there to Kanamori and McAloon). So the proof of Theorem 5 through trivial lifts goes beyond PA. Whether CL itself, where the lifts may be chosen, goes beyond PA stays open.
   Repair: add this remark.

5. Place: section 7, the open question which order types below κ⁺ ZFC gives in Theorem 1 (b).
   Problem: none. A partial answer is easy. Let κ be regular, χ < κ and n ≥ 1. If κ^n (ordinal power) is divided into χ parts, then one part has order type κ^n, by induction on n. Use the parts {α < δ : c(α,δ) = ξ} with δ = κ^n. So ZFC gives every order type below κ^ω. If the cofinality of χ is not ω, one ξ serves all of them. So the question concerns order types from κ^ω on, and one common ξ when χ has cofinality ω.
   Repair: optional. This remark was not checked by anyone else.

## What the result depends on

No other result in this repository.
