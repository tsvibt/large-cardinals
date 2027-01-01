# Report: A search from subcompact cardinals: finite threads for square-like colourings (reader a)

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from [results/supercompact/subcompact-search/README.md](../../results/supercompact/subcompact-search/README.md), a file not yet committed when read (SHA-256 beginning d08ad113e4b0), in a folder at commit 69f6259e42c7. Not peer reviewed.

writer: Anthropic Claude (claude-opus-5-6)
reader: Anthropic Claude (claude-opus-5-6), a separate instance that wrote no part of the note and had not seen another report on it
other vendor: no. Writer and reader are the same model, so they can share blind spots
claim: Over IΣ₁, ST (finite threads for subadditive colourings with c(a,b) ≤ a), RT (the same without "subadditive") and the totality of F_x(x) are equivalent, with ν_s(k) ≤ F_{2k−2}(3) for k ≥ 2 and ν_s(2K³+K+1) > F_K(K) for K ≥ 2. With r fixed colours the least N is (k−1)^r + 1. ZFC proves CL, also with lifts of exactly ⌊N/2⌋ elements. Theorem 1 gives bounded sets for subadditive colourings of κ⁺ from κ⁺-supercompact and from subcompact κ.
verdict: holds as written

## Verdict for each part

| part | verdict |
|---|---|
| Theorem 1 (a) and (b) | holds as written |
| Theorem 2 | holds as written |
| Theorem 3 | holds as written |
| Lemmas 1 and 2, Proposition | hold as written |
| Theorem 4 | holds as written. The proof inside IΣ₁ is short; finding 2 says how one step is to be read |
| Fact in section 6, Theorem 5 | hold as written |
| Section 7, third and fourth "not shown" points | true as statements about the note, but more can be said at once; findings 1 and 3 |

No statement and no proof step has to change. The findings are additions and clarifications.

## Checked

**Definition and test (∗).** Both inequalities follow in both cases of (∗). The equivalence with a growing chain of forests is right.

**Theorem 1.** (a) The point δ = sup j″κ⁺ is below j(κ⁺), every j(α) is below δ, and j fixes χ and all colours. The colouring e lives in V, where κ⁺ is regular and χ < κ, so the pigeonhole step is allowed. (b) The step from π(χ′) < π(μ) to χ′ < μ, and then to π(χ′) = χ′, is right and not circular. The set D has size μ⁺, its proper initial segments lie in H_{μ⁺}, and the order isomorphisms do too. So the sentence about all η is true in H_{μ⁺} and moves up with ξ fixed. One ξ serves all η, as claimed.

**The remark on literal copies.** Points with equally large C_b are unrelated, and there are at most h+1 sizes. So N ≤ w(h+1).

**Theorem 2.** The induction uses Dilworth's theorem for the order <_{i−1}, whose unrelated pairs inside a <_i chain have colour exactly i. The count (k−1)^{i+1} is carried correctly. The digit colouring is subadditive, because the two largest of the three colours are equal. The case k = 2 is right. The upper bound uses only the first inequality.

**Theorem 3.** *Step 1:* the next point of a path never passes b. The path of a point on the path is its initial part. Parent and colour determine the child. *Step 2:* I checked the count of slots, z + x², also for b > 1, and the role of z_i as a bound for both the time and the number of slots. I checked that at most z top slots are used, that z_p is at most g_d applied p times to z, and the use of the claim at b = z = 1. The bound N+1 ≤ Q_{k−1}(1) excludes N = Q_{k−1}(1). *Step 3:* y·2^y ≥ (y+1)² + y for y ≥ 3, 2z+2 iterations, 2z+2 ≤ F_{e+1}(z), and the index e+2 = 2(d+1) are all right.

**Section 4.** In Lemma 1, I went through the four positions of a < b < d in (ii). In (iii), a second point in the same small block forces all points into it, and a second point in a later block fixes the number of that block. The bounds j+1 and j+2 match. In Lemma 2, q(x) ≥ x/(2K) needs x ≥ K, which holds. Bernoulli's inequality gives the doubling. The count of iterations is q(pu) = 2Ku ≥ u. In the Proposition, m−1 points below m and K+1 from m on give 2K³+K, and N = E_K(m) − 1 fails, so ν_s ≥ E_K(m).

**Theorem 4, the skeleton.** RT → ST → totality → RT closes the circle. *ST to totality:* for a possibly nonstandard K, the ends cut at N+1 are given by a primitive recursive function. The colouring is a finite object. Lemma 1 is an induction on j ≤ K over a statement about finite objects below a fixed bound. So is Lemma 2, when it is read as "if E_j(pu) ≤ N, then F_j(u) exists and p·F_j(u) ≤ E_j(pu)". All intermediate values are at most N, because the E_j move upward. There is no hidden use of totality. *Totality to RT:* F_{2k−2}(3) exists below F_{2k+1}(2k+1), by comparing tables cut at that value. The induction on d in step 3 is bounded by the same value, and all intermediate values stay below it. *Last sentence:* PA proves "F_j is total" by induction on j. The other half is the usual theorem on the functions that IΣ₁ proves total, applied to the natural Σ₁ definition of F_x(x).

**Section 6.** In the Fact, κ = π(μ) is the image of a parameter, so elementarity gives f : P(μ)² → μ. In Theorem 5, the sets A used later lie inside X_{i+1}, so constancy survives the later thinning. There are finitely many shapes at each step. Restrictions of bad F are bad, so König's lemma applies. For lifts of fixed size, N ≥ 2n+2k gives N−n ≥ s and s ≥ k. So each R_i exists, S* has exactly s elements, and S* meets [n] in S. The value F(S*,T*) is at most min(S ∪ T).

**Programs.** I read and reran check_subadditive.py (SHA-256 beginning d908226049105). It ended in under three minutes, and its output agrees with section 9. I wrote my own small program for the block colouring. It finds the colour by descending through the blocks and does not build lists. For seven triples (K, m, j), with at most 40 points each, it confirmed c(a,b) < j·q(a) ≤ a, subadditivity on all triples, and the bound j+1. Lemma 2 held for j = 2, K = 2, 3 and u = 1, 2, 3.

## Not checked

- The three published papers. I tried to open their PDF files with a web tool and got no readable text. So the attributions to Jensen, to Schimmerling and Zeman, to Kanamori and McAloon, and the description of the Kojman–Shelah colouring are taken on trust. No theorem of the note rests on them.
- The theorem on functions provably total in IΣ₁, Dilworth's theorem and Ramsey's theorem are used as standard facts.
- The comparison with other principles of this repository at the end of section 7.

## Findings

1. Place: section 7, fourth point ("A lower bound for CL was not tried"), and "Where the strength goes" in section 6.
   Problem: not an error, but a lower bound is easy, and a reader may now think that CL is weak. CL implies the full Kanamori–McAloon principle, and already does so with the lifts left free. Let f assign to each e-element set A of positive integers in [N] a number f(A) ≤ min A. Put F(S,T) = f(first e elements of S ∪ T), and F(S,T) = 0 if S ∪ T has fewer than e elements. Then F(S,T) ≤ min(S ∪ T). Take E and the lifts from CL for a size k ≥ e. For an e-element S ⊆ E the first e elements of S* are S, because S* agrees with S up to max E. So F(S*,S*) = f(S). All pairs (S,S) with |S| = e have the same shape, so f(S) depends only on min S on E. The same argument works for lifts of exactly ⌊N/2⌋ elements. By the known result of Kanamori and McAloon (from memory, not opened), the principle for all e and k is not provable in PA and is equivalent to the 1-consistency of PA. So PA does not prove CL. In the other direction, the proof of Theorem 5 for one standard k uses Ramsey's theorem for finitely many exponents and König's lemma. This can be done in ACA₀, hence in PA. Making this uniform in k should give CL from the 1-consistency of PA; I only sketched that.
   Repair: add this as a proposition with its own status, or replace the sentence "A lower bound for CL was not tried" by it. State that "brings no strength" means no strength beyond that of the version with S* = S. The retirement of CL as a large cardinal candidate is not affected.

2. Place: Theorem 4, "Steps 1 and 2 speak of one finite colouring … so they use bounded induction only".
   Problem: the induction on d in step 2 is applied to the slots that are not top slots, while top slots are still present. Read literally, the claim speaks about all slots present.
   Repair: state the claim as "if at time b ≤ z at most z slots have at most d levels, then every time reached before a slot with more than d levels is used is at most Q_d(z)". Here the number of slots is counted for one fixed colouring and the values Q_d(z) are cut at N+2. This is a bounded statement (with exponentiation), and it is what the proof shows.

3. Place: section 7, second point (sets of order type κ in ZFC).
   Problem: not an error. The same argument gives more when κ is regular. If κⁿ is cut into fewer than κ pieces, one piece has order type κⁿ (induction on n). With δ = κⁿ in place of δ = κ this gives, in ZFC, sets of every order type below κ^ω, with a bound ξ that may depend on n. If the cofinality of χ is not ω, one ξ serves all n. The open part starts at κ^ω, where the Milner–Rado paradox stops this argument.
   Repair: optional. Replace "order type κ" by "every order type below κ^ω".

## What the result depends on

No other result in this repository.
