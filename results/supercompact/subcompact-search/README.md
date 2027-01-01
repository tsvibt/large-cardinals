# A search from subcompact cardinals: finite threads for square-like colourings

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the [search rules](../../../method/search-rules.md), the [criteria](../../../method/criteria.md) and the published papers named in section 8. Revised the same day by another instance of the same model, to answer two reports; section 10 lists the changes. One step of Theorem 4 was repaired after a third reading (section 11). Not peer reviewed.

Status: checked by a second reader (reader c, the same model as the writer): Theorems 1, 2, 3 and 5, Lemmas 1 and 2 with the Proposition of section 4, the Fact in section 6, Proposition 6, and the remarks on order types in section 7. In Theorem 4, also the direction from the totality of F to RT and ST, and the last sentence (PA proves ST, IΣ₁ does not). Draft: in Theorem 4, the direction from ST to the totality of F inside IΣ₁, where one reason was repaired after the third reading, and so the equivalence as a whole. The questions in section 7 are open. Two earlier readers, also the same model, read the first text.
Report: [summary](../../../reviews/search-square-sequences/summary.md), [a](../../../reviews/search-square-sequences/review-a.md), [b](../../../reviews/search-square-sequences/review-b.md), [c](../../../reviews/search-square-sequences/review-c.md)
Depends on: no other result in this repository. Standard facts are named where they are used.

**Result in short.** Two finite statements were made from what a subcompact cardinal does. Neither needs a large cardinal.

- The first, **ST**, says that a square-like colouring of pairs with slowly growing colours always has a long thread. Over the theory IΣ₁ it is equivalent to "the Ackermann function is total" (Theorem 4). So PA proves it, and IΣ₁ does not.
- The second, **CL**, asks for lifts of all subsets of a finite set, as a subcompact cardinal gives them. Ramsey's theorem proves it with trivial lifts (Theorem 5). It is not weak in arithmetic: it implies the Kanamori–McAloon principle for all exponents, so PA does not prove it (Proposition 6).

Both are therefore retired as candidates for large cardinal strength. Sections 5 and 6 say at which step the strength is lost.

## 1. What the cardinal does

For a cardinal θ, H_θ is the set of all sets whose transitive closure has size less than θ.

**Definition.** A cardinal κ is **subcompact** if for every A ⊆ H_{κ⁺} there are a cardinal μ < κ, a set B ⊆ H_{μ⁺} and an elementary embedding π from (H_{μ⁺}, ∈, B) to (H_{κ⁺}, ∈, A) with critical point μ and π(μ) = κ.

This is Jensen's notion. Jensen showed that the square principle □_κ fails when κ is subcompact. Schimmerling and Zeman showed that in the fine structural models L[E] this is the only obstacle to □_κ. (Both are cited from Brooke-Taylor and Friedman, section 8.)

A sequence witnessing □_κ gives each limit ordinal α < κ⁺ a closed unbounded set C_α ⊆ α of order type at most κ, such that C_α = C_β ∩ α whenever α is a limit point of C_β. It has no thread: no closed unbounded C ⊆ κ⁺ satisfies C_α = C ∩ α for all limit points α of C.

**A literal finite copy is empty.** Give each b in {1,…,N} a set C_b ⊆ {1,…,b−1} with C_a = C_b ∩ {1,…,a−1} for all a ∈ C_b. Then "a ∈ C_b" is the order of a forest. If every C_b has at most h elements and no more than w points are pairwise unrelated, then N ≤ w(h+1), because points with equally large C_b are unrelated. This is all that such a family must obey, so we use colourings instead.

**Definition.** Write c(a,b) for the colour of a pair a < b. A colouring c of pairs by ordinals or natural numbers is **subadditive** if for all a < b < d

- c(a,d) ≤ max(c(a,b), c(b,d)), and
- c(a,b) ≤ max(c(a,d), c(b,d)).

Equivalently, for each colour i the relation "a < b and c(a,b) ≤ i" is transitive, and the predecessors of each point are linearly ordered by it. So c is a growing chain of forests whose union is the full linear order. Colourings of this kind are a known way to work with square principles (Lambie-Hanson and Rinot, section 8).

We use a simple test. Put x = c(a,b), y = c(b,d), z = c(a,d).

(∗) If x = z, or if y ≥ max(x,z), then both inequalities hold.

### Theorem 1 (ZFC, what the cardinals give)

Let χ < κ be a nonzero cardinal and let c : [κ⁺]² → χ be subadditive.

(a) If κ is κ⁺-supercompact, there are ξ < χ and H ⊆ κ⁺ of size κ⁺ with c(α,β) ≤ ξ for all α < β in H.

(b) If κ is subcompact, there is one ξ < χ such that for every η < κ⁺ there is H ⊆ κ⁺ of order type η with c(α,β) ≤ ξ for all α < β in H.

**Proof.** (a) Let j : V → M have critical point κ, with j(κ) > κ⁺ and j″κ⁺ ∈ M. Let δ = sup j″κ⁺. In M the set j″κ⁺ has size less than j(κ), and j(κ⁺) is regular, so δ < j(κ⁺). For α < κ⁺ let e(α) = j(c)(j(α), δ), which is less than j(χ) = χ. Since κ⁺ is regular, some ξ has e(α) = ξ for all α in a set H of size κ⁺. For α < β in H, the second inequality for j(α) < j(β) < δ gives j(c)(j(α), j(β)) ≤ max(ξ,ξ) = ξ. The left side is j(c(α,β)) = c(α,β).

(b) Let A code c and χ, and take μ, B, π as in the definition. The ordinal χ is definable from A, so χ = π(χ′) for some χ′. From π(χ′) = χ < κ = π(μ) we get χ′ < μ, so χ = π(χ′) = χ′ < μ. So B codes a subadditive b : [μ⁺]² → χ with c(π(α), π(β)) = π(b(α,β)) = b(α,β). Let δ = sup π″μ⁺. It is below κ⁺, because μ⁺ < κ⁺. As in (a), the map α ↦ c(π(α), δ) is constant, with value ξ, on a set D ⊆ μ⁺ of size μ⁺, and b ≤ ξ on pairs from D. For each η < μ⁺ the first η elements of D form a set in H_{μ⁺}. So H_{μ⁺} satisfies "for every ordinal η there is a set of order type η on whose pairs b ≤ ξ". Since π(ξ) = ξ, the same holds in H_{κ⁺} for c. ∎

The engine is one point δ above all the points under study. Its colours sort them, and the second inequality does the rest.

## 2. The finite principle

In what follows [N] is {1,…,N}, and all numbers are natural numbers.

> **ST (finite threads).** For every k there is N such that every subadditive colouring c of the pairs of [N] with c(a,b) ≤ a for all a < b has a **min-homogeneous** set of size k: a set h₁ < … < h_k in which c(h_i, h_j) depends only on i.

In terms of forests: for each i and each v, in the forest "colour at most v" either all later h_j lie above h_i, or none does.

*Example.* For k = 3, N = 4 works and N = 3 does not. With N = 4, the point 1 has three pairs and only the colours 0 and 1, so two of its pairs have one colour. With N = 3, take c(1,2) = 0, c(1,3) = 1, c(2,3) = 2.

**Class and kind.** Π⁰₂ as written, a combinatorial statement about one finite object. **Above and below:** the totality of the Ackermann function (Theorem 4).

Let ν_s(k) be the least N that works for k. Let **RT** be ST without the word "subadditive", and ν(k) its least N. Clearly ν_s ≤ ν. RT is, up to a shift by one, the case of pairs of the Kanamori–McAloon principle, which is known to have Ackermann growth.

### Theorem 2 (a fixed number of colours)

Let k ≥ 2 and r ≥ 1. The least N such that every subadditive colouring of pairs of [N] with colours 0,…,r−1 has a homogeneous set of size k (all pairs of one colour) is exactly (k−1)^r + 1.

**Proof.** *Upper bound.* Let a <_i b mean a < b and c(a,b) ≤ i. This is a partial order, by the first inequality. We show by induction on i: if X is linearly ordered by <_i and |X| > (k−1)^{i+1}, then X has a homogeneous subset of size k. Apply this with i = r−1 and X = [N]. For i = 0 all pairs in X have colour 0. For i > 0: if X has k points that are pairwise unrelated by <_{i−1}, all their pairs have colour exactly i. If not, then by Dilworth's theorem X is a union of at most k−1 chains of <_{i−1}, and one has more than (k−1)^i points. Use the induction hypothesis.

*Lower bound.* Take the numbers 0,…,(k−1)^r − 1. For k = 2 there is one point, and nothing to show. For k ≥ 3 write them in base k−1 with r digits, and let c(a,b) be the highest place, counted from 0, where a and b differ. Of the three numbers c(a,b), c(b,d), c(a,d) the two largest are equal, so c is subadditive. In a set homogeneous for place i, all points agree above place i and differ at place i, so there are at most k−1. ∎

So with finitely many colours the growth is polynomial in k. In ST the number of colours grows with a.

## 3. Upper bound

Define Q_1(z) = 2z, g_d(z) = (Q_d(z)+1)² + z, and let Q_{d+1}(z) be g_d applied z+1 times to z. All these functions are nondecreasing, and g_d(z) ≥ Q_d(z) ≥ z.

Let F_0(x) = x+1, and let F_{j+1}(x) be F_j applied x times to x. So F_1(x) = 2x and F_2(x) = x·2^x. The function x ↦ F_x(x) is a form of the Ackermann function.

### Theorem 3

For k ≥ 2 we have ν_s(k) ≤ ν(k) ≤ Q_{k−1}(1) ≤ F_{2k−2}(3).

**Proof.** *Step 1, a tree.* Let c be a colouring of pairs of [N] with c(a,b) ≤ a, and suppose it has no min-homogeneous set of size k. For b in [N] define the path of b. It starts with h₁ = 1. If h_i < b, let v_i = c(h_i,b), and let h_{i+1} be the least a > h_i with c(h_j,a) = v_j for all j ≤ i. Since b has this property, h_{i+1} ≤ b. The path ends when it reaches b. By construction c(h_i,h_j) = v_i for i < j, so a path is min-homogeneous and has at most k−1 points. The path of h_{i+1} is h₁,…,h_{i+1}, because the same choices are made. So the paths form a tree on [N]. The parent h of a point b > 1 and the colour c(h,b) determine b. As c(h,b) ≤ h, each point h has at most h+1 children.

*Step 2, counting slots.* Put the points 1, 2, 3, … into the tree in this order. Say that it is "time x" when exactly the points below x are in place. A *slot* is a free place for a child. A slot *has d levels* if a path that goes on through it may get d more points, counting the one placed in the slot. At time 1 there is one slot, for the root, with k−1 levels. Placing x uses one slot, with d levels say, and creates at most x+1 new ones, all with d−1 levels (none if d = 1).

*Claim.* Suppose that at some time b, with 1 ≤ b ≤ z, at most z free slots are marked, each with at most d levels. There may be other free slots. As long as only marked slots, and slots created from them, are used, all times reached are at most Q_d(z).

In the proof, "slot" means a marked slot or one created from a marked slot. For d = 1 at most z points can follow, so the time stays at most 2z. Assume the claim for d and mark slots with at most d+1 levels. Call the slots with d+1 levels *top slots*. They are never created, so at most z of them are used. At any later time x the number of slots is at most z + Σ_{b≤y<x}(y+1) ≤ z + x². Let x_i be the time just after the i-th use of a top slot. Put z_0 = z, and z_i = z + x_i² for i ≥ 1. At time b (for i = 0) or x_i (for i ≥ 1) the time and the number of slots are at most z_i. Until the next use of a top slot only other slots are used. Mark all of these that are free now. They have at most d levels, so by the claim for d the time stays at most Q_d(z_i). Hence x_{i+1} ≤ Q_d(z_i)+1 and z_{i+1} ≤ z + (Q_d(z_i)+1)² ≤ g_d(z_i). If p ≤ z top slots are used in all, every time reached is at most Q_d(z_p) ≤ g_d(z_p), which is at most g_d applied p+1 ≤ z+1 times to z. This is at most Q_{d+1}(z).

At the end the time is N+1. The claim with b = z = 1 and d = k−1, with the one slot for the root marked, gives N+1 ≤ Q_{k−1}(1). So no such colouring exists for N = Q_{k−1}(1).

*Step 3, comparison.* We show Q_d(z) ≤ F_{2d}(z) for z ≥ 3 by induction on d. First, Q_1(z) = 2z ≤ z·2^z. Now let e = 2d and Q_d ≤ F_e from 3 on. For y ≥ 3 we have F_e(y) ≥ y·2^y ≥ (y+1)² + y. With y = F_e(z) ≥ z this gives g_d(z) ≤ (y+1)² + y ≤ F_e(F_e(z)). So Q_{d+1}(z) is at most F_e applied 2z+2 times to z, hence at most F_{e+1}(2z+2). As 2z+2 ≤ F_{e+1}(z), this is at most F_{e+1}(F_{e+1}(z)) ≤ F_{e+2}(z). Finally Q_{k−1}(1) ≤ Q_{k−1}(3) ≤ F_{2k−2}(3). ∎

Subadditivity was not used.

## 4. Lower bound: subadditivity does not slow the growth

Fix K ≥ 2 and write q(a) = ⌊a/K⌋. For m ≥ K define ends and blocks:

- E_0(m) = m+1, and the block I_0(m) is {m}.
- I_{j+1}(m) consists of q(m) blocks of level j, one after the other. They start at m_0 = m and m_{i+1} = E_j(m_i), for i < q(m). The end is E_{j+1}(m) = m_{q(m)}.

So I_j(m) is the interval from m to E_j(m) − 1. Each E_j is nondecreasing, and E_j(m) > m.

**The colouring.** For j < K and a < b in I_{j+1}(m), let a lie in the smaller block number i and b in the smaller block number i′, counting from 0. If i < i′, put

c(a,b) = j·q(a) + i′.

If i = i′, use the colouring of that block of level j.

**Lemma 1.** For j ≤ K, on I_j(m): (i) c(a,b) < j·q(a) ≤ a. (ii) c is subadditive. (iii) Every min-homogeneous set has at most j+1 points.

**Proof.** By induction on j. For j = 0 there is one point. Consider level j+1.

(i) For i < i′ we have i′ < q(m) ≤ q(a), so c(a,b) < (j+1)·q(a). Inside a smaller block the induction hypothesis is stronger. Also (j+1)·q(a) ≤ K·q(a) ≤ a.

(ii) Let a < b < d, and let x, y, z be as in (∗).

- All three in one smaller block: induction hypothesis.
- a, b in one smaller block, d in a later one with number i′: x < j·q(a), z = j·q(a) + i′ and y = j·q(b) + i′. So y ≥ z > x.
- b, d in one smaller block, a in an earlier one: x = z.
- Three different smaller blocks, with b in number i_b and d in number i_d > i_b: x = j·q(a) + i_b, z = j·q(a) + i_d and y = j·q(b) + i_d. So y ≥ z > x.

In each case (∗) or the induction hypothesis applies.

(iii) Let h₁ < h₂ < … be min-homogeneous. Suppose h₂ is in the same smaller block as h₁. Then c(h₁,h₂) < j·q(h₁). Every point in a later smaller block has with h₁ a colour of at least j·q(h₁). So all points are in that block, and there are at most j+1. Suppose h₂ is in a later smaller block, number i′. Then c(h₁,h₂) = j·q(h₁) + i′, and the colour determines the block: h₂, h₃, … are all in number i′. By the induction hypothesis they are at most j+1, so there are at most j+2 in all. ∎

**Lemma 2.** Let p = 2K². For 2 ≤ j and u ≥ 1, E_j(p·u) ≥ p·F_j(u).

**Proof.** For x ≥ K we have q(x) ≥ x/(2K), and E_1(x) = x + q(x) ≥ x(1 + 1/(2K)). Since (1 + 1/(2K))^{2K} ≥ 2, applying E_1 to x at least 2K·u times multiplies x by at least 2^u. Now q(p·u) = 2K·u. So E_2(p·u) ≥ p·u·2^u = p·F_2(u). If the claim holds for j, then E_{j+1}(p·u) is E_j applied 2K·u ≥ u times to p·u. By the claim for j and monotonicity, this is at least p times the result of applying F_j to u, u times over, which is p·F_{j+1}(u). ∎

**Proposition.** For K ≥ 2, ν_s(2K³ + K + 1) > F_K(K).

**Proof.** Let m = 2K³ = p·K and N = E_K(m) − 1. Colour I_K(m) as above, and for a < m put c(a,b) = a for every b with a < b ≤ N. This colouring of [N] is subadditive: a triple with least point a < m has x = z. It satisfies c(a,b) ≤ a. A min-homogeneous set has at most m−1 points below m and, by Lemma 1, at most K+1 points from m on. So it has at most 2K³ + K points. Hence ν_s(2K³+K+1) ≥ E_K(m) ≥ p·F_K(K) > F_K(K). ∎

## 5. The exact strength of ST

### Theorem 4

Over IΣ₁ (Peano arithmetic with induction only for formulas of the form "there is y such that", followed by a bounded formula), the following are equivalent: ST; RT; "F_x(x) exists for every x". Hence PA proves ST, and IΣ₁ does not.

**Proof.** RT implies ST trivially.

*From the totality of F to RT.* Let k ≥ 2; smaller k are trivial. F_{2k−2}(3) ≤ F_x(x) for x = 2k+1. IΣ₁ proves the basic monotonicity of the F_j where the values exist. Let V = F_{2k−2}(3). Step 3 of Theorem 3 is read as follows: if z ≥ 3 and F_{2d}(z) exists and is at most V, then Q_d(z) exists and is at most F_{2d}(z). The values of F_e and F_{e+1} used in the step from d to d+1 occur in the computation of F_{e+2}(z) or lie below its value, so they are at most V. This gives B = Q_{k−1}(1) ≤ V.

Now take one colouring of [B]. The claim in step 2 is proved only for those d ≤ k−1 and z for which Q_d(z) exists and is at most B. This is enough. If Q_{d+1}(z) ≤ B, then the values z_i for i ≤ p, and Q_d(z_i), are at most Q_{d+1}(z), so at most B. So the induction on d is about one finite object, a finite table of the values Q_d(z) ≤ B, and numbers up to B + 1. This is a bounded statement once exponentiation is available, and IΣ₁ proves that exponentiation is total. Step 1 speaks of the same finite colouring.

*From ST to the totality of F.* Let K ≥ 2 be given. Put k = 2K³+K+1 and take N from ST. Since ST for N implies ST for larger N, we may take N > 2K³. Compute the ends E_j(x) of section 4 with every value above N replaced by N+1. This is a primitive recursive computation, so IΣ₁ can carry it out. Suppose that the value for E_K(2K³) is N+1. Then the blocks, cut off at N, cover all points from 2K³ to N, and the colouring of the proposition is defined on all of [N]. Lemma 1 holds for the cut off blocks. In IΣ₁ the whole blocks need not exist, so this cannot be read off from them. Instead the induction of Lemma 1 is run on the cut off blocks, for all starting points from K to N. It uses only two facts about a block of level j+1 that starts at m: it has at most q(m) smaller blocks, and each of them is a cut off block of level j. Both are true after the cut. The statement is bounded once exponentiation is available. This contradicts the choice of N. So E_K(2K³) ≤ N, with all values in its computation at most N. The induction of Lemma 2, bounded by N, shows that F_K(K) exists and is below N.

*The last sentence.* PA proves that F_x(x) is total, by induction on j for "F_j is total". IΣ₁ does not, because every computable function that IΣ₁ proves total is primitive recursive, and F_x(x) is not. These are standard facts. ∎

**The erasure test** ([rule 32](../../../method/search-rules.md#e-testing-a-candidate)). Subadditivity is the trace of square. Removing it changes nothing in the strength, as RT and ST are equivalent. What gives ST its growth is the bound c(a,b) ≤ a. With a fixed number of colours the growth is polynomial (Theorem 2).

**Where the strength goes.** In Theorem 1 one point δ sits above κ⁺ or μ⁺ many points. In Theorem 3 its part is played by the point b at the end of a path, which has fewer than k points below it. Putting one point above finitely many needs no large cardinal.

## 6. The second candidate: lifting all subsets

Subcompactness gives more than threads. Let P(κ) be the set of subsets of κ.

**Fact (ZFC).** Let κ be subcompact and F : P(κ)² → κ. There are μ < κ and sets S* ⊆ κ, one for each S ⊆ μ, with S* ∩ μ = S and F(S*,T*) < μ for all S, T ⊆ μ.

**Proof.** Apply the definition with A coding F, and put S* = π(S). The map π fixes the ordinals below μ, so S* ∩ μ = S. By elementarity B codes some f : P(μ)² → μ, and F(π(S),π(T)) = π(f(S,T)) = f(S,T) < μ. ∎

One family of lifts serves all pairs of subsets of μ. In the finite version "F(S*,T*) < μ" becomes the demand that the value ignores everything except the least point and the relative position. The **shape** of a pair (S,T) of finite sets is the word that says, for the points of S ∪ T in increasing order, whether each lies in S only, in T only, or in both.

> **CL (closed lifts).** For every k there is N such that for every F that assigns to each pair of nonempty subsets S, T of [N] a number F(S,T) ≤ min(S ∪ T) there are E ⊆ [N] of size k and sets S* ⊆ [N], one for each nonempty S ⊆ E, with S* ∩ {1,…,max E} = S, such that F(S*,T*) depends only on min(S ∪ T) and the shape of (S,T).

CL is Π⁰₂ as written, a combinatorial statement.

### Theorem 5

ZFC proves CL, already with S* = S. ZFC also proves the version in which all lifts must have exactly ⌊N/2⌋ elements.

**Proof.** *Infinite form.* Let F assign to each pair of nonempty finite sets S, T of positive integers a number F(S,T) ≤ min(S ∪ T). For a shape σ of length u and a set A of size u let F_σ(A) be F(S,T) for the pair with S ∪ T = A and shape σ. (If σ would make S or T empty, it is not considered.) We choose e₁ < … < e_k and infinite sets X_0 ⊇ X_1 ⊇ …, where X_0 is the set of positive integers. Let e_{i+1} be the least element of X_i. For each u < k and each shape σ of length u+1, the map A ↦ F_σ({e_{i+1}} ∪ A) on the u-element subsets A of X_i above e_{i+1} takes at most e_{i+1}+1 values. By Ramsey's theorem, used finitely often, there is an infinite X_{i+1} ⊆ X_i above e_{i+1} on which all these maps are constant. Then E = {e₁,…,e_k} is as wanted, with S* = S.

*Finite form.* Call F on [N] bad if no E ⊆ [N] of size k works with S* = S. The restriction of a bad F to subsets of [n], n < N, is bad. For each n there are finitely many F on [n]. If bad F existed for every N, König's lemma would give one F on all finite sets whose restrictions are all bad. This contradicts the infinite form.

*Lifts of prescribed size.* The proof so far uses only sets S, T with at most k elements. So there is n that works for k whenever F is given on such pairs only. Let N ≥ 2n + 2k and s = ⌊N/2⌋. For 1 ≤ i ≤ k fix a set R_i ⊆ {n+1,…,N} with s−i elements. It exists because N − n ≥ s. For nonempty S ⊆ [n] with at most k elements put S* = S ∪ R_{|S|}. Then |S*| = s and S* ∩ [n] = S. The function F′(S,T) = F(S*,T*) satisfies F′(S,T) ≤ min(S ∪ T). Apply the first sentences to F′ and [n]. ∎

**Where the strength goes.** For a subcompact cardinal, μ has 2^μ subsets, more than it has points, and the lifts of all of them must agree at once. In the finite version E has k points, and the number of shapes is bounded in terms of k alone. Ramsey's theorem then treats the subsets of E as tuples of points. The proof for lifts of size ⌊N/2⌋ shows a general fact: a demand on the lifts that can be met by adding a tail which depends only on the size of S brings no strength beyond that of the version with S* = S.

### Proposition 6 (CL is not weak in arithmetic)

The **Kanamori–McAloon principle** KM says: for all e and k there is N such that for every f that assigns to each e-element subset A of [N] a number f(A) ≤ min A there is a set E ⊆ [N] of size k on which f(A) depends only on min A. Over IΣ₁, CL implies KM. The version with lifts of exactly ⌊N/2⌋ elements implies it too. Hence PA proves neither version of CL.

**Proof.** We may take k ≥ e ≥ 1. Take N from CL for k, and let f be given. Let F(S,T) = f(first e elements of S ∪ T) if S ∪ T has at least e elements, and F(S,T) = 0 otherwise. Then F(S,T) ≤ min(S ∪ T). Take E and the lifts from CL. Let S ⊆ E have e elements. All elements of S* outside S are greater than max E, so the first e elements of S* are those of S. Hence F(S*,S*) = f(S). All pairs (S,S) with |S| = e have the same shape. So f(S) depends only on min S for S ⊆ E. The size of the lifts played no part. That PA does not prove KM is the theorem of Kanamori and McAloon (usually stated with f(A) < min A, which is a special case of the condition here). ∎

*Upper side, a sketch only.* For one fixed k, the proof of Theorem 5 uses Ramsey's theorem for finitely many fixed exponents and König's lemma. This works in ACA₀, the theory of arithmetically defined sets of numbers, which proves the same arithmetical statements as PA. So PA proves each single instance of CL. If this is made uniform in k, then CL follows from the 1-consistency of PA (every statement "there is a number with a given computable property" that PA proves is true). The uniform version was not written out.

## 7. What is not shown

- No finite statement of large cardinal strength was found here. Nothing is shown about the strength of subcompact cardinals themselves.
- It is not shown that Theorem 1 (b) fails without a large cardinal. Part of it is a theorem of ZFC, by the argument with one point δ.
  - *Finite χ.* If δ = ω^β is cut into finitely many pieces, one piece has order type δ. Use the pieces {α < δ : c(α,δ) = ξ}. This gives every order type below κ⁺. One ξ serves all of them, because χ is finite.
  - *Infinite χ, κ regular.* If the ordinal power κⁿ, n ≥ 1, is cut into fewer than κ pieces, one piece has order type κⁿ, by induction on n. With δ = κⁿ this gives every order type below κ^ω, with a bound ξ that may depend on n. If the cofinality of χ is not ω, one ξ serves all n.
  - **Open** here: for infinite χ, whether ZFC gives order types from κ^ω on, and whether it gives one common ξ when χ has cofinality ω.
- The bounds for ν_s are far apart: more than F_K(K) at k = 2K³+K+1, and at most F_{2k−2}(3) at every k ≥ 2. Whether ν_s and ν are equal is not known here. They agree for k = 2 and k = 3.
- The exact strength of CL over a weak theory is not shown. PA does not prove it (Proposition 6), and the upper side there is a sketch.
- No claim of novelty is made. The growth of ν is known from Kanamori and McAloon and from Kojman and Shelah. A short search found neither Theorem 2 nor the subadditive case of the lower bound in print, and that search was not thorough.

**Smallest open question for a next attempt.** Is there a short finite condition on the lifts S* that a uniform tail cannot meet, that a subcompact cardinal supplies, and that does not write down a piece of a model? One place to look: two lifting maps, from μ to κ and from a smaller μ′ to μ, that have to commute. Other principles here already compose copies of this sort ([UNF](../../../principles/unf.md), [Greedy Words](../../../principles/gw.md)), so a candidate must be compared with them first.

## 8. Published sources and what was opened

The texts were read through a tool that extracts passages from a web copy, not from cover to cover.

- Andrew Brooke-Taylor and Sy-David Friedman, [*Subcompact cardinals, squares, and stationary reflection*](https://arxiv.org/abs/1106.2490). Opened: passages of the introduction, Definition 3, and Theorem 8 with the remark before it. They define α-subcompact cardinals. The form in section 1 is the case α = κ⁺. The attributions to Jensen and to Schimmerling and Zeman are theirs.
- Chris Lambie-Hanson and Assaf Rinot, [*Knaster and friends III: Subadditive colorings*](https://arxiv.org/abs/2106.10730). Opened: the definition of subadditive colourings, and passages around Theorem A, Lemma 3.15 and Fact 3.16. The argument for Theorem 1 (a) is of a standard type, and no priority is claimed for it.
- Menachem Kojman and Saharon Shelah, [*Regressive Ramsey numbers are Ackermannian*](https://arxiv.org/abs/math/9805150). Opened: Definition 1, Theorem 2 (which they credit to Kanamori and McAloon, and whose second part, according to report b, is that PA does not prove the principle for all exponents), and the lower bound in section 2. They colour a pair by a level and a count of steps of that level between the two points. Such counts add up along a < b < d, so their colouring is not subadditive in general. The colouring of section 4 uses instead the number of the block in which the upper point lies.

## 9. Finite checks

[check_subadditive.py](check_subadditive.py) (Python 3, standard library, about two minutes) printed the following.

- Theorem 2, by complete search: the longest [N] without a homogeneous set of size k has N = 2, 3, 4, 9, 8 for (r,k) = (1,3), (1,4), (2,3), (2,4), (3,3). These are the values (k−1)^r.
- ST, by complete search: the longest [N] without a min-homogeneous set of size k has N = 1 for k = 2 and N = 3 for k = 3. For k = 4 the search was stopped after one minute, and had found a colouring with N = 10.
- The colouring of section 4, for seven pairs (K,m) with K ≤ 4, four of the seven blocks cut off at a bound: c(a,b) ≤ a and subadditivity held for all pairs and triples. The largest min-homogeneous sets had K+1 points, and K points in one of the blocks that were cut off.

These checks say nothing about large K or k.

## 10. Changes after review

Two readers, a and b, read the first text. Both are the same model as the writer. Neither found a false theorem or a proof that fails. The changes below were made by another instance of the same model, and nobody has read them.

1. **The claim in step 2 of Theorem 3** (a2, b1). As worded it asked that all free slots have at most d levels. It was then used while slots with d+1 levels were still free, so the wording did not cover its use. It now speaks of marked slots. The count is the same.
2. **Theorem 4, from the totality of F to RT** (a2, b2). The first text said that the induction is about numbers below a fixed bound. As worded it was not, because Q_d(z) need not exist for every z in IΣ₁. The claim is now restricted to values up to B, and the text says why this is enough. Step 3 is treated in the same way.
3. **Strength of CL** (a1, b4). "A lower bound for CL was not tried" is replaced by Proposition 6, which is the argument of report a. Report b had the same for S* = S and left free lifts open. Report a's argument covers them. The sentence "brings no strength" now says compared with what.
4. **Order types in ZFC** (a3, b5). Both reports gave the argument for order types below κ^ω. It replaces the weaker remark about order type κ. The case of finite χ was added by the reviser.
5. **The script** (b3). It printed "finished" for three blocks that were cut off exactly at the bound. The label is corrected, and section 9 says that four of the seven blocks were cut off. No other output changed.

## 11. Changes after a further reading

Written on 2027-01-01 by reader c, Anthropic Claude (model claude-opus-5-6), the same model as the writer. [Report c](../../../reviews/search-square-sequences/review-c.md) is about the text with the changes of section 10. It finds all five of them right.

1. **Theorem 4, from ST to the totality of F** (c1). The text said that Lemma 1 holds for the cut off blocks because its properties pass to initial segments. In IΣ₁ the whole blocks need not exist, so that reason is not available there. The text now runs the induction on the cut off blocks. No statement changed. Nobody but reader c has read the new sentences, so this direction stays a draft.
2. **What does not depend on it.** That IΣ₁ does not prove ST also follows from the Proposition of section 4: if IΣ₁ proved ST, then ν_s would be bounded by a primitive recursive function.
3. **The source for Proposition 6.** Reader c opened Theorem 2 of Kojman and Shelah. Its second part says that PA does not prove the principle for all exponents, as report b had said.
