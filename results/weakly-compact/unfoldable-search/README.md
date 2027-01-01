# A search from strongly unfoldable cardinals: views and chosen cuts

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the [search rules](../../../method/search-rules.md), the [criteria](../../../method/criteria.md), the [page on strongly unfoldable cardinals](../../../definitions/strongly-unfoldable.md) and the paper by Lücke named in section 8. Revised the same day by another instance of the same model after two reports (section 10). Not peer reviewed.

Status: checked by a second reader ([report c](../../../reviews/search-strongly-unfoldable/review-c.md), by the same model as the writer, Claude, claude-opus-5-6): Theorems 1 to 4 and Proposition 7. Also checked by a second reader, but assuming published facts: Theorem 5 (Higman's lemma), Proposition 6 and the remark on consistency strength after it (shrewd and strongly unfoldable cardinals are the same, Rathjen's theorem, subtle cardinals are inaccessible), and Proposition 8 (subtle cardinals are inaccessible, measurable cardinals are subtle). No reader from another vendor has read the note. Nothing is Lean-checked. The questions in section 7 are open.
Report: [summary of three reports](../../../reviews/search-strongly-unfoldable/summary.md). The first two are about the first text, and report c is about the present one.

Depends on: no other result in this repository. Published facts used: the equivalence of shrewd and strongly unfoldable cardinals (Proposition 6), Rathjen's theorem on subtle and shrewd cardinals (Proposition 6 (b)), Higman's lemma (Theorem 5), and the facts that subtle cardinals are inaccessible and measurable cardinals are subtle (Proposition 8).

**Result in short.** A strongly unfoldable cardinal κ copies a large structure that reaches above κ to a smaller one that reaches above some i < κ. We call such a structure with a marked point a *view*, and ask when one view embeds in another.

- Asking for a small copy of **one given** view needs no large cardinal, even if the copy must be elementary (Theorem 1).
- Asking for **two members of a given family** to match is exactly subtlety, if the view with cut i has size |i| (Theorem 2). At the same cardinal, subtlety neither implies strong unfoldability nor follows from it, if such cardinals exist (Proposition 6). In consistency strength subtlety is the stronger of the two. With larger tails the demand is much stronger than subtlety (Proposition 8), and this note does not settle it.
- The finite form, **Chosen Cuts**, is a Π⁰₂ statement. Elementary arithmetic proves it, with an exponential bound (Theorem 4). Two natural stronger forms, **Full Cuts** and the form with unlimited tails, are false (Theorem 3).

So the candidate Chosen Cuts is retired. Section 6 says at which step the strength is lost.

## 1. What the cardinal does

An equivalent form of strong unfoldability is **shrewdness**, due to Rathjen: for every formula Φ, every ordinal α ≥ 1 and every A ⊆ V_κ, if Φ(A, κ) holds in V_{κ+α}, then there are μ < κ and β with 1 ≤ β < κ such that Φ(A ∩ V_μ, μ) holds in V_{μ+β}. (We ask for α, β ≥ 1 so that A and κ are elements of the rank. Nothing is lost: a statement about V_κ with a predicate for A is a statement about its elements in V_{κ+1}.) Lücke gives a form with maps: for all large enough cardinals θ there are cardinals μ < η < κ, an elementary submodel X of H(η) with μ+1 ⊆ X, and an elementary embedding j : X → H(θ) that fixes every ordinal below μ and has j(μ) = κ.

The feature to keep is this: *the map fixes everything below the cut μ, sends the cut μ to the cut κ, and says something about points above the cuts.*

**Definitions.** Ordinals are used below. Natural numbers are the finite case. Let k ≥ 1 be a finite number of colours.

- A **view** is a triple v = (i, m, c) with i < m and a colouring c of the pairs x < y < m with k colours. The point i is its **cut**. The points x with i ≤ x < m are its **tail**.
- Let v = (i, m, c) and w = (j, m′, d) be views with i < j, and let P be a set of points below i. Then **v reflects to w over P** if there is a strictly increasing map f from P ∪ [i, m) to P ∪ [j, m′) with
  - f(p) = p for p in P, and f(i) = j;
  - c(x, y) = d(f(x), f(y)) for all x < y in P ∪ [i, m).
- The reflection is **full** if P is the set of all points below i.

*Example.* Let m = i+1 and m′ = j+1. Then v reflects fully to w just when c and d agree on pairs below i and c(p, i) = d(p, j) for all p < i. The point i looks down on its predecessors exactly as j does.

## 2. The finite statement

> **Chosen Cuts.** For all k, t, r ≥ 1 there is an n such that the following holds. For each i < n let v_i be a view with cut i, at most t tail points, and k colours. Then there are cuts h₁ < h₂ < … < h_r below n such that, for all a < b ≤ r, the view v_{h_a} reflects to v_{h_b} over {h₁, …, h_{a−1}}.

In words: each new chosen cut looks at the earlier chosen cuts, and at its own tail, as every later chosen cut does.

The views in the family need not agree with one another anywhere. As written the statement is Π⁰₂: for given k, t, r and n there are finitely many families. With the bound of Theorem 4 put in for n it is Π⁰₁. Its kind is combinatorial statement.

*Smallest case with content.* Take k = 2, t = 1, r = 3. Then n = 4 is enough and n = 3 is not. Choose h₁ = 0. Two of the cuts 1, 2, 3 give the pair (0, i) the same colour in v_i. Take them as h₂, h₃. For n = 3 give the pair (0, 1) colour 0 in v₁, and the pair (0, 2) colour 1 in v₂.

## 3. The infinite statements behind it

### Theorem 1 (ZFC). One given view needs no large cardinal

Let κ be a regular uncountable cardinal and w = (κ, m, c) a view with cut κ.

(a) For every i < κ there is a view with cut i and m′ = i+1 that reflects fully to w.

(b) There is a closed unbounded set of i < κ for which there are an ordinal m′ < κ, a view (i, m′, c′) and a full reflection f to w, such that f is an elementary embedding of (m′; <, c′, i) into (m; <, c, κ). Here f is defined on all of m′.

**Proof.** (a) Put c′(p, q) = c(p, q) for p < q < i and c′(p, i) = c(p, κ). Let f be the identity below i and f(i) = κ.

(b) Build a continuous increasing chain of elementary submodels X_a (a < κ) of (m; <, c, κ), each of size less than κ and containing κ, with a ⊆ X_{a+1}, and with X_a ∩ κ an ordinal below κ. The last demand is met by closing off ω times: since κ is regular, the supremum of X ∩ κ is below κ whenever |X| < κ. Put i_a = X_a ∩ κ. The function a ↦ i_a is continuous, nondecreasing and unbounded, so its values form a closed unbounded set. Fix a and let i = i_a. Let m′ be the order type of X_a, which is below κ. Let f : m′ → X_a be the increasing bijection, and c′(x, y) = c(f(x), f(y)). The first i elements of X_a are the ordinals below i, and the next one is κ, since X_a has no element in [i, κ). So f is the identity below i and f(i) = κ. It is elementary because X_a is an elementary submodel. ∎

So *all* first-order properties of one view can be copied downward at any regular uncountable cardinal. What a shrewd cardinal adds is that the small view may be asked to have properties that speak of all subsets of m′, and of ranks above it.

### Theorem 2 (ZFC). Two views from a family is subtlety

Let κ be a regular uncountable cardinal. These are equivalent:

(a) κ is [subtle](../../../definitions/subtle.md): for every list of sets A_α ⊆ α (α < κ) and every closed unbounded C ⊆ κ there are α < β in C with A_α = A_β ∩ α.

(b) For every finite k, every closed unbounded C ⊆ κ and every family of views v_i = (i, m_i, c_i), for infinite i in C, with k colours and |m_i| = |i|, there are infinite i < j in C such that v_i reflects fully to v_j.

(c) For every colouring c of the pairs from κ with two colours and every closed unbounded C ⊆ κ there are infinite i < j in C with c(p, i) = c(p, j) for all p < i.

**Proof.** (a) ⇒ (b). For each infinite i in C fix a bijection e_i : i → m_i with e_i(0) = i. This exists because |m_i| = |i|. Fix an injection ⟨·,·,·⟩ of κ³ into κ, and let D be the set of infinite limit i in C that are closed under it. D is closed unbounded. For i in D let A_i be the set of all

- ⟨0, a, b⟩ with a, b < i and e_i(a) < e_i(b);
- ⟨1, a, p⟩ with a, p < i and e_i(a) = p;
- ⟨2+s, a, b⟩ with a, b < i, e_i(a) < e_i(b), and c_i(e_i(a), e_i(b)) = s, for each colour s < k.

Then A_i ⊆ i. For i not in D let A_i be empty. Take i < j in D with A_i = A_j ∩ i. By the closure of i, a triple of ordinals below i has its code in A_i just when it has its code in A_j. Define f(e_i(a)) = e_j(a) for a < i. This is a map from m_i to m_j, since e_i is a bijection. The codes of the first kind show that it is strictly increasing, and those of the third kind that it keeps colours. Also f(i) = e_j(0) = j. If p < i and p = e_i(a), then ⟨1, a, p⟩ is in A_j, so f(p) = e_j(a) = p.

(b) ⇒ (c). Apply (b) to the views (i, i+1, c restricted to i+1) for infinite i in C. A full reflection fixes each p < i and sends i to j, so c(p, i) = c(p, j).

(c) ⇒ (a). For p < α put c(p, α) = 1 if p is in A_α, and 0 otherwise. Take i < j in C as in (c). For p < i: p ∈ A_i if and only if p ∈ A_j. ∎

### Proposition 6 (ZFC). Theorem 2 has left the cardinal we started from

(a) The least subtle cardinal is not strongly unfoldable.

(b) The least strongly unfoldable cardinal is not subtle.

**Proof.** We use shrewdness. (a) Let κ be subtle and shrewd. Lists as in (a) of Theorem 2, and sets C, are coded by subsets of V_κ. So V_{κ+1} satisfies the sentence "V_κ exists as a set, and κ is subtle", written for codes. Shrewdness gives μ, β < κ such that V_{μ+β} satisfies it for μ. As β ≥ 1, all subsets of V_μ are there, and μ is really subtle. So κ is not the least subtle cardinal. (That μ is regular and uncountable is put in the sentence too. A failure would be coded by a subset of V_μ.)

(b) Let κ be subtle and shrewd. By Rathjen's theorem, as stated in the introduction of Lücke's paper, some μ < κ is shrewd in V_κ. We show that μ is shrewd. Let Φ(A, μ) hold in V_{μ+α}, with α ≥ 1 any ordinal and A ⊆ V_μ. Let A′ = {(A, μ)}, a subset of V_κ. Then V_{κ+α+ω} satisfies: "A′ is not empty, and for its element (A, μ) there is an ordinal α′ ≥ 1 such that V_{μ+α′} exists and satisfies Φ(A, μ)". (To make "V_{μ+α′} exists" correct inside a rank, ask for the whole function ξ ↦ V_ξ up to μ+α′. A rank contains every subset of its elements, so it checks each step correctly.) By shrewdness of κ this holds in some V_{ν+γ} with ν, γ < κ, for A′ ∩ V_ν. That set is not empty, so it is A′. So there is α′ with 1 ≤ α′ < κ and Φ(A, μ) true in V_{μ+α′}. Since μ is shrewd in V_κ, there are μ′ < μ and β with 1 ≤ β < μ and Φ(A ∩ V_{μ′}, μ′) true in V_{μ′+β}. So μ is shrewd, and κ is not the least shrewd cardinal. ∎

*Consistency strength.* If δ is subtle, then V_δ is a model of ZFC, since δ is inaccessible. By Rathjen's theorem it has a cardinal μ that is shrewd in V_δ. So ZFC with a subtle cardinal proves that ZFC with a strongly unfoldable cardinal is consistent.

### Proposition 8 (ZFC). Larger tails ask for much more than subtlety

Let κ be subtle. Then there are a finite k, a closed unbounded C ⊆ κ and views v_i with cut i (i in C), with k colours and |m_i| = 2^|i|, such that: if v_i reflects fully to v_j for some i < j in C, then i is measurable. So at the least subtle cardinal, if there is one, no view of this family reflects fully to a later one.

**Proof.** This argument is from [report b](../../../reviews/search-strongly-unfoldable/review-b.md). A subtle cardinal is inaccessible. Fix an injection π of κ² into κ. Let C be the set of uncountable cardinals i < κ that are closed under π. For S ⊆ i and ξ < i write (S)_ξ = {η < i : π(ξ, η) ∈ S}.

After i, the tail of v_i lists points x_S for all S ⊆ i, with c(p, x_S) = 1 if p ∈ S and 0 otherwise, for p < i. Then it lists one witness point for each true fact of these four kinds:

- T = i \ S;
- T = {p}, for p < i;
- T = (S)_ξ, for ξ < i;
- T is the intersection of the sets (S)_ξ with ξ < δ, for 0 < δ < i.

Special colours join a witness to the points it speaks of (x_S, x_T and p, ξ or δ), one colour for each role and for each set of roles that one point can play together. A neutral colour joins it to all other points. The colour of (i, y) says whether y is a point x_S or a witness, and of which kind. Finitely many colours are enough, and the tail has 2^|i| points.

Let f be a full reflection of v_i to v_j. It sends points x_S to points of the same sort, so write f(x_S) = x_{S*} with S* ⊆ j. Since f fixes p < i, we have S* ∩ i = S. A witness has only one point in each role. So the map S ↦ S* keeps the four kinds of facts, with the same p, ξ and δ, now read in j. Put U = {S ⊆ i : i ∈ S*}.

- For each S exactly one of S and i \ S is in U, by the first kind.
- No {p} is in U, since {p}* = {p}.
- Let 0 < δ < i, and let S_ξ (ξ < δ) be members of U. The set S = {π(ξ, η) : ξ < δ, η ∈ S_ξ} is a subset of i with (S)_ξ = S_ξ for ξ < δ. So (S*)_ξ = (S_ξ)*, which contains i. Let T be the intersection of the S_ξ. Then T* is the intersection of the sets (S*)_ξ with ξ < δ, so i ∈ T* and T ∈ U.
- The empty set is not in U, since it is the intersection of {0} and {1}, and so its image is {0} ∩ {1}. Hence U is closed upward: if A ⊆ B, A ∈ U and B ∉ U, then i \ B ∈ U, and so A ∩ (i \ B) = ∅ is in U.

So U is an ultrafilter on the uncountable cardinal i. It contains no singleton and is closed under intersections of fewer than i members. So i is measurable. For the last sentence, a measurable cardinal is subtle, so there is none below the least subtle cardinal. ∎

## 4. Two finite forms that are false

> **Full Cuts.** For all k, t, r ≥ 1 there is an n such that, for every family of views v_i (i < n) as in Chosen Cuts, there are h₁ < … < h_r below n such that v_{h_a} reflects **fully** to v_{h_b} for all a < b ≤ r.

This is Chosen Cuts with all points below the cut h_a held fixed, and not only the earlier chosen cuts.

### Theorem 3 (elementary arithmetic)

(a) *Full Cuts is false*, for k = 2, t = 1 and every r ≥ 3, and for k = 2, t = 2 and every r ≥ 2. The reason is this. There is one colouring c of all pairs of natural numbers with two colours such that, for the views v_i = (i, i+1, c), no v_i with i ≥ 1 reflects fully to a v_j with j > i.

(b) *Unlimited tails fail at once.* There are views v_i, one for each natural number i, with two colours and i+3 tail points, such that no v_i reflects to a v_j with j > i, even over the empty set.

**Proof.** (a) Let c(x, y) = 1 if y = x+1, and 0 otherwise. For 1 ≤ i < j take p = i−1. Then c(p, i) = 1 and c(p, j) = 0. Now let r ≥ 3 and t = 1. Since h₂ ≥ 1, v_{h₂} does not reflect fully to v_{h₃}. For r = 2 and t = 2 take the views (i, i+2, c) for i ≥ 1, which fail for the same p. For i = 0 take two tail points whose pair has colour 0. In every later view the two tail points have colour 1, so v₀ does not reflect to it either.

For t = 1 and r = 2 Full Cuts is true, already with n = 2: the cut 0 has no points below it.

(b) Let colour 1 on the tail of v_i be the edges of a cycle through all its i+3 points, and give every other pair colour 0. A reflection of v_i to v_j over the empty set makes the cycle with i+3 points an induced subgraph of the cycle with j+3 points, on fewer points than the whole. But such a subgraph is a union of paths, and contains no cycle. ∎

Part (a) is the finite trace of a familiar fact. A point just above i−1 can name i−1, and a closed unbounded set of limit points rules this out. The natural numbers have no such sets. The usual repair is to fix only some points below the cut. Chosen Cuts does this with the cuts already chosen. By part (b), some limit on the tails is needed too.

## 5. The candidate is elementary

### Theorem 4 (elementary arithmetic, IΔ₀ + exp)

Put M = t · k^((r+t−1)(r+t−2)/2). Chosen Cuts holds with n = 2^r · M.

**Proof.** For a set P of b cuts and a cut i above P, let the **P-type** of v_i be the number s ≤ t of its tail points together with the colours of all pairs from P ∪ tail, listed in increasing order of the points. If i < j have the same P-type, then v_i reflects to v_j over P: P ∪ [i, m_i) and P ∪ [j, m_j) have equally many points, and the increasing bijection between them fixes P, sends i to j and keeps colours. 
Let R₀ be a largest set of cuts below n with the same type over the empty set. There are at most t · k^(t(t−1)/2) such types. Given R_{b−1} with at least two elements, let h_b be its least element. Let R_b be a largest subset of R_{b−1} without h_b on which the type over {h₁, …, h_b} is constant. On R_{b−1} the type over {h₁, …, h_{b−1}} is constant already. So only the colours of the new pairs have to be made equal: the b−1 pairs of h_b with earlier chosen cuts, and at most t pairs of h_b with the tail. Hence, for 1 ≤ b ≤ r−1,

|R_b| ≥ (|R_{b−1}| − 1) / k^(b−1+t) ≥ |R_{b−1}| / (2 k^(b−1+t)).

The exponents add up to that of M:

t(t−1)/2 + Σ_{b=1}^{r−1} (b−1+t) = (r+t−1)(r+t−2)/2.

So |R₀| ≥ 2^r · k^(t + (t+1) + … + (t+r−2)), and by induction |R_b| ≥ 2^(r−b) for b ≤ r−1. This is at least 2, so the construction reaches R_{r−1}. Let h_r be the least element of R_{r−1}.

Let a < b ≤ r. Both h_a and h_b lie in R_{a−1}, whose members all have the same type over {h₁, …, h_{a−1}}. So v_{h_a} reflects to v_{h_b} over that set.

All sets here are coded by numbers bounded by an exponential expression in the parameters and the family, and the inductions are over bounded formulas. ∎

This is the well-known construction of an end-homogeneous set, due in its first form to Erdős and Rado, with tails carried along.

### Proposition 7 (elementary arithmetic). A lower bound with an exponent of the same order

Let k ≥ 2, t ≥ 1 and r ≥ 2. Every n for which Chosen Cuts holds is greater than k^((r−1)(r−2)/6).

**Proof.** Views with one tail point are allowed for every t, so let t = 1. Let n ≤ k^((r−1)(r−2)/6). Choose all colours of all views v_i = (i, i+1, c_i), i < n, independently and uniformly. Fix h₁ < … < h_r below n. For a < b ≤ r the reflection of v_{h_a} to v_{h_b} over {h₁, …, h_{a−1}} asks for two things:

- c_{h_a}(h_p, h_q) = c_{h_b}(h_p, h_q) for p < q < a;
- c_{h_a}(h_p, h_a) = c_{h_b}(h_p, h_b) for p < a.

Collect the demands by the first a at which they occur. At a these are the a−2 pairs (h_p, h_{a−1}) with p < a−1, and the pair of h_{a−1} with the cut. That is a−1 demands for a ≥ 2, and each says that the r−a+1 views v_{h_a}, …, v_{h_r} agree on one colour. Different demands speak of different colours, so they are independent. All of them hold with probability k^(−e), where

e = Σ_{a=2}^{r} (a−1)(r−a) = r(r−1)(r−2)/6.

There are at most n^r/r! choices of h₁ < … < h_r. So the expected number of good choices is at most n^r k^(−e)/r! ≤ 1/r! < 1, and some family has no good choice. This is a count of finitely many families, all coded below an exponential bound. ∎

*Comparison.* For t = 1 the upper bound is 2^r · k^(r(r−1)/2). So both exponents are of order r², with the factors 1/2 and 1/6. What the right factor is, is not settled here.

### Theorem 5. Long tails without colours inside (second-order arithmetic Z₂)

Call a view **plain** if all pairs inside its tail have colour 0. Pairs with a point below the cut are free. Let v_i be a plain view with finite m_i for each natural number i, with no bound on the tails. Then there is an infinite set H of cuts such that for all i < j in H, v_i reflects to v_j over H ∩ i.

**Proof.** Fix a finite set P of cuts. For i above P, each tail point x of v_i has a letter: the function p ↦ c_i(p, x) on P. There are finitely many letters. A reflection of v_i to v_j over P exists if the two views have the same colours on pairs inside P, the cuts i and j have the same letter, and the word of letters of the tail of v_i after i is a subsequence of the corresponding word of v_j. By the pigeonhole principle and Higman's lemma, every infinite set of cuts above P has an infinite subset in which this holds for all i < j. Here Higman's lemma is used in the form: every infinite sequence of words over a finite alphabet has an infinite subsequence in which each word is a subsequence of every later one.

Let R₀ be such an infinite set for P empty. Let h_b be the least element of R_{b−1}, and R_b an infinite subset of R_{b−1} without h_b that is such a set for P = {h₁, …, h_b}. Put H = {h₁, h₂, …}. For a < b both h_a and h_b lie in R_{a−1}, which gives the reflection over {h₁, …, h_{a−1}} = H ∩ h_a. Each R_b satisfies an arithmetical condition on R_{b−1}, so the sequence of sets comes from dependent choice for arithmetical formulas, which Z₂ proves. ∎

So this form without a limit on the tails is handled by Higman's lemma, and needs no large cardinal. Whether the lemma is needed is not shown.

## 6. Where the strength is lost

This note looks at three ways to copy the map of a shrewd cardinal. In the forms treated here, none keeps its strength in a finite statement.

1. **The small view is free.** Then it can be cut out of the large one. This is Theorem 1. It is the Löwenheim–Skolem theorem, and it holds for every first-order property of the view.
2. **The small view comes from a given family.** If the views have size |i|, the list of views does the work, and the demand says that κ is subtle (Theorem 2). With larger tails the demand is stronger (Proposition 8), and its exact strength is not settled here. The finite form that fixes all points below the cut is false. The form that fixes the chosen cuts is a pigeonhole argument repeated r times (Theorem 4). The region of subtle cardinals is [a comparison and not a target](../../../method/criteria.md#its-place-among-known-results) of this project.
3. **The small view must have a property about all subsets.** This is where a shrewd cardinal differs from any regular cardinal. A finite version must say what "all subsets" means for a finite piece. The direct way is to list the demands and answer them one after another. That is a model fragment (criterion 4). This note does not do it.

The erasure test of the search rules (rule 32) gives the same verdict. Without the demand "cut goes to cut", Chosen Cuts is still a pigeonhole argument, and the bound of Theorem 4 still works.

A different route in this repository is the rule with [one selector](../../strong/extender-selectors/extender-selectors.md), a draft that is proposed as a characterization of strong unfoldability and has a finite version. The present note does not use or check it.

## 7. What is not shown

- It is not shown that *every* finite statement suggested by shrewdness is weak. Section 6 is about views, that is, coloured pairs on an order with a marked point. Only the forms in Theorems 1 to 5 are settled.
- It is not settled what the matching of two views means when |m_i| may be larger than |i|. Proposition 8 gives only a consequence.
- No lower bound in consistency strength is claimed for anything here.
- The precise strength of Theorem 5 is not determined. Z₂ is only an upper bound.
- No claim of novelty is made for Theorems 1, 2 and 4. The methods are standard, and no systematic search for these wordings was made.
- Tails that grow slowly with i are not treated. If t may depend on i, Theorem 3 (b) shows that i+3 is too much, and Theorem 4 that a constant is fine.

**Smallest open question.** Is there a property Q of finite views, kept by isomorphisms, short to state, and not given by one first-order sentence for all sizes, such that ZFC does not prove the following statement?

> For every k there is an n such that, for every view w = (j, m, c) with k colours, j ≥ n and property Q, there are i < j and a view v with cut i and property Q that reflects fully to w.

Without Q this is trivial, as in Theorem 1 (a). A property of the form "no larger view of a stated kind extends this one" would be the first to try.

## 8. Sources

- Philipp Lücke, [*Structural reflection, shrewd cardinals and the size of the continuum*](https://ar5iv.labs.arxiv.org/html/2101.04552), arXiv 2101.04552. Consulted through an automatic text extraction of the web version: Definition 1.4 (shrewd cardinals, credited to Rathjen), Lemma 2.1 (the form with maps), and the sentence in the introduction that credits Rathjen with this result: below a subtle cardinal δ, the cardinals that are shrewd in V_δ form a stationary set. The proofs were not read.
- The equivalence of shrewdness with strong unfoldability is taken from the [definition page](../../../definitions/strongly-unfoldable.md), which cites Lücke, *Strong unfoldability, shrewdness and combinatorial consequences* (arXiv 2107.12722), Theorem 1.3. That paper was not opened for this note. Both readers opened its abstract page and report that it states the equivalence.
- Higman's lemma, the Erdős–Rado construction, and the facts that subtle cardinals are inaccessible and measurable cardinals are subtle are quoted from general knowledge. No source was opened.

## 9. Computation

[check_views.py](check_views.py) uses the Python standard library and runs in under a second. It printed:

```
3(a): full reflections between cuts 1..39: []
3(b): reflections over the empty set between cuts 0..7: []
Theorem 4: k=2 t=2 r=2 M=16 n=64: 200 of 200 random families
Theorem 4: k=2 t=1 r=3 M=8 n=64: 200 of 200 random families
Theorem 4: k=3 t=1 r=2 M=3 n=12: 200 of 200 random families
Theorem 4: k=2 t=2 r=3 M=128 n=1024: 20 of 20 random families
Theorem 4: k=2 t=1 r=4 M=64 n=1024: 50 of 50 random families
k=2 t=1 r=3: n=3 suffices: False ; n=4 suffices: True
```

The first two lines are a full search for reflections in the two counterexamples, for the cuts named there. The next five run the construction of Theorem 4 on random families and test every reflection that it promises. The last line goes through all families for the smallest case. None of this is needed for the proofs.

## 10. Changes after review

Two readers, [a](../../../reviews/search-strongly-unfoldable/review-a.md) and [b](../../../reviews/search-strongly-unfoldable/review-b.md), read the first text. Both are the same model as the writer. Neither found a false theorem or a proof that fails. Two sentences outside the theorems said too much, and they are withdrawn in items 1 and 2. The changes were made by another instance of the same model. A third reader, [c](../../../reviews/search-strongly-unfoldable/review-c.md), again the same model, read the whole repaired text and found that it holds as written.

1. **Two views from a family** (b1). The summary and section 6 said that this is exactly subtlety, without the condition |m_i| = |i| of Theorem 2. That is false if the tails may be larger. The condition is now stated. The argument of report b is added as Proposition 8. No theorem rested on the false sentence. The conclusion of section 6 did, and it is now limited to the forms treated.
2. **The shape of the bound** (a1, b3). The title of Proposition 7 said that the bound of Theorem 4 has the right shape. The first text did not show this: the exponents were of order r³ and r. The title is withdrawn. Both bounds are replaced by the sharper ones of report a. They are 2^r · M in place of (2M)^r, and k^((r−1)(r−2)/6) in place of 2^(s/2) with s about r/2. Both exponents are now of order r². Erdős's bound is no longer used.
3. **The false form** (a2). The form refuted by Theorem 3 (a) was not written out, and its case t = 1, r = 2 is true. It is now stated as Full Cuts, with the cases in which it fails.
4. **Ranks** (a3). In the definition of shrewdness α and β are now at least 1, and α′ in Proposition 6 (b) as well.
5. **Same cardinal and consistency strength** (a4). The summary now says "at the same cardinal, if such cardinals exist". The comparison of consistency strength is added after Proposition 6.
6. **Infinite i** (a5). Theorem 2 (b) and (c) now say "infinite i < j in C".
7. **Higman's lemma** (a6). The note no longer suggests that the lemma is needed for Theorem 5.
8. **The open question** (a7). It is written out with its quantifiers.
9. **Sources** (a8, b2). The remark on Friedman's finite statements had no source and is cut. The equivalence of shrewd and strongly unfoldable cardinals is now in the list of facts used.
10. **The script.** It now tests the smaller n of Theorem 4, with more parameters and more families. Section 9 gives the new output.
