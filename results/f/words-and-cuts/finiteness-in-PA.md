# From Expression Colors to F inside PA, and the uniform step behind reflection in Lean

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the sources listed next. Revised the same day by a separate job of the same model after two reports; [§13](#13-changes-after-review) lists every change. A third reader, again the same model, made two small changes of wording, listed in [§14](#14-changes-after-the-third-reading). Nothing here is peer reviewed.

Status: two claims, two statuses. **Part A** (Theorem A, Lemmas 1 and 2, Theorem 3, Corollaries 4 and 5): checked by a second reader (three reports). **Part B** (Theorem B, Lemmas 6 and 7, Theorem 8, Corollary 9): checked by a second reader. Two reports named small repairs in part B. A third reader read the repaired text, which is the one below, and found that it holds as written. All three readers are Claude (claude-opus-5-6), the same model as the writer. The sketch at the end of §10 is not covered, and the remark after Corollary 9 rests on Lean theorems with the status reported by the source.

Report: [summary of three reports](../../../reviews/fc-to-f-in-pa/summary.md); the reading of the present text is [report c](../../../reviews/fc-to-f-in-pa/review-c.md)

Depends on: for part A, nothing outside this note except the two statements. For part B, the clauses of partial truth for bounded formulas, which are lemmas of the library Foundation (§8), and, for the remark after Corollary 9 only, the Lean theorems named there.

Made from: [F as a coloring of expressions](../../program/quantifier-tradeoffs/F.md), called **C** below, whose argument is followed and repaired; [Terms, section 1](Terms.md#1-just-one-global-color-rule); the two reports on C and [their summary](../../../reviews/2026-12-31-claude-f-expression-and-partial-forms-summary.md), which found the gap and proposed the repair carried out here; [the summary on the Lean statements](../../../reviews/2026-12-31-claude-f-lean-statements-summary.md); [REFLECTION.md](../../../lean/cardinals/REFLECTION.md) and the Lean files named in part B; source files of the library Foundation, named in §8. Script: [finiteness_check.py](finiteness_check.py).

## 0. What is shown

[PA](../../../definitions/peano-arithmetic.md) is Peano arithmetic. F(k) and FC(k) are the finite principles with k marks, stated in §1.

**Theorem A.** PA proves: for every k ≥ 3, FC(k+1) implies F(k). If FC(k+1) holds with a palette that has s colors below the last one, then F(k) has a table with at most B(s,m) elements, where m is the number of 4-element subsets of a set of k+1 marks and

$$B(0,m)=1,\qquad B(s,m)=1+m\sum_{j<2^s}B(s-1,m)^j\qquad(s\ge1).$$

Moreover $B(s,m)\le(2m+1)^{2^{s(s+1)/2}-1}$. For k ≤ 2, FC(4) implies F(k). In the other direction F(k) implies FC(k) for every k. So PA proves that F and FC are equivalent.

**ACA₀ is not used**, and neither is its conservativity over PA. Every infinite object in the proof is given by one fixed formula of arithmetic, and every induction is an instance of the induction scheme of PA, with k, s and all codes as variables.

**Theorem B.** Let T be a set theory that contains Zermelo set theory and has a Σ₁ list of axioms. PA proves: for every code σ of a prenex Σ₁ sentence, T proves "σ read on ω is equivalent to: partial truth, read on ω, holds of the code of σ". Hence PA proves that the sentence used in Lean for T is equivalent to R(T), the sentence "every prenex Σ₁ sentence whose reading on ω is provable in T is true". Here *prenex* means: one unbounded quantifier "some y", followed by a bounded formula. Other Σ₁ sentences are treated in a sketch only, at the end of §10.

The gap that Theorem A closes: C bounds the size of *every* algebra with s ordinary levels, by induction on s. That induction speaks about all algebras, which are sets of numbers. ACA₀ has induction only for formulas without set quantifiers. Here the induction speaks about the images of **one** algebra under finite products of its left multiplications. These images are indexed by finite sequences, which are numbers.

# Part A

## 1. The two statements and conventions

**F(k).** There are a finite set with an element e and a binary operation such that ex = x, xe = e, x(yz) = (xy)(xz). Write L_x(y) = xy and U_x = L_x³, so U_x(y) = x(x(xy)). The relation x ≤ y, defined by U_x(y) = e, is a total preorder. Its classes are the levels. There are k marked levels below the level of e. For marked a < b < c some x has x, xx, x(xx) at the levels a, b, c. For marked a < b < c < d some such x also has: if y is below c then xy is below d. ([Source](../full-domain-triples/README.md#the-finite-question).)

**Terms.** Let K be the number of marks in FC. The letters are $q_{ijlr}$ for i < j < l < r < K. There are m = K(K−1)(K−2)(K−3)/24 of them. A term is built from e and the letters with one binary operation. Terms are coded by numbers, and we do not distinguish a term from its code. Write t ≡ u if finitely many single uses of the three laws, at any place inside the term, turn t into u.

**FC(K).** There are s and marks $c_0<\dots<c_{K-1}<s$ such that for every N the first N constraints can be satisfied by a coloring with colors 0,…,s. The constraints, in a fixed primitive recursive list $\kappa_0,\kappa_1,\dots$, are all instances of the following, for terms x, y, u.

* (C0) h(t) = h(t′), if t′ comes from t by one use of a law at one place.
* (C1) If h(u) = s then h(xu) = s.
* (C2) h(x(x(xy))) = s if and only if h(x) ≤ h(y).
* (C3) For q = $q_{ijlr}$: h(q) = c_i, h(qq) = c_j, h(q(qq)) = c_l, and if h(y) < c_l then h(qy) < c_r.

Each constraint mentions finitely many terms.

**Contexts.** A context C is a term with exactly one hole. C[t] is C with t in the hole. Its depth is the number of product nodes above the hole.

## 2. An arithmetical coloring of all terms

Let M(N) be a nondecreasing primitive recursive function such that all terms in $\kappa_0,\dots,\kappa_{N-1}$ have codes below M(N). Fix s and the marks as in FC(K). A *solution at stage N* is a finite function g from {0,…,ℓ−1} to {0,…,s}, for some ℓ ≥ M(N), that satisfies $\kappa_0,\dots,\kappa_{N-1}$. A solution may be extended to more numbers in any way.

For a finite sequence σ of colors let E(σ) say: for every N there is a solution at stage N that extends σ. One can bound the length and hence the code of that solution, so E is a Π₁ formula.

1. E holds of the empty sequence. This is FC(K).
2. If E(σ), and σ has length n, then E(σ⌢c) for some color c. Otherwise for each c ≤ s there is N_c such that no solution at stage N_c extends σ⌢c. Let N be the largest N_c. Take a solution g at stage N that extends σ and is longer than n. With c = g(n) this is a solution at stage N_c that extends σ⌢c, a contradiction.

By induction, for every n some σ of length n has E(σ). Let λ(n) be the lexicographically least one. Then λ(n+1) restricted to n has E, so it is not before λ(n). By step 2 some λ(n)⌢c has E, so λ(n+1) is not after λ(n)⌢c. Hence λ(n+1) extends λ(n). Define **h(t) = the entry of λ(t+1) at place t.** The graph of h is a fixed Δ₂ formula with parameters s and the marks.

h satisfies every constraint: given κ_i, take n ≥ M(i+1). Some solution at stage i+1 extends λ(n). It satisfies κ_i and agrees with h on the terms in κ_i. From (C0), by induction on the number of uses of the laws, t ≡ u implies h(t) = h(u).

This replaces the infinite branch in C. No set exists here, only a formula for h.

## 3. The quotient

Only (C0), (C1) and (C2) are used in this section. A term t is *top* if h(t) = s. In the free algebra each L_z satisfies z(xy) ≡ (zx)(zy), so applying this three times gives $z(U_xy)\equiv U_{zx}(zy)$.

1. **e is top.** e(e(ee)) ≡ e and h(e) ≤ h(e), so (C2) gives h(e) = s.
2. **Weak monotonicity.** If h(x) ≤ h(y) then h(zx) ≤ h(zy). Indeed U_x y is top, so z(U_x y) ≡ U_{zx}(zy) is top by (C1). Use (C2).
3. **A top t has h(tu) = h(u) for every u.** First, if tu is top then t(tu) and t(t(tu)) are top by (C1), so s = h(t) ≤ h(u) by (C2). So h(u) < s gives h(tu) < s. Now let h(u) < h(v). By (C2), U_v u is not top. So t(U_v u) ≡ U_{tv}(tu) is not top. By (C2), h(tu) < h(tv). With step 2, h(u) ↦ h(tu) is a strictly increasing map from the finite set of used colors to itself. Such a map is the identity.
4. **h(C[tu]) = h(C[u]) for every context C, every top t and every u.** Induct on the depth d of C. The induction formula is: for all C of depth d, all top t, all u. For d = 0 this is step 3. Let C have depth d+1.
   * If C = C′[y·], then C[tu] = C′[y(tu)] ≡ C′[(yt)(yu)]. The term yt is top by (C1). By induction this has the color of C′[yu] = C[u].
   * If C = C′[·y], note t(uy) ≡ (tu)(ty) ≡ ((tu)t)((tu)y). Both t and (tu)t are top. By induction, h(C′[uy]) = h(C′[t(uy)]) = h(C′[((tu)t)((tu)y)]) = h(C′[(tu)y]).
5. **h(C[t]) = h(C[t′]) for all top t, t′ and all C.** Induct on the depth. For depth 0 both colors are s. If C = C′[y·], then yt and yt′ are top, so use induction. If C = C′[·y], both colors are h(C′[y]) by step 4.

Put t ∼ u if h(C[t]) = h(C[u]) for every context C. This is an arithmetical relation. It contains ≡. It is a congruence, because a context inside a context is a context. With the empty context, t ∼ u implies h(t) = h(u). So by steps 1 and 5 the class of e is exactly the set of top terms.

Let **A** be the set of all terms that are the least code in their ∼-class, with the product "least term ∼ xy". Put δ(x) = h(x). Let val(t) be the least term in the class of t. All these are given by fixed formulas of arithmetic. We have:

* (H1) ex = x, xe = e, x(yz) = (xy)(xz) in A. (Write e also for val(e).)
* (H2) δ maps A to {0,…,s}, and δ(x) = s if and only if x = e.
* (H3) U_x(y) = e if and only if δ(x) ≤ δ(y).
* (H4) There are m elements g_1,…,g_m of A such that every element of A is val(t) for some term t over e and letters for the g_i. Here val respects products.

## 4. Level facts

From here to the end of §6, A is any structure with (H1) to (H4) whose elements, product, δ and val are given by formulas of arithmetic. (So §§4 to 6 are a scheme: one proof in PA for each choice of these formulas. We need it once.)

For a finite sequence w = (p_1,…,p_n) of elements of A put $H_w=L_{p_n}\cdots L_{p_1}$ and $A_w=H_w[A]$. For the empty w, H_w is the identity and A_w = A. Write wp for w with p added at the end. Then

$$H_{wp}=L_pH_w,\qquad A_{wp}=L_p[A_w].\tag{1}$$

By induction on n, H = H_w satisfies H(xy) = H(x)H(y) and H(e) = e. So **A_w contains e and is closed under the product**, and

$$HU_y=U_{H(y)}H .\tag{2}$$

Let x, y be in A and H = H_w.

* **(L1)** If δ(x) ≤ δ(y) then δ(Hx) ≤ δ(Hy). Proof: e = H(U_x y) = U_{Hx}(Hy).
* **(L2)** If δ(x) < δ(y), then w′ = U_y(x) is not e and δ(w′) = δ(x).
  Proof. By (H3), w′ ≠ e, U_x y = e and U_y y = e. We use (2) for the product of left multiplications U_y and for U_x.
  * $U_yL_y=L_{U_y(y)}U_y=L_eU_y=U_y$, so $U_yU_y=U_y$ and U_y(w′) = w′ ≠ e. By (H3), δ(w′) < δ(y), so U_{w′}(y) = e.
  * $U_yU_x=U_{U_y(x)}U_y=U_{w'}U_y$. This is the identity that C leaves out.
  * $U_{w'}U_y=U_{U_{w'}(y)}U_{w'}=U_eU_{w'}=U_{w'}$. So U_{w′} = U_yU_x, and U_{w′}(x) = U_y(U_x(x)) = U_y(e) = e. Hence δ(w′) ≤ δ(x).
  * $U_xU_y=U_{U_x(y)}U_x=U_x$. So U_x(w′) = U_x(U_y(x)) = U_x(x) = e. Hence δ(x) ≤ δ(w′).
* **(L3)** If δ(x) < δ(y) and Hx ≠ e then δ(Hx) < δ(Hy). Proof: with w′ from (L2), δ(Hw′) = δ(Hx) by (L1) used twice. So Hw′ ≠ e. By (2), Hw′ = U_{Hy}(Hx). So δ(Hy) ≤ δ(Hx) fails.
* **(L4)** δ(x) ≤ δ(Hx). Proof: by (L1) the level of Hx depends only on the level of x. If (L4) fails, take a failing x of least level a, and let b = δ(Hx) < a. By (L1), δ(H(Hx)) ≤ δ(Hx) < s, so H(Hx) ≠ e. Now (L3), for the pair Hx, x, gives δ(H(Hx)) < δ(Hx) = b. So Hx fails too and has a smaller level.
* **(L5)** If δ(x) < δ(p) then δ(px) = δ(x). Proof: by (L4), δ(x) ≤ δ(px) ≤ δ(p(px)) ≤ δ(U_p x), and δ(U_p x) = δ(x) by (L2).

Let S_w be the set of all δ(x) with x in A_w and x ≠ e. It is a subset of {0,…,s−1}, so it has a code. Its members are the *ordinary levels of A_w*. Let S_w be nonempty with largest member M.

* **(L6)** If p is in A_w and p ≠ e, then px = e for every x in A_w with δ(x) = M. Proof: suppose px ≠ e. Since px is in A_w, δ(px) ≤ M, so δ(px) = M by (L4). By (L1), L_p then keeps level M, so δ(U_p x) = M. But δ(p) ≤ M = δ(x), so U_p x = e, a contradiction.
* **(L7)** If p is in A_w and p ≠ e, then A_{wp} has fewer ordinary levels than A_w. Proof: by (L1), L_p acts on levels. By (L6) it sends M to s. So each ordinary level of A_{wp} is the image of a member of S_w other than M.

## 5. Paths

A *path in A_w* is a finite sequence x_1,…,x_n of elements of A_w, none equal to e, with elements y_1,…,y_{n−1} of A_w such that x_{i+1} = x_i y_i.

**Lemma 1.** For every r: for every w, if A_w has at most r ordinary levels, then every path in A_w has at most $2^r-1$ terms.

*Proof.* Induct on r. The induction formula is the displayed statement after "for every r". It quantifies over w and over codes of paths, so it is arithmetical.

If r = 0 then A_w = {e}, and only the empty path exists. Let the claim hold for r, and let A_w have at most r+1 ordinary levels. If it has none, we are done. Otherwise let M be the largest, and choose p in A_w with δ(p) = M. By (L7), A_{wp} has at most r ordinary levels. Let x_1,…,x_n be a path in A_w with multipliers y_i.

*Case 1: no px_i is e.* Then px_1,…,px_n is a path in A_{wp}, since p(x_i y_i) = (px_i)(py_i). So n ≤ 2^r − 1.

*Case 2.* Let i be least with px_i = e. As in case 1, px_1,…,px_{i−1} is a path in A_{wp}, so i − 1 ≤ 2^r − 1. By (L5), δ(x_i) < M is impossible. So δ(x_i) = M. Put v = w x_i, so A_v = L_{x_i}[A_w]. By (L7) it has at most r ordinary levels. We claim that x_{i+1},…,x_n is a path in A_v. First, x_{i+1} = x_i y_i is in A_v. Next, let j > i, j < n, and let x_j = x_i z with z in A_w. By (L6), applied to x_j, we have x_j x_i = e. So
$$x_j(x_iy_j)=(x_jx_i)(x_jy_j)=x_jy_j=x_{j+1}.$$
So x_{j+1} is the product of x_j with the multiplier x_i y_j, which is in A_v. And x_{j+1} = (x_i z)(x_i y_j) = x_i(z y_j) is in A_v. This proves the claim. So n − i ≤ 2^r − 1.

Together n ≤ (2^r − 1) + 1 + (2^r − 1) = 2^{r+1} − 1. ∎

## 6. Size

**Lemma 2.** For every r: for every w, if A_w has at most r ordinary levels, then every finite list of distinct elements of A_w has length at most B(r,m).

*Proof.* Induct on r. The formula is again arithmetical. For r = 0, A_w = {e} and B(0,m) = 1. Let the claim hold for r, let A_w have at most r+1 ordinary levels, and put b = B(r,m).

*(a) Every x ≠ e in A_w is the last term of a path in A_w whose first term is some H_w(g_i).* By (H4) and the definition of A_w, x = H_w(val(t)) for a term t. Induct on t. The term e gives e, which is excluded. A letter gives H_w(g_i). Let t = t_1t_2, and let x = x_1x_2 with x_i = H_w(val(t_i)). Since x_1e = e, x_2 ≠ e. If x_1 = e then x = x_2, and we use t_2. Otherwise take the path for x_1 and add x = x_1x_2 at the end.

*(b) Few successors.* If x ≠ e is in A_w, all products xy with y in A_w lie in A_{wx}. By (L7) and induction, A_{wx} has at most b elements. For z in A_{wx} let ν_x(z) < b be the number of elements of A_{wx} with a smaller code than z.

*(c) Counting.* To a path x_1,…,x_{j+1} that starts at some H_w(g_i) assign the sequence (i, ν_{x_1}(x_2),…,ν_{x_j}(x_{j+1})), with i least. The sequence determines the path, term by term. By Lemma 1, j + 1 ≤ 2^{r+1} − 1, so j < 2^{r+1}. There are at most $m\sum_{j<2^{r+1}}b^j$ such sequences. By (a), each element of A_w other than e gets a sequence of a path that ends in it, for example the one of least code. Different elements get different sequences. With e this gives B(r+1,m). The pigeonhole principle for coded finite sets is provable in PA. ∎

**Theorem 3.** A has at most B(s,m) elements. So some number codes the whole structure A as a finite table.

*Proof.* A is A_w for the empty w, and it has at most s ordinary levels. B is primitive recursive, so PA proves that B(s,m) exists. By Lemma 2 there is a largest n such that some list of distinct elements of A has length n, and n ≤ B(s,m). A list of that length contains all of A. Replace its elements by 0,…,n−1. The product, the element e and the levels become finite coded functions. ∎

**The closed bound.** If m = 0, B(s,0) = 1. Let m ≥ 1. We show $B(s,m)\le(2m+1)^{E_s}$ with $E_s=2^{s(s+1)/2}-1$. For s = 0 both sides are 1. For s = 1 both are 2m+1. For s ≥ 2 put b = B(s−1,m) ≥ 2m+1 ≥ 3. Then $\sum_{j<2^s}b^j\le b^{2^s}-1$, so $B(s,m)\le 1+m(b^{2^s}-1)\le m\,b^{2^s}\le(2m+1)^{1+2^sE_{s-1}}$. And $1+2^sE_{s-1}=2^{s(s+1)/2}-2^s+1\le E_s$.

## 7. The equivalence

*Proof of Theorem A.* Let k ≥ 3 and K = k+1 ≥ 4, and let FC(K) hold with s and marks c_0 < … < c_k. Take h from §2, A from §3 and the finite table from Theorem 3. By (H1) the three laws hold. By (H3), x ≤ y means δ(x) ≤ δ(y). This is a total preorder, and the levels are the values of δ. By (H2), e is alone on top.

**Keep the marks c_0,…,c_{k−1}. They are levels.** In FC a marked color need not be the color of any term, so this needs a reason. Let i < k. Since K ≥ 4, there is a 4-element set of indices below K that contains i and the largest index k. In it, i is not the largest. So by (C3) c_i is the color of q, qq or q(qq) for the letter q of that set. Hence c_i is the level of an element of A. Nothing of this kind is known for c_k, and it is dropped.

*Rule 1.* For kept marks with indices i < j < l < k take q = q_{ijlk}. The element val(q) has val(q), its square and val(q(qq)) at the levels c_i, c_j, c_l.

*Rule 2.* For kept marks with indices i < j < l < r < k take q = q_{ijlr}. It also satisfies: if h(y) < c_l then h(qy) < c_r, for every term y, hence for every element y of A.

So F(k) holds, with at most B(s,m) elements. If k ≤ 2, use FC(4), obtain F(3), and forget marks.

*F(k) implies FC(k).* Take a table for F(k). Number its levels 0,…,s in order, with s the level of e. Send each letter q_{ijlr} to a witness of rule 2 for the marks i, j, l, r. If k < 4 there are no letters. Evaluate each term in the table, and color it by the level of its value. Evaluation is primitive recursive. Equal terms have equal values. For (C1), note first that e is the only element at its level: U_e is the identity, so e ≤ y means y = e. So a term with color s has the value e, and xe = e gives (C1). For the same reason the color of x(x(xy)) is s exactly when U_x(y) = e for the values, that is, when x ≤ y. This is (C2). (C3) is rule 2. This one coloring satisfies all constraints, so it gives a solution at every stage. ∎

**Corollary 4 (the constraint system stops at a finite stage).** PA proves: for every k ≥ 3 and s there is N such that, if for some marks the first N constraints of FC(k+1) can be satisfied with s colors below the last, then F(k) has a table with at most B(s,m) elements.

*Proof.* If F(k) has such a table, take N = 0. Otherwise, by the proof above, for each of the finitely many choices of marks below s some stage has no solution. Take the largest of these stages. ∎

So for given k and s only finitely many constraints matter. The proof does not compute N.

**Corollary 5 ([Terms, section 1](Terms.md#1-just-one-global-color-rule)).** The same argument works there. That section uses terms over letters p_i for k marks and q_{ijl} for triples, one law x(yz) = (xy)(xz), no e, and the rule (C2) alone in place of (C1) and (C2). PA proves that this statement for k ≥ 3 gives F(k), with at most B(s,m′) elements, m′ = k + k(k−1)(k−2)/6.

*Proof.* Take h as in §2. First we derive (C1). Each U_x x is top, by (C2). Let h(t) = s, let z be a term, and put a = U_t z. By (C2), U_t y is top if and only if y is top. Since U_t and L_a distribute over products, $U_t(zt)\equiv(U_tz)(U_tt)=a(t(t(tt)))\equiv U_{at}(at)$, which is top. So zt is top. Now steps 2 to 5 of §3 hold as written. Some term is top. Call the class of all top terms e. Step 4 gives eu = u in the quotient and (C1) gives ue = e. So (H1) to (H4) hold with m′ generators, where in (H4) the terms need not contain e. Theorem 3 applies. Each mark is the color of a letter p_i, so it is a level, and no mark is lost. The rule for q_{ijl} sends colors below the mark l below the mark l+1, so below each later mark. This gives both rules of F. ∎

**Which fragment of PA.** The formulas are fixed, so the proof uses induction for Σ_n formulas for one fixed n. I did not try to find a small n.

**Is ACA₀ needed anywhere?** No. The coloring is a Δ₂ formula, the quotient is defined from it by a fixed number of number quantifiers, and Lemmas 1 and 2 are instances of PA's own induction. The sentence in C that the inductions "can be formed in ACA₀" becomes true with Lemmas 1 and 2 in place of the induction over all algebras, but it is no longer needed.

# Part B

## 8. The setting

Everything below is an argument in PA. Codes, proofs and the number of variables may be nonstandard in a model of PA. The code σ is a variable of the argument.

**Formulas.** Arithmetic has 0, 1, +, ·, =, <. Formulas are built from ⊤ (true), ⊥ (false), atoms and negated atoms with ∧, ∨ and quantifiers. A term or formula *of arity m* has its free variables among x_0,…,x_{m−1}. A quantifier binds x_0 of a matrix of arity m+1, and the other variables move up by one. For a term t of arity m let t′ be the term of arity m+1 that has x_{i+1} in place of x_i for every i. *Bounded formulas* are built from ⊤, ⊥, atoms and negated atoms with ∧, ∨ and two kinds of bounded quantifier. For a term t of arity m and a bounded φ of arity m+1,

* "for all x < t, φ" **is** the formula ∀(¬(x_0 < t′) ∨ φ),
* "some x < t, φ" **is** the formula ∃((x_0 < t′) ∧ φ).

These are literal codes, the same as in the library. PA proves that the parts of a bounded formula of arity m are bounded, have smaller codes, and have arity m, or m+1 below a quantifier. A *prenex Σ₁ sentence* is σ = ∃y θ(y) with θ bounded of arity 1.

**The theory T.** T is a theory in the language of sets that contains Zermelo set theory Z, and a fixed Σ₁ formula recognizes its axioms. Pr_T is provability in T. T ⊢ χ below means Pr_T of the code of χ, inside PA. If χ is a fixed actual theorem of Z, then PA proves Pr_T(χ), because this is a true Σ₁ sentence. We use this for a finite list of fixed theorems only.

**The translation.** For a term t of arity m let t\*(v; x_0,…,x_{m−1}) be the formula "v is the value of t on ω", defined by recursion on t. For a variable it is v = x_i. For 0 and 1 it says that v is ∅ or {∅}. For t+u it says: some a, b in ω have t\*(a), u\*(b) and Plus(a,b,v), and similarly for the product, where Plus and Times are the graphs of the recursive operations on ω. An atom t < u becomes: some a, b in ω have t\*(a), u\*(b) and a ∈ b. An atom t = u has a = b instead. Negated atoms have a ∉ b and a ≠ b. ⊤ and ⊥ stay as they are. The translation commutes with ∧ and ∨. Quantifiers are restricted to ω. So "for all x < t, φ" becomes: for all y in ω, (¬(x_0 < t′))\* or φ\*, both with y for x_0. These clauses define φ\*, and φ ↦ φ\* is a primitive recursive function of codes. The set ω, the two relations and the graphs of 0, 1, + and · are those of `Omega.translation` in [Omega.lean](../../../lean/cardinals/Cardinals/Omega.lean). Lean may spell out nested terms or negated atoms in another way. This matters here only for the one fixed formula Tr below and for the fixed sentences (S0) to (S6). For a fixed formula the two readings are equivalent by one fixed theorem of Z, so PA proves that T proves the equivalence. The sentence used in Lean contains no translation of a variable code σ.

**Numerals.** N_0(v) says v = ∅. N_{n+1}(v) says: some p has N_n(p) and v = p ∪ {p}. This is `Iteration.number`. The code of N_n is primitive recursive in n. By induction on n, T ⊢ "exactly one v has N_n(v), and it is in ω". For a formula ψ write ψ([n]) for ∃v(N_n(v) ∧ ψ(v)). In T this is equivalent to ∀v(N_n(v) → ψ(v)), so [n] can be handled like a constant.

**Partial truth.** Let Val(w,t) and Sat(w,p) be the value of a coded term, and truth of a coded bounded formula, at a coded vector w. Let y::w be w with y added in front. Let Tr(x) be partial truth for prenex Σ₁ sentences, `partialTrue` in [Truth.lean](../../../lean/cardinals/Cardinals/Triples/Truth.lean). I use these theorems of IΣ₁. Each is one sentence that speaks about all codes. The codes of terms in them contain no variables other than the x_i.

* (S0) y::w exists and is unique. Its entry 0 is y, and its entry i+1 is the entry i of w.
* (S1) For codes of terms, Val has the value of the i-th entry at the i-th variable, 0 and 1 at the constants, and the sum and product at t+u and t·u.
* (S2) For codes t, u of terms, Sat(w, "t < u") ↔ Val(w,t) < Val(w,u). Similarly for =, and for negated atoms.
* (S3) Sat(w, ⊤) holds and Sat(w, ⊥) fails. For codes of bounded formulas, Sat(w, "φ∧ψ") ↔ Sat(w,φ) ∧ Sat(w,ψ). Similarly for ∨.
* (S4) For a code t of a term and a code φ of a bounded formula, Sat(w, "for all x < t, φ") ↔ for all y < Val(w,t), Sat(y::w, φ). Similarly for "some x < t".
* (S5) Tr("∃y θ") ↔ for some y, Sat(y::0, θ), where 0 is the empty vector.
* (S6) For codes t of terms, Val(y::w, t′) = Val(w, t).

**Where these are proved.** (S5) is `truth_witness` in Truth.lean. The others are lemmas of *Foundation* (FormalizedFormalLogic project, [github.com/FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation), commit b06643305a1c of 2026-12-27, the one that the [manifest](../../../lean/cardinals/lake-manifest.json) names). The files lie under `Foundation/FirstOrder/Arithmetic`.

| clause | lemmas | file |
|---|---|---|
| (S0) | `nth_adjoin_zero`, `nth_adjoin_succ` | `HFS/Vec.lean` |
| (S1) | `termVal_bvar`, `termVal_zero`, `termVal_one`, `termVal_add`, `termVal_mul` | `Bootstrapping/PartialTruth/TermVal.lean` |
| (S2) | `eq_iff`, `neq_iff`, `lt_iff`, `nlt_iff` | `Bootstrapping/PartialTruth/Bounded.lean` |
| (S3) | `verum`, `falsum`, `and_iff`, `or_iff` | the same |
| (S4) | `ball_iff`, `bex_iff`, stated for the literal codes above | the same |
| (S6) | `termVal_termBShift` | `Bootstrapping/PartialTruth/TermVal.lean` |

The library states each of them for every model of IΣ₁ and all its elements, nonstandard codes included. So by the completeness theorem IΣ₁ proves each. I read these statements and the definition of its bounded formulas (`IsBounded` in `Bootstrapping/Syntax/Formula/Bounded.lean`) in the source files. That definition has exactly the clauses above: ⊤, ⊥, atoms, negated atoms, ∧, ∨ and the two quantifiers with t′. It alone does not exclude other free variables or wrong arities. The Lean sentence does, because it also asks that x is the code of a sentence. A prenex Σ₁ code is there ∃θ with θ bounded (`IsPrenexHierarchy` in `Bootstrapping/Syntax/Formula/Hierarchy.lean`), as here. I ran no build of the library.

Since IΣ₁ proves each of (S0) to (S6), Z proves their translations. In Lean this transfer is `Omega.transfer_z`. So PA proves Pr_T((S0)\*), …, Pr_T((S6)\*).

**The Lean sentence.** In [Reflection.lean](../../../lean/cardinals/Cardinals/Triples/Reflection.lean) and [ConcreteReflection.lean](../../../lean/cardinals/Cardinals/Triples/ConcreteReflection.lean), B_n is ∃v(N_n(v) ∧ Tr\*(v)), that is, Tr\*([n]). The sentence is

$$\mathrm{Lean}(T):\quad\text{for every code }\sigma\text{ of a prenex }\Sigma_1\text{ sentence, } \mathrm{Pr}_T(B_\sigma)\to\mathrm{Tr}(\sigma).$$

The form in words is

$$R(T):\quad\text{for every code }\sigma\text{ of a prenex }\Sigma_1\text{ sentence, } \mathrm{Pr}_T(\sigma^*)\to\mathrm{Tr}(\sigma).$$

## 9. True facts about numerals are provable in T

**Lemma 6.** Let ρ(z_1,…,z_n) be a fixed Σ₁ formula. PA proves: for all a_1,…,a_n, if ρ(a_1,…,a_n) then T ⊢ ρ\*([a_1],…,[a_n]).

*Proof.* (i) For all a, b: T ⊢ Plus([a],[b],[a+b]) and T ⊢ Times([a],[b],[ab]). Induct on a. The operations on ω recurse on the first argument, and T proves the recursion equations. (ii) If a < b then T ⊢ [a] ∈ [b]. Induct on b. If a ≠ b then T ⊢ [a] ≠ [b], and if not a < b then T ⊢ [a] ∉ [b]. This follows since ∈ is a strict linear order on ω in T. (iii) T ⊢ "every u in [b] is one of [0],…,[b−1]". Induct on b. (iv) So for a fixed term t and all a⃗, T proves that the value of t at the [a_i] is [t(a⃗)]. The claim for a fixed bounded ρ follows by induction on ρ, outside PA. Atoms use (ii). For "for all x < t", PA puts together the proofs for the numbers below t(a⃗), and (iii) gives the general statement. An unbounded existential quantifier is witnessed by a numeral. If ρ is not in the form ∃ bounded, replace it by an equivalent formula of that form. IΣ₁ proves the equivalence, so T proves its translation. ∎

We use this for the graphs of the primitive recursive operations that build codes, such as "c is the code of φ∧ψ where φ and ψ have codes a and b", for "u is the code of t′ where t has code a", and for "p is the code of a bounded formula of arity m" and "t is the code of a term of arity m". So if a code p is built from p_1 and p_2, T proves this about [p], [p_1], [p_2], and (S1)\* to (S6)\* can be applied to these numerals.

## 10. The uniform equivalence

**Vectors.** Define formulas V_m(w; x_0,…,x_{m−1}) by recursion on m. V_0(w) says w = [0]. V_{m+1}(w; x_0,…,x_m) says: some w′ in ω has V_m(w′; x_1,…,x_m), and w = x_0::w′ in the translated sense. The code of V_m is primitive recursive in m.

(3) For all m: T ⊢ for all x⃗ in ω exactly one w in ω has V_m(w; x⃗). For all i < m: T ⊢ for all x⃗, w in ω, if V_m(w; x⃗) then entry [i] of w is x_i. *Proof:* induct on m with (S0)\*. Entry [i+1] uses T ⊢ "[i+1] is the successor of [i]", from Lemma 6.

(4) For all m and all codes t of terms of arity m:
$$T\vdash\forall\vec x,w,v\in\omega\;\bigl(V_m(w;\vec x)\to(t^*(v;\vec x)\leftrightarrow v=\mathrm{Val}^*(w,[t]))\bigr).$$
*Proof:* induct on t. For x_i use (3) and the variable clause of (S1)\*. For t = t_1+t_2, T proves that [t] is the code of the sum of [t_1] and [t_2], by Lemma 6. So by (S1)\*, Val\*(w,[t]) is the sum of Val\*(w,[t_1]) and Val\*(w,[t_2]). By induction these are the unique values of t_1\* and t_2\*. This is the clause for (t_1+t_2)\*. Products and constants are the same.

**Lemma 7.** PA proves: for all m and all codes θ of bounded formulas of arity m,
$$T\vdash\forall\vec x,w\in\omega\;\bigl(V_m(w;\vec x)\to(\theta^*(\vec x)\leftrightarrow \mathrm{Sat}^*(w,[\theta]))\bigr).$$

*Proof.* Induct on n for the statement "for all θ ≤ n and all m". This is a formula of arithmetic.

*⊤ and ⊥.* By Lemma 6, T proves that [⊤] is the code of ⊤. So by (S3)\* T proves Sat\*(w,[⊤]), and ⊤\* is ⊤. In the same way T refutes Sat\*(w,[⊥]), and ⊥\* is ⊥.

*Atoms and negated atoms.* For t < u: by (4), (t < u)\* says Val\*(w,[t]) ∈ Val\*(w,[u]). By (S2)\* and Lemma 6 so does the right side. The other cases are the same.

*∧ and ∨.* Use induction, (S3)\* and Lemma 6.

*θ is "for all x < t, φ".* As a code, θ is ∀(¬(x_0 < t′) ∨ φ). Here φ has arity m+1 and a smaller code, and t′ is a term of arity m+1. Argue in T. Let V_m(w; x⃗) hold, and let y be in ω. Then V_{m+1}(y::w; y, x⃗) holds by definition.

* The T-theorem for φ gives φ\*(y, x⃗) ↔ Sat\*(y::w,[φ]).
* Apply (4) to the term t′, with m+1 for m and y::w for w. The value of t′\* at (y, x⃗) is Val\*(y::w,[t′]). By (S6)\* and Lemma 6 this is Val\*(w,[t]). So (¬(x_0 < t′))\* at (y, x⃗) says y ∉ Val\*(w,[t]).

So θ\*(x⃗) is equivalent to: for all y in ω, y ∉ Val\*(w,[t]) or Sat\*(y::w,[φ]). By (S4)\* and Lemma 6 this is Sat\*(w,[θ]). The case "some x < t" is the same, with ∃, ∧ and y ∈ Val\*(w,[t]).

Each step combines given T-proofs with a fixed number of instances of fixed T-theorems, so PA proves that the new T-proof exists. ∎

**Theorem 8.** PA proves: for every code σ of a prenex Σ₁ sentence, Pr_T(σ\* ↔ B_σ).

*Proof.* Let σ = ∃y θ(y). Argue in T. σ\* says that some y in ω has θ\*(y). V_1(w; y) says w = y::[0]. So by Lemma 7 with m = 1, σ\* is equivalent to: some y in ω has Sat\*(y::[0],[θ]). By Lemma 6, [σ] is the code of "∃y" followed by [θ]. By (S5)\* the last statement is equivalent to Tr\*([σ]), which is B_σ. ∎

**Corollary 9.** PA proves Lean(T) ↔ R(T).

*Proof.* Argue in PA. By Theorem 8 and closure of Pr_T under modus ponens, Pr_T(σ\*) ↔ Pr_T(B_σ) for every code σ of a prenex Σ₁ sentence. ∎

To go from Lean(T) to R(T) only the direction Pr_T(σ\* → B_σ) is used. This is the step that the review asks for.

**What this gives for F.** The Lean theorem `f_implies_zf_reflection` ([InnerLower.lean](../../../lean/cardinals/Cardinals/Triples/InnerLower.lean)) says that PA proves F → Lean(ZF). With Corollary 9, PA proves F → R(ZF). In the same way `f_implies_diagonalReflection` ([ConstructEnumeration.lean](../../../lean/cardinals/Cardinals/Triples/ConstructEnumeration.lean)) gives R(T) for its theory T. Here the Lean theorems have the status reported by the source, and the last step is the paper proof of Corollary 9.

**Σ₁ sentences that are not prenex.** R(T) above speaks about sentences ∃y θ(y) with θ bounded, which is the usual normal form. Lean's `Hierarchy` also admits Σ₁ sentences in which unbounded existential quantifiers stand under ∧, ∨ and bounded quantifiers. *Sketch, not a proof:* there is a primitive recursive function that brings a code σ of this kind to a prenex code σ′. By induction on σ as in Lemma 7, T proves σ\* ↔ σ′\*. Under a bounded universal quantifier one first replaces the matrix by Sat\* and then uses one fixed instance of collection on ω. If "σ is true" is defined as Tr(σ′), then R(T) for all these codes follows from R(T) for prenex codes. For each single actual σ this is in Lean (`direct_local` in [LocalReflection.lean](../../../lean/cardinals/Cardinals/Triples/LocalReflection.lean)).

## 11. Small cases by computer

[finiteness_check.py](finiteness_check.py) was run on 2027-01-01 and took less than one second. It lists all tables with e, xe = e and left distributivity on at most 4 labels (1, 2, 21 and 652 tables for 1, 2, 3 and 4 labels). It keeps those with the total preorder of F and e alone on top (1, 1, 3 and 25). It adds the Laver tables with 2, 4, 8 and 16 labels, and those with 4, 8, 16 and 32 labels after removal of label 1. (The full table with 32 labels fails the preorder test.) In each kept table it formed all images A_w, 183 in total, and tested (L1), (L3) to (L7) and Lemma 1. In each kept table it tested (L2) for all pairs x, y, together with the identity U_{w′} = U_yU_x from its proof. For tables with at most 8 labels it tested Theorem 3 for every generating set, 140 in total. It tested the closed bound for B for s, m ≤ 4. No test failed. The path bound $2^s-1$ is reached in some table of each size up to 4 and in the full Laver tables with 2, 4, 8 and 16 labels. For one generator, B(0), …, B(3) are 1, 3, 41 and 199623130729.

The script does not test §§2, 3 and 7 or part B. Both readers tested the algebra of §3 and the derivation of (C1) in Corollary 5 with programs of their own, on all tables with at most 4 labels and all their colorings, and found no failure.

## 12. What is not shown

* **F and FC are not proved.** Only the implications between them are.
* **No formal derivation.** Nothing here is in Lean. Both parts are paper arguments that PA proves something.
* **No bound for the stage N in Corollary 4**, and no small fragment of PA.
* **B is not claimed to be near the true size.** It is only a bound that the proof gives.
* **The clauses (S0) to (S6)** are cited from the library. I read their statements in its source. I did not build it.
* **Σ₁ sentences that are not prenex** are treated in a sketch only.
* **The Lean theorems** in the remark after Corollary 9 are used as reported. I ran no build and did not read their proofs.

This note does not change the texts it repairs.

## 13. Changes after review

Written by Anthropic Claude (claude-opus-5-6), a separate job, on 2027-01-01. Two readers, a and b, read the first text. Both say that part A holds as written, and both name repairs for part B. Neither found a false step, so nothing is withdrawn. The number in the report is in brackets.

1. **⊤ and ⊥ were missing** (a1, b1). The objection is right. The library counts them as bounded formulas, so the Lean sentence speaks about codes such as ∃y(y < y ∨ ⊥), and the first text did not cover them. They are now in the definition of formulas, in the translation, in (S3) and in Lemma 7.
2. **The code of a bounded quantifier** (a2, b2). The objection is right. The library writes "for all x < t, φ" as ∀(¬(x_0 < t′) ∨ φ). §8 now takes this literal code as the definition. Lemma 7 treats it with (4) for the term t′ and the new clause (S6), which says that t′ has at y::w the value of t at w. No separate induction on t is needed.
3. **Prenex sentences only** (a3). Right. §0 now says "every prenex Σ₁ sentence", and explains the word.
4. **The clauses taken on trust** (a4, b3). They are now cited by name. This job opened the source files at the pinned commit and compared each statement. In the same place two things are now said that the first text left out: where the arity and the absence of other variables come from, and that the clauses hold in every model of IΣ₁.
5. **(C1) in the direction from F to FC** (b4). One needs that e is alone at its level. §7 now says why. (C2) uses the same fact, and §7 says that too. This is the only change in the mathematical text of part A. It adds a one-line reason and alters no statement.
6. **The opening comment of the script** (a5, b5). Corrected. The script now also tests (L2).
7. **Added by this job, not asked for:** §8 now says why another spelling of the translation in Lean does no harm. Only fixed formulas are concerned.

The sketch on Σ₁ sentences that are not prenex is still a sketch. Neither verdict covers it.

## 14. Changes after the third reading

Written by Anthropic Claude (claude-opus-5-6), the third reader, on 2027-01-01. [Report c](../../../reviews/fc-to-f-in-pa/review-c.md) says that both parts hold as written in the text of §§0 to 13. No statement, proof or definition was changed. Two wordings were:

1. The line "Made from" gave a wrong number of library files. The number is gone.
2. The remark after Corollary 9 called its last step a draft. It now names the proof of Corollary 9.

The status line was set by this reader.
