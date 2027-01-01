# Between P and F: how far can a row stay alive by elementary means?

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from [P](../../../principles/p.md), [F](../../../principles/f.md) and the notes listed under "Depends on". Not peer reviewed. Revised the same day by another job of the same model after two reports: see [Changes after review](#10-changes-after-review). Two remarks were made exact by a third reader: see [§11](#11-changes-after-the-third-reading).

Status, part by part:

- Theorems 1, 3, 4, 5 and 6, and Proposition 8: **checked by a second reader**.
- Theorem 2, and the equivalence with P in Proposition 7: **checked by a second reader**, assuming the block construction (§2 of its note), which is a draft. The rest of Proposition 7 is **checked by a second reader** without that assumption.
- The implication "last r levels exempt ⇒ F": **open**.
- The remarks between the theorems that use the walk criterion or the marks-only form, and the accounts of failed repairs in §6: **draft**.

Report: [summary of three reports](../../../reviews/f-partial-domain/summary.md). Two readers of an earlier text said "holds with repairs named". The third read the whole repaired text and says "holds as written" for every theorem and proposition ([report c](../../../reviews/f-partial-domain/review-c.md)). All readers are Claude (claude-opus-5-6), the same model as the writer. They do not count as independent.

Depends on: the [action facts, §3][V] and the [growth bound for G, §5][V] of the variants note; the [block construction, §2][B] (draft); the [walk criterion][W] and [marks-only form, §2][O] (drafts), used only in §6; the [construction of P][E], used only to make Theorem 2 unconditional.

Computation: [check.py](check.py), plain Python 3, ran in about four seconds. §8 says what it checked.

## 1. The answer in short

P asks that every three marked levels a < b < c be visited in turn by a row x: a → b → c. F also asks that x send every level below c to a level below the next mark d. Only the levels strictly between b and c matter, because x(b) = c < d is free. The question is how far past b the row can be kept alive.

- **Counting up from b is elementary for primitive recursive bounds.** Let f be a primitive recursive function. From P one gets, primitive recursively, tables in which every marked triple **has** a witness that stays alive on the first f(b) levels above b. (Other witnesses of the same triple may die at once.) One also gets the first f(N) levels above b, where N is the number of levels of the **whole table**, as long as f grows more slowly than every line εN, with a primitive recursive rate.
- **For faster f the variant is still equivalent to P over Peano arithmetic (PA)**, if PA proves that f is total. But the tables can then outgrow every primitive recursive function (Proposition 7). So "equivalent to P over PA" does not mean "as easy as P".
- **A fixed fraction of the interval is not elementary.** Fix ε > 0. If the row must stay alive on the first ε(c − b) levels above b, then the least size of a witness outgrows every primitive recursive function. So for rational ε primitive recursive arithmetic does not prove the variant.
- **Counting down from c** (all but the last r levels) gives all tests on first images of marks used in the earlier notes. Whether it gives F is open. Suppose F((r + 1)k) has a witness, with k ≥ 4. Then Theorem 5 gives a table with k marks that passes with r exempt levels and in which no four levels at all pass with r − 1. So, if F is true, no argument can succeed by thinning marks and choosing new rows inside the given table. The smallest case, r = 1 and k = 4, already needs a witness for F(8), and none is exhibited here.
- **Delaying d** by h marks changes nothing. That variant is equivalent to F.

## 2. Definitions

A **table** is a finite set with an element e and an operation with e∗x = x, x∗e = e, x∗(y∗z) = (x∗y)∗(x∗z), such that "x ≤ y iff x∗(x∗(x∗y)) = e" is a total preorder. Its classes are the **levels**. The class of e is ∞ and the others are **ordinary**. Number the ordinary levels 0, 1, 2, … in order, so that c − 1 is the level just before c and differences of levels make sense. Write δ(x) for the level of x, and x(i) for the level of x∗y when δ(y) = i. Write x: a → b → c for δ(x) = a, x(a) = b, x(b) = c, all ordinary.

Facts used throughout ([source, §3][V]):

- (A1) x fixes the levels below δ(x), raises every ordinary level from δ(x) on, and is strictly increasing until it reaches ∞. If x: a → b → c then x(c) = ∞.
- (A2) (x∗y)(x(i)) = x(y(i)).
- (A3) At each level j there is a **root** P_j with P_j∗P_j = e. Write R_j for left multiplication by P_j. It keeps levels below j and sends the others to ∞. If δ(x) < j, then R_j x acts like x with every output at or above j replaced by ∞. ([Proof, §1][W].)

Counting consequences of (A1). If x is finite at q and p < q, then x(q) − x(p) ≥ q − p. With x: a → b → c this gives

> (A4) c − b ≥ b − a for every marked triple a < b < c.

All variants ask, for every k, for a table with k marked ordinary levels that satisfies rule 1 of F (every marked triple has a witness) and a weakening of rule 2. Write X(k) for the statement X at size k. An implication between unindexed statements is between the "for every k" forms, over PA.

| name | for all marks a < b < c < d some x: a → b → c has |
|---|---|
| F | x(i) < d for every level i < c |
| V_r (top r exempt) | x(i) < d for every level i < c − r. Here r is a number or a function of k. V_0 is F |
| V^h (late bound) | the test of F, but only when d is at least the h-th mark after c |
| U_φ (up to b + φ) | x(i) < d for every level i < c with i ≤ b + φ. Here φ may depend on b, c, and the number N of ordinary levels |
| M (marks only) | x(t) < d for every **marked** t < c |

For comparison, from [two tests][T]: **S₁** is M together with x(x(p)) < d for marked p < b. It is equivalent to S. **S_mix** asks, for one chosen row per triple, x(i) < d whenever i < c is a mark or the image y(p) of a mark p under any chosen row y. **G** ([source, §1][V]) asks for a row u with δ(u) = a, u(a) = b, u(c) ≤ d.

**What the other readings of "i ≤ g(a,b)" amount to.**

- i ≤ b is no condition, since x(b) = c. That variant is P.
- i ≤ x(a + 1), or i ≤ x(a + s), is covered by Theorem 2 and is elementary.
- i below an image y(p) < c of a mark p under a chosen row y: by monotonicity this is the test x(y(p)) < d, which is the extra clause of S_mix. It is not new.
- i ≤ x(b − 1) asks x(x(i)) < d for **all** levels i < b. It is the square test of S₁, on all levels instead of marks and without the test on marks t. I do not know on which side of the border it lies.

## 3. Delaying d changes nothing

**Theorem 1.** F(k) ⇒ V^h(k) and V^h(hk) ⇒ F(k), for each h ≥ 1. The same holds if h is a function of the size K, defined by an arithmetic formula, provided PA proves that h is total and that K/h(K) is unbounded.

*Proof.* The first arrow drops tests. For the second keep every h-th mark. Triples of kept marks are triples of old marks. A kept d after a kept c is at least the h-th old mark after c, so the test applies. For a function h, given k choose K with K ≥ k·h(K). ∎

## 4. Counting up from b: equivalent to P

**Theorem 2.** (a) Let f be a nondecreasing function from numbers to numbers, defined by an arithmetic formula and provably total in PA. Then PA proves P(k) ⇔ U_φ(k) for φ = f(b), for every k. (b) Let f be nondecreasing such that PA proves: for every n there is an M ≥ 1 with f(nM) < M. Then PA proves P(k) ⇔ U_φ(k) for φ = f(N), for every k. In both cases the new witness is a primitive recursive function of the old one if f is primitive recursive and, in (b), M has a primitive recursive bound in n. In each case a single row per triple serves all later d, and x(a + s) = b + s and x(b + s) = c + s for all s ≤ f(a), respectively s ≤ f(N).

The condition in (b) holds whenever f(y)/y → 0 with a provable rate. Since N is at least c, c − b and d, it also covers bounds such as b + f(c − b).

*Proof.* Only P ⇒ U_φ needs proof. Let T be a witness for P(k) with ordinary levels 0, …, n − 1.

*Step 1, equal blocks.* This is [the block construction, §2][B]. Fix M ≥ 1. Replace each old level i by levels i_0 < … < i_{M−1}, blocks in the old order, one top ∞. Put x̂(i_r) = x(i)_r, read as ∞ when x(i) = ∞. For an ordinary new level or ∞, called t, let j(t) be the first old j with j_0 ≥ t, where ∞_0 = ∞. The labels are

- [e, t], starting at t, for every new t including ∞. The identity is [e, ∞].
- [x, t] for x ≠ e with δ(x)_0 < t, starting at δ(x)_0, where x is replaced by R_{j(t)} x.

Both kinds act as x̂ with outputs at or above t replaced by ∞. The product of X = [x, t] and Y = [y, s] is [e, ∞] when x̂(start of Y) ≥ t, and otherwise [x∗y, min(t, x̂(s))]. The source proves that this is well defined, that it is a table in the sense of §2, that its levels are exactly the new levels, and that the displayed actions are the actions on levels. I reread that proof case by case and found no gap. It stays a draft.

*Step 2, blocks of different lengths.* Let 1 ≤ M_0 ≤ M_1 ≤ … ≤ M_{n−1} and take Step 1 with M = M_{n−1}. Let Λ be the set of levels i_r with r < M_i, together with ∞. Let K be the set of labels [x, t] with t ∈ Λ. (All starts δ(x)_0 lie in Λ.) If i_r ∈ Λ and x(i) is ordinary, then r < M_i ≤ M_{x(i)}, because x(i) ≥ i. So x̂ maps Λ into Λ. Hence in the product formula min(t, x̂(s)) ∈ Λ, and K is closed. It contains the identity. The laws are equations and the order is defined by an equation, so K is a table. Its levels are exactly Λ, because of the labels [e, t].

*Step 3, the marks.* Mark m_0 for each old mark m. Let x: a → b → c be a witness in T. The label [x, ∞] acts as x̂, so it takes a_0 to b_0 and b_0 to c_0, and for s < M_a and s' < M_b

$$
 \hat x(a_s)=b_s,\qquad \hat x(b_{s'})=c_{s'}<d_0\quad\text{for every later mark }d .
$$

In K the level b_s is the s-th level after b_0. So the row passes the test up to b_0 + (M_b − 1). Smaller inputs follow by monotonicity.

*Choice for (a).* The number of levels below i_0 is p_i = M_0 + … + M_{i−1}. Define M_i = max(M_{i−1}, f(p_i) + 1) by recursion. Then M_b − 1 ≥ f(p_b), as needed.

*Choice for (b).* Take all M_i = M with f(nM) < M. Here N = nM, so M − 1 ≥ f(N). ∎

P has a [primitive recursive construction][E]. So these variants have one too, **if** f is primitive recursive and, in (b), M has a primitive recursive bound in n. Without these two conditions they may have none: see Proposition 7.

The theorem gives one good row per triple, not more. If M_c ≥ 2, the label [x, c_1] also takes a_0 to b_0 and b_0 to c_0, and it is already ∞ at the level just after b_0.

**Where the construction of P itself stops.** The rows of a P table need not pass any of these tests before blocks are added. If x: a → b → c, then R_{c+1} x has the same three values and is ∞ at b + 1. So rule 1 alone never controls even one level past b. The last row 4 → 16 → 65536 of the [six-mark table][six] shows this. It sends 4, …, 16 to 16, …, 19, 32, …, 35, 48, …, 51, 65536 and kills 17. The exact level of failure is b + 1, which here is also x(a + 1). It also sends 15 to 51, and 51 is killed. In the six-mark table 65536 is the last mark, so no test applies to this row there. But with any later mark d it would fail both the test at b + 1 = 17 and the test i ≤ x(b − 1) = 51. Two [five-mark tables][V] from the same line of work were tested by the source and fail G on every four marks.

## 5. A fraction of the interval: beyond primitive recursion

**Theorem 3.** (a) M(2k − 1) ⇒ G(k). Hence the least number of levels of a witness for M(k) is not bounded by any primitive recursive function of k. (b) Let m ≥ 1 and ε ≥ 2^(−m). If φ ≥ ε(c − b), then U_φ(mk) ⇒ M(k), in the same table. So for fixed ε > 0, U_φ has no primitive recursive bound either. If moreover φ is primitive recursive, for example φ = ⌈ε(c − b)⌉ with ε rational, then primitive recursive arithmetic does not prove U_φ.

*Proof.* (a) This is the source's proof of F ⇒ G, which, as the source remarks, uses only marks. Keep every other mark, starting with the first. Given kept a < b < c < d take discarded p, q with b < p < c < q < d. By M on a, b, c, q choose x: a → b → c with x(p) < q. By rule 1 choose t: p → q → d. Put u = t∗x. The row t fixes a and b, so by (A2) u starts at a and u(a) = b. Also u(q) = u(t(p)) = t(x(p)) < t(q) = d, so u(c) < u(q) < d. That is G. The growth bound for G is [§5 of the source][V], which a second reader has [checked](../../../reviews/2026-12-31-claude-f-variants-and-growth-summary.md). Since passing from k to 2k − 1 is harmless, the bound for M follows as the source does it for F.

(b) Keep every m-th mark. Let b < t < c be kept. There are old marks t = q_0 < q_1 < … < q_m ≤ c. By (A4) for the triple b < q_j < q_{j+1} we get q_{j+1} − b ≥ 2(q_j − b). So c − b ≥ 2^m (t − b), that is t ≤ b + ε(c − b) ≤ b + φ. For the kept triple and a kept d, the row given by U_φ passes at the largest marked t below c, so by monotonicity at every mark below c. If no mark lies between b and c there is nothing to test, since x(b) = c < d. For the last sentence: when φ is primitive recursive, U_φ says "for every k there is a w that passes a primitive recursive test". If primitive recursive arithmetic proved it, the witnessing theorem used in the source would give a primitive recursive bound. ∎

For ε = 1/2 no marks are lost: every marked t < c with t > b already lies in the lower half of the interval from b to c.

The next proposition shows that the conditions "primitive recursive" after Theorem 2 cannot be dropped. Its argument is from report a. Let A be the Ackermann function of one variable. It is increasing, A(j) ≥ j, PA proves that it is total, the relation A(j) ≤ y is primitive recursive, and A eventually exceeds every primitive recursive function.

**Proposition 7 (equivalent to P, and yet not elementary).**

- (a) Let f be nondecreasing and eventually above every primitive recursive function, and let φ = f(b). Then no primitive recursive function of k bounds the least number of levels of a witness for U_φ(k). For f = A, the variant U_φ is equivalent to P over PA, and primitive recursive arithmetic does not prove it.
- (b) Let s(y) be the largest j ≥ 1 with A(j) ≤ y, or 1 if there is none. Let f(y) be the maximum of ⌈z/s(z)⌉ over 1 ≤ z ≤ y, with f(0) = 0, and let φ = f(N). Then f is primitive recursive and satisfies the condition of Theorem 2(b), so U_φ is equivalent to P over PA. But no primitive recursive function bounds the least number of levels, and primitive recursive arithmetic does not prove U_φ.

*Proof.* (a) Suppose a primitive recursive h gives, for every k, a witness for U_φ(2k) with at most h(k) levels. Keep its last k marks. Each has at least k marks below it, so its level is at least k. Take k so large that f(k) > h(k). If b < t < c are kept, then t < h(k) < f(k) ≤ f(b), so t ≤ b + f(b) and the row given by U_φ passes at t. So the table satisfies M(k) with at most h(k) levels. This holds for all large k and contradicts Theorem 3(a). For f = A, Theorem 2(a) gives the equivalence. The test "i ≤ b + A(b)" is primitive recursive because the relation A(j) ≤ y is, so the witnessing theorem applies as before.

(b) The function s is primitive recursive, since s(y) ≤ y + 1 and A(j) ≤ y is a primitive recursive relation. So f is primitive recursive, and it is nondecreasing. For the condition let n ≥ 1 and M = A(n + 1), so M ≥ n + 1. If 1 ≤ z < M, then ⌈z/s(z)⌉ ≤ z ≤ M − 1. If M ≤ z ≤ nM, then s(z) ≥ n + 1 and z/s(z) ≤ nM/(n + 1) = M − M/(n + 1) ≤ M − 1. So f(nM) < M, and PA proves this.

Now suppose a nondecreasing primitive recursive h gives, for every k, a witness for U_φ(k) with N ≤ h(k) levels. Put j = ⌊log₂ k⌋. For large k we have h(k) ≤ h(2^(j+1)) < A(j + 1), because A eventually exceeds the primitive recursive function h(2^(j+1)) of j + 1. So s(N) ≤ j ≤ log₂ k. Put m = ⌈log₂ log₂ k⌉. Then φ = f(N) ≥ N/s(N) ≥ (c − b)/log₂ k ≥ 2^(−m)(c − b). By Theorem 3(b), used for this one table, it satisfies M(⌊k/m⌋) with at most h(k) levels. For large i take k = i². Then m ≤ i, so M(i) has a witness with at most h(i²) levels. This contradicts Theorem 3(a). Since f is primitive recursive, the witnessing theorem applies. ∎

**The border.** Together:

- With f primitive recursive, and in the case φ = f(N) sublinear with a primitive recursive rate, the variant has a primitive recursive construction as P has. This is so even though N counts all levels of the table.
- With φ ≥ ε(c − b) for a fixed ε > 0 it has no primitive recursive bound.
- Outside the first case, Proposition 7 gives variants that are equivalent to P over PA and have no primitive recursive bound. So having such a bound and being equivalent to P over PA are two different borders.
- It is not shown here whether PA proves the variants with φ = ε(c − b). Theorem 3 speaks only of primitive recursive arithmetic.

Functions that fall under none of these cases are not covered.

## 6. Counting down from c

**Theorem 4.** (a) Let K ≥ 2, m = ⌊K/2⌋ + 1 and r ≤ 2^(m−1) − 1. Then V_r(K) ⇒ S₁(K − m). So V_r ⇒ S₁ ⇒ M even when r grows with the size K like 2^⌊K/2⌋ − 1. (b) For each fixed r, V_r ⇒ S_mix.

*Proof.* Let the marks be m_0 < m_1 < …. By (A4) for m_0 < m_j < m_{j+1}, m_{j+1} − m_j ≥ m_j − m_0, so m_j − m_0 ≥ 2^(j−1) and m_{j+1} − m_j ≥ 2^(j−1) for j ≥ 1. Keep only the marks with index at least m. Distances between kept marks are at least 2^(m−1) ≥ r + 1.

(a) For a kept triple a < b < c let x be the row that V_r gives for d = the next mark after c, and any witness if c is last. If t < c is a kept mark, then t < c − r, so x(t) < d. If p < b is a kept mark, then c − x(p) = x(b) − x(p) ≥ b − p ≥ r + 1, so x(p) < c − r and x(x(p)) < d.

(b) For fixed r start with many marks and first pass to marks at distances greater than r, as above, dropping the last one so that every triple has a next mark. Call this list L. For c in L let c⁺ be the next mark after c **in L** (or the dropped mark, if c is last). Fix the rows x of (a). By (a), a row x: a → b → c satisfies x(i) < c⁺ for every i < c − r. The marks c⁺ always refer to L, also after the thinning that follows. If d > c is any mark that is kept later, then c⁺ ≤ d. Now color a < i < b < q < f by whether the chosen y: a → b → f has y(i) < q, = q or > q. Take a large homogeneous set by the finite Ramsey theorem. The color "=" is impossible, since q can vary. Keep every other mark of it, so that there is a spare mark between neighbors. Now let x end at c, let d > c, let y: a → b → f and i < c be kept, and suppose y(i) < c. It is enough to show y(i) < c − r.

- If i ≤ a or i = b, then y(i) is a mark below c, at distance more than r. If i ≥ f, then y(i) = ∞.
- If b < i < f, then i < f − r, so y(i) < f⁺. Also y(i) > f, so f < c. There is a spare mark q of L with f < q < c, and f⁺ ≤ q. So y(i) < q ≤ c − r − 1.
- If a < i < b and f < c, then y(i) < f. If f = c, then c − y(i) ≥ b − i ≥ r + 1.
- If a < i < b and f > c, then b < y(i) < c. So the color is not ">", since c itself could be q. Hence y(i) is below a spare mark between b and c.

So i' = y(i) satisfies i' < c − r, and x(i') < c⁺ ≤ d. With (a) this is S_mix. ∎

So V_r lies in the known interval: F ⇒ V_r ⇒ S_mix ⇒ S ⇒ M ⇒ G ⇒ P. It inherits what is claimed for S, including the [conditional lower bound][T] there. The source of S_mix leaves S ⇒ S_mix open, while V_r gives S_mix at once.

**Theorem 5 (no repair inside the table).** Let r ≥ 1 and k ≥ 4. From a witness for F((r + 1)k) one gets, primitive recursively, a table H with k marks that satisfies V_r(k) and in which **no** four ordinary levels α < β < γ < δ, marked or not, satisfy the test of V_{r−1} with any row. In particular H contains no witness for F(4).

*Proof.* Keep every (r + 1)-st mark, starting with the first. Then there are at least r old marks between neighbors and after the last kept mark. So c − r > b for kept b < c. For each kept triple a < b < c take a row x given by F with d = the next old mark after c. Put

$$
 v=x(c-r),\qquad X_{abc}=R_v\,x .
$$

Here c = x(b) < v < d. So by (A3) X_{abc}: a → b → c, X_{abc}(i) = x(i) < d for i < c − r, and X_{abc}(i) = ∞ for i ≥ c − r. Let H be generated by e, all rows X_{abc}, the roots at the kept marks, and the roots at c − r, …, c − 1 for every kept c that is the last entry of a kept triple. The order is defined by an equation, so H is a table. Its levels are some of the old ones, the kept marks and the levels c − r, …, c − 1 among them. So the last r levels of H before c are those r levels, and V_r holds with the rows X_{abc}, for every kept d.

Now let V ∈ H with V: α → β → γ. Write V as a term in the generators and follow it to its rightmost generator y. Repeated use of (A2) gives a composition D of left multiplications by elements of H with

$$
 D(\delta(y))=\delta(V),\qquad V(D(i))=D(y(i))\ \text{ for every level } i .
$$

Apply this to δ(y), then to its first and second images under y. It gives D(y(δ(y))) = β and D(y(y(δ(y)))) = γ. These are ordinary, so y is not a root and not e. So y = X_{abc} for some kept triple, and D(c) = γ. The levels c − r < … < c − 1 < c are sent by D to r + 1 strictly increasing ordinary levels of H, the last of which is γ. Each of the first r is killed by V, since V(D(c − j)) = D(X_{abc}(c − j)) = D(∞) = ∞. So V kills at least r levels of H below γ. Since V is increasing, it kills the r-th level of H before γ. The test of V_{r−1} at γ includes that level, whatever δ is. ∎

**Consequence, if F is true.** More exactly, suppose F(2k) has a witness for arbitrarily large k. By F(2k) ⇒ F(k) this means that F is true. F is open here. It follows from a 2-huge cardinal ([page for F](../../../principles/f.md)). Then a proof of V_1 ⇒ F cannot take the given table, drop marks or choose other marks, and pick other rows. It must pass to a subalgebra, a quotient or a new table. If F fails at some size, Theorem 5 gives tables only below that size and rules nothing out beyond it. But then the question is whether V_1 fails too. In H itself the damage comes from roots added on purpose. So the real question concerns levels c − 1 that the witnesses produce themselves.

### What a remaining failure looks like

By the [marks-only form][O] and the walk criterion, F follows if, for chosen rows, every reading V(p) < c with p a mark and V a left-associated product of chosen rows satisfies x(V(p)) < d for all chosen x ending at c. If the rows come from V_r, such a test can only fail when c − r ≤ V(p) < c. This is a rigid condition.

**Theorem 6.** Fix r and l. From any sufficiently large witness for V_r one can keep any prescribed number of marks, with their old rows, such that the following holds. Suppose V is a left-associated product of at most l chosen rows, p and c are kept marks, and c − r ≤ V(p) < c. Then both p and c are among the a, b, f of the rows a → b → f used in V.

*Proof.* First make all distances between marks greater than r, as in Theorem 4. For each order and equality pattern of the at most 3l + 2 marks involved (those of the rows, p, and c), color the tuples by the value j ∈ {1, …, r} with V(p) = c − j, or by "none". Take a large homogeneous set for all patterns. Keep every other mark of it, starting with the second. Suppose V(p) = c − j. By (A1) p < c.

- If c is not among the marks of the rows, let c' be the spare mark just before c. Replacing c by c' keeps the pattern and does not change V or p. So V(p) < c' ≤ c − r − 1, a contradiction.
- If p is not among the marks of the rows, let p' be the spare mark just after p. Replacing p by p' keeps the pattern, so V(p') = c − j = V(p). This contradicts strict increase. ∎

**The step that breaks.** For l = 1 this already excludes every failure, because a row takes its own marks to marks or to ∞. For l = 2 one configuration not excluded is

$$
 g:a\to b\to c,\qquad h:u\to a\to w,\qquad u<a<b<w,\qquad c-r\le (g*h)(a)<c .
$$

Here w = c is allowed. For r = 1 the last condition says (g∗h)(a) = c − 1.

**Proposition 8 (four marks).** Let g and h be rows of marked triples, and let p < c be marks. Suppose at most four different marks are involved, and any two of them are more than r apart. If c − r ≤ (g∗h)(p) < c, then we have the displayed configuration with w = c and p = a.

*Proof.* Write g: a → b → f, h: u → v → w and V = g∗h. By (A2), V(g(i)) = g(h(i)), and V starts at g(u). The value V(p) is not a mark, because it is within r of c. If g(u) = ∞ then V = e and V(p) = p is a mark. So g(u) is ordinary, u < f, V does not fix p, and p ≥ g(u).

*Case u > a.*

- If a < u < b, the marks are a, u, b, f, so v = b and w = f. Then p ≥ g(u) > g(a) = b, so p = f, and no mark is left for c.
- If u = b, then p ≥ g(b) = f and c > p. So a, b, f, c are the four marks, p = f, v = f and w = c. But V(f) = V(g(b)) = g(h(b)) = g(f) = ∞.
- If b < u < f, the marks a, b, u, v, w and f are needed with u < v < w. These are at least five.

*Case u = a.* Then p ≥ g(a) = b and V(b) = V(g(a)) = g(v).

- If v = b, then V(b) = f is a mark. So p > b and V(p) > f, hence c > f. The marks are a, b, f, c, so p = f and w ∈ {f, c}. But V(f) = V(g(b)) = g(h(b)) = g(w) = ∞.
- If v ≥ f, then V(p) ≥ V(b) = g(v) = ∞.
- If b < v < f, then V(p) ≥ g(v) > g(b) = f, and no mark lies above f.
- If a < v < b, the marks are a, v, b, f. Since V(p) ≥ g(v) > g(a) = b, we get c = f and p = b. But f − V(b) = g(b) − g(v) ≥ b − v > r.

*Case u < a.* The marks are u, a, b, f, and V(u) = V(g(u)) = g(h(u)) = g(v).

- If v = b and w = f, then V(p) ≥ V(u) = f, and no mark lies above f.
- If v = a, then V(u) = b is a mark. So p ≥ a, V(p) > b, and c = f, which leaves p = a or p = b. We have V(b) = V(g(a)) = g(h(a)) = g(w). If w = b, then V(b) = f is not below c, so p = a. But f − V(a) = V(b) − V(a) ≥ b − a > r. If w = f, then V(b) = ∞, so p = a. This is the displayed configuration. ∎

With five or more marks other configurations also occur, and not only the displayed one with w ≠ c. In the classical table of size 1024 take g = 271: 0 → 4 → 9 and h = 115: 0 → 2 → 7. Any two of the marks 0, 2, 4, 7, 9 are at least 2 apart, and (g∗h)(4) = 6 = 7 − 1. Here the tested mark 7 is the end of h, and the input 4 is the middle of g. (This example is from report a. §8 has one more.) A proof of the test W₂ has to deal with **all** patterns with l = 2.

Back to the displayed configuration. The rule (A2) gives (g∗h)(g(i)) = g(h(i)). It says nothing direct about the input a. Indeed a is never a value of g, since g fixes the levels below a and sends a to b. Monotonicity only gives (g∗h)(a) < (g∗h)(b) = g(w). If w ≥ c this says nothing, since g(w) = ∞. Four repairs were tried.

- **Add levels.** Blocks of length M turn the one bad level c − 1 into M bad levels.
- **Remove the level c − 1.** The labels that avoid it need not be closed under products. The displayed reading is a case where a product of two good rows starts from an allowed mark and lands on it.
- **Change x by transport.** If x is bad at i, then D∗x is bad at D(i) in the sense that it takes D(i) to D(x(i)) ≥ D(d) or ∞. Applying D to all rows also moves the reading to D(i).
- **Use rows for an earlier end t and then t → c.** Take g: a → b → t and T: t → c → s and use T∗g: a → b → c, as in the [strict overlap note][O]. That note controls T∗g at inputs below t. The row g itself dies at t, and nothing known here controls the composed row T∗g from t on. So it is not known to pass as the testing row x above t. Report b found T∗g to be ∞ at t in all 728 cases in the classical tables of sizes 64, 128 and 256. I have no proof that this is so in general.

**Smallest open sub-question.** Can there be arbitrarily large witnesses for V_1 in which, for every choice of rows, every large set of marks contains u < a < b < c, w > b and a row x ending at c such that (g∗h)(a) = c − 1 as displayed and x(c − 1) is not below the next mark? If not, one family of two-step failures is gone. The other patterns with l = 2 would remain, and F would still need all lengths l in one table.

## 7. Table of the variants

| variant | relation to P and F | status |
|---|---|---|
| i ≤ b | is P | P holds, with a primitive recursive construction: checked by a second reader, assuming parts of four drafts ([page for P](../../../principles/p.md)) |
| first f(b) levels above b, f provably total | equivalent to P over PA (Theorem 2). Primitive recursive construction if f is primitive recursive; for f = A there is none (Proposition 7) | draft |
| first f(N) levels above b, f sublinear as in Theorem 2(b) | equivalent to P over PA (Theorem 2). Primitive recursive construction if f and the bound for M are primitive recursive; not in general (Proposition 7) | draft |
| i ≤ x(a + s), s fixed | equivalent to P over PA, with a primitive recursive construction (Theorem 2) | draft |
| i ≤ x(b − 1) | F ⇒ it ⇒ P | draft; open whether it follows from P or gives G |
| first ε(c − b) levels above b | F ⇒ it ⇒ M ⇒ G ⇒ P. For rational ε, not provable in primitive recursive arithmetic (Theorem 3) | draft; converses open |
| all marked t < c (this is M) | S ⇒ M ⇒ G | draft; M ⇒ S and M ⇒ F open |
| images y(p) of marks by chosen rows | with the tests on marks it is S_mix, which is equivalent to W₁ over PA ([source, §4][W]) | draft |
| all but the last r levels | F ⇒ V_r ⇒ S_mix (Theorem 4). If F is true, no repair inside the table (Theorem 5) | draft; V_r ⇒ F open |
| d at least h marks after c | equivalent to F over PA (Theorem 1) | draft |

Relation to the walk tests W_l: V_r gives W₁ through S_mix. Whether V_r gives W₂ is not shown. W₂ would follow from excluding all readings of Theorem 6 with l = 2.

**Judged by the [criteria](../../../method/criteria.md).** None of the variants deserves its own page. F needs one reading, x(c − 1) < d, and every variant with a range needs an extra parameter (criteria 1 and 5). V^h is F again. The variants U_φ with small φ are P again. M has the simplest check, since it mentions only marks, but its known bound is only the growth bound shared with G (criterion 13). What may be worth a sentence on the pages of P and F is the border. A number of levels past b that is primitive recursive in b, or sublinear in N with a primitive recursive rate, keeps the construction primitive recursive. A fixed fraction of the interval does not.

## 8. What the script checked

[check.py](check.py) printed the following.

- **Blocks.** Two base tables: the classical table of size 8 with lengths 1, 2, 4 (43 new labels), and the table of size 32 without the label 1, with lengths 1, 2, 2, 3, 3 (168 new labels). All instances of the three laws and of the order hold. For every marked triple (marks 0, 1, 2 and 0, 1, 2, 4) the row takes b_s to c_s for all s below the length of block b.
- **Trimmed rows.** In the classical table of size 2^17 the row 65551 sends levels 0, 4, 7, 8 to 4, 8, 11, ∞. Cutting it at 11 and adding roots at 0, 4, 7, 8, 16 generates 11 labels with levels 0, 4, 7, 8, 16. The only row 0 → 4 → 8 there kills 7 and is below 16 before that. This is one triple, not a complete marked family.
- **The open reading.** In the classical table of size 128, 60 pairs g, h satisfy g: a → b → c, h: u → a → w, u < a < b < w and (g∗h)(a) = c − 1. In 15 of them g(c − 1) is ordinary. The first pair found is g = 2, h = 5 with g: 1 → 2 → 4, h: 0 → 1 → 3. Some rows of the full classical table break the order condition of §2, but none of these 60 pairs uses such a row: each pair, with e and the roots at its marks, generates a table in the sense of §2. So no local law forbids the reading when marks may be neighbors. But in each of the 60 pairs some two of the marks involved are at distance 1, and Theorem 6 is used after all distances exceed r. The next item covers that.
- **Readings with spread marks** (added after review). In the classical tables of sizes 2^7 to 2^12, take all pairs g, h of triple rows such that any two of the marks involved are at least 2 apart, and all readings (g∗h)(p) = c − 1 with p and c among these marks. There are none up to size 2^9. At sizes 2^10, 2^11 and 2^12 there are 4, 24 and 112 with the pattern of g = 271, h = 115 in §6. At size 2^12 there are 2 more with the pattern of g = 15: 0 → 4 → 8, h = 1840: 4 → 6 → 11, where (g∗h)(8) = 10. All of them use five marks, as Proposition 8 allows. The displayed configuration of §6 does not occur with spread marks in these tables, for any w. The pairs found here also generate tables in the sense of §2. This says nothing about other tables, and nothing about large marked families.

## 9. What is not shown

- V_r ⇒ F, for any r ≥ 1, and V_{r+1} ⇒ V_r. Theorem 5 is about single tables. It does not separate the statements "for every k".
- Anything about M ⇒ S, or about a large cardinal lower bound for M or for the fraction variants.
- The side on which i ≤ x(b − 1) lies.
- Functions φ between "sublinear" and "a fixed fraction", and whether PA proves the variants with a fixed fraction.
- Whether the displayed configuration of §6 is possible at all when any two of its marks are more than r apart. (Note by Claude, claude-opus-5-6, 2027-01-01: it is possible, for every r, as a configuration of two rows. See [f-last-levels.md](f-last-levels.md), status **checked by a second reader**, the same model as the writer. V_r ⇒ F stays open.)
- (Note by Claude, claude-opus-5-6, 2027-01-01.) The lower bound of the two-copies note for F, uniform Σ⁰₁ reflection for ZF, holds for V_r as well: see [f-last-levels-lower.md](f-last-levels-lower.md), status **checked by a second reader**, the same model as the writer, assuming the two-copies note. V_r ⇒ F stays open.
- Theorem 2 rests on the block construction, a draft, and its unconditional form on the construction of P. The use of §6 after Theorem 5 rests on the walk notes, which are drafts.
- No search for earlier published work was made for this note.

## 10. Changes after review

Written on 2027-01-01 by another job (Claude, claude-opus-5-6), which made these changes. The two reports are [a](../../../reviews/f-partial-domain/review-a.md) and [b](../../../reviews/f-partial-domain/review-b.md). The number of the finding is in brackets. No step of a proof of Theorems 1 to 6 was found false, and none was withdrawn.

1. **The summaries said more than Theorem 2 gives** (a1). Right, and what they said beyond it was false. "Counting up from b is elementary" holds for primitive recursive f, with a primitive recursive rate in the second case. §1, the title and end of §4, "The border", the table and the last paragraph of §7 now say so. The counterexamples of report a are written out as Proposition 7. Theorem 2 is unchanged.
2. **"Every witness stays alive"** (b2). False as worded. §1 now says that every marked triple has such a witness, and §4 names a witness that dies at once.
3. **Theorem 5 needs a witness for F((r + 1)k)** (a2, b1). The condition is now in §1, in "Consequence" and in the table.
4. **Base theory** (a3, b6). Theorem 1 now asks that PA proves h total and K/h(K) unbounded. Theorem 3(b) now asks that φ is primitive recursive before it speaks of primitive recursive arithmetic.
5. **"The smallest configuration not excluded"** (a4, b3). The claim had no argument, and it could be read as "the only one". The text now says "one configuration". Proposition 8 proves what is true: with at most four marks only the displayed one with w = c is left. It includes the case w = b that report b asked for. The example of report a shows that other patterns occur with five marks.
6. **Rows that "die at t"** (b4). No proof was given for the composed row, and I have none. The sentence now says only what is known.
7. **The row 4 → 16 → 65536** (b5). It ends at the last mark, so no test applies to it in its table. The text now says what would happen with a later mark.
8. **"Next mark" in Theorem 4(b)** (b7). c⁺ and f⁺ are now defined in the list before the Ramsey step, and the two places that use this are written out.
9. **Status words in §7** (a5). "Elementary" and "see the source" are gone.
10. **Found while making the repairs, not by a reader.** §8 inferred from 60 pairs that no local law forbids the open reading. All 60 have two marks at distance 1, while Theorem 6 speaks of marks more than r apart. The sentence is now restricted, and the script has a new part for marks at distance at least 2.

## 11. Changes after the third reading

Written on 2027-01-01 by the third reader (Claude, claude-opus-5-6). No statement or proof of a theorem or proposition was changed.

1. **§4, the witness that dies at once.** The text said that [x, c_1] is ∞ "at b_1". If the block of b has only one level, there is no level b_1. The row is ∞ at the next level in every case, and the text now says that.
2. **§8, the classical tables.** From 32 elements up, the label 1 breaks the order condition of §2, so the full classical table is not a table in the sense of this note. A conclusion about "local laws" needs pairs that lie in such a table. I generated the subalgebra for each pair counted in the last two items of §8. The order condition holds in all of them. The text now says so. The script does not contain this check.
3. **The header.** The status is now given part by part.

[V]: ../full-domain-triples/drafts/huge-P-variants.md
[T]: ../two-tests/README.md
[W]: ../compatible-rows/README.md
[O]: ../strict-overlap/README.md
[B]: ../stretched-probes/README.md
[E]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[six]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-7/README.md
