# Jónsson cardinals and boards with a shifted copy inside

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the pages on [Jónsson cardinals](../../../definitions/README.md), [CS](../../../principles/cs.md) and [DS](../../../principles/ds.md), the note [Strength](../../supercompact/exact-and-cover/Strength.md) and Friedman's 1998 paper. Revised the same day by a second Claude job (same model) after two reports; the changes are in [section 10](#10-changes-after-review). Read a third time the same day by another Claude job (same model), which made the small changes in [section 11](#11-changes-after-the-third-reading). Not peer reviewed.

Status: **checked by a second reader** for the example in section 1, all of section 2, Lemma 1, Theorem 2 (a) to (d) with its consequences for Closed Shift and Full Shift, Theorem 3, Theorem 4 and Proposition 5. The readers are three Claude jobs (claude-opus-5-6), the same model as the writer. Theorem 2 (d), Proposition 5, the example in section 1 and the ZFC theorem at the start of section 2 were read by the third one only. The first argument for (d) and for Proposition 5 is due to the second reader. **Draft** for everything that uses the step from F₃ to Con(T), and for the remark on CS in section 7. The questions in section 9 are **open**.

Report: [summary](../../../reviews/jonsson-subalgebras/summary.md), [report a](../../../reviews/jonsson-subalgebras/review-a.md), [report b](../../../reviews/jonsson-subalgebras/review-b.md), [report c](../../../reviews/jonsson-subalgebras/review-c.md). Reports a and b read the first version and say "holds with repairs named". Report c read the revised text and says that every theorem holds as written; it repairs two side sentences. Reports a and b both say that Lemma 1 and the proofs of Theorems 2 (a) to (c), 3 and 4 hold as written. Theorem 2 (d) comes from report b.

Depends on: Friedman's published proof that the statement of his Lemma 5.3 gives Con(T), used only for the consistency consequence of section 5. That step is a draft in this repository too. The remark on CS in section 7 uses "Reduction over PA" in [common-source.md](../../supercompact/exact-and-cover/common-source.md#reduction-over-pa) (checked by a second reader) and the paragraph "Lower bound with attribution" in [Strength, §6](../../supercompact/exact-and-cover/Strength.md#6-consequences-and-logical-accounting) (draft). Sections 3, 4 and 6, and the equivalence in section 5, use nothing beyond the definitions and standard facts.

## 1. Outcome

A Jónsson cardinal κ gives, for every structure on κ, a closed part that omits a value and has the same size. Number that part in increasing order. Suppose the operations of the structure are computed from the order by a recursion that the closed part also obeys, as the scores below are. Then the structure has a copy of itself inside itself, and the first omitted value is the first point that moves. I looked for a finite question that keeps this.

For an arbitrary structure this is false. The numbering carries a structure from the closed part back to κ, and that need not be the original one. Example: let κ be measurable, hence Jónsson, and let the structure on κ be a copy of (V_κ, ∈) with Skolem functions. A proper copy of it inside itself would give an elementary map i from V_κ to V_κ that is not the identity. The critical sequence of i has a limit λ < κ, because κ is regular and uncountable. Then i(λ) = λ, and i restricted to V_{λ+2} contradicts Kunen's theorem.

1. **Operations given in advance do not work.** One operation, the predecessor, refutes the naive version (section 2).
2. **Operations computed on the board do work.** This gives two short statements, Full Shift and the weaker Closed Shift (section 2). A Jónsson cardinal proves both directly, and so does an ω-Erdős cardinal. One p-subtle cardinal proves Closed Shift with p steps. One 2p-subtle cardinal proves Full Shift with p steps (section 4).
3. **Both are at least as strong as Friedman's finite statement about regressive functions.** One shift of one sequence already gives back his Lemma 5.3, by an elementary argument (section 5).
4. **Omitting values alone is provable in ZFC. Agreement alone is trivial.** The strength appears only when the two are joined (section 6).

**Judgement.** Both statements lie in the region of Friedman's results on subtle cardinals, not near Jónsson or Rowbottom cardinals. Their restriction to the marks is equivalent to his Lemma 5.3. That Full Shift lies there rests on Theorem 2 (d). An earlier version of this note called it open whether finite subtlety proves Full Shift.

## 2. Statements

**Why the operations must be computed on the board.** Take the single operation f(0) = 0, f(x) = x − 1 on {0,…,N−1}. It is regressive. Every nonempty closed set is an initial segment, so no closed set omits a value and contains a larger one. A strictly increasing map from one closed set to another that commutes with f is the identity: j(0) is a fixed point of f, so j(0) = 0, and then j(x) − 1 = j(x−1) gives j(x) = x. So the version for arbitrary operations on {0,…,N−1} is false already for one operation.

It does not help to look only at the values on tuples of marks. The condition (★) below fails for the same operation, already for one step and k = 1. If e₀ > 0, then f(e₀) = e₀ − 1 < e₀, but f(e₁) = e₁ − 1 is a different value. If e₀ = 0, then f(e₀) ≥ e₀, but f(e₁) = e₁ − 1 < e₁. What does hold for operations given in advance is weaker: the value depends only on the least entry. *For all k and m there is N such that every f on the increasing k-tuples from {0,…,N−1} with f(x) < min(x), or f(x) = 0 when min(x) = 0, has a set E of m points on which f(x) depends only on min(x).* This is a theorem of ZFC, usually named after Kanamori and McAloon. Proof: if it failed, compactness would give a counterexample f on all natural numbers. Choose a₀ and, by Ramsey's theorem, an infinite set B₀ above a₀ such that f(a₀, y) is the same for all increasing (k−1)-tuples y from B₀. This is possible because f takes at most a₀ + 1 values there. Choose a₁ in B₀ and an infinite B₁ ⊆ B₀ above a₁ in the same way, and so on. Then {a₀,…,a_{m−1}} is as required. This weaker statement does not compare values at tuples with different least entries, and (★) does.

**Boards and scores.** Fix k, t ≥ 1. Write |x| for the largest coordinate of a k-tuple x of natural numbers.

- A **board** is a finite set A of k-tuples that is *closed*: if x ∈ A and every coordinate of y is a coordinate of x, then y ∈ A. Its **points** are the coordinates of its tuples. P(A) is the set of points.
- A **rule** D is a set of order patterns (which entry is smaller, equal or larger) of lists (x, z, y₁,…,y_t, s₁,…,s_t), where x and the yᵢ are k-tuples and z and the sᵢ are numbers.
- The **score** s(x) = s_A(x) is defined for x ∈ A by recursion on |x|. It is the least point z < |x| of A such that, for some y₁,…,y_t ∈ A with every |yᵢ| < |x|, the list (x, z, y₁,…,y_t, s(y₁),…,s(y_t)) has a pattern in D. If there is no such z, then s(x) = |x|.

Only the order of the points matters, so points may be renumbered. This is Friedman's function Df(B;A) ([1998, p. 839](https://arxiv.org/pdf/math/9811187#page=37)).

**Full Shift.** For all k, t, p ≥ 1 and every rule D there are a board A, points e₀ < … < e_p with {e₀,…,e_p}ᵏ ⊆ A, and a strictly increasing map j from the points of A below e_p to points of A, such that

1. j(z) = z for every point z < e₀, and j(eᵢ) = eᵢ₊₁ for i < p;
2. if every coordinate of x is below e_p, then x ∈ A if and only if jx ∈ A, and in that case s(jx) = j(s(x)).

Here jx means j applied to each coordinate.

**Closed Shift.** The same, but j need only be defined on some set C of points of A below e_p. C contains every point below e₀ and the points e₀,…,e_{p−1}. C is closed under scores: if x ∈ A has all coordinates in C, then s(x) ∈ C. Condition 2 is asked for tuples x with all coordinates in C.

**Marked Shift.** Only a consequence for the marks: for every x ∈ {e₀,…,e_{p−1}}ᵏ, with x⁺ obtained by replacing each eᵢ by eᵢ₊₁,

> (★) either s(x) = s(x⁺) < e₀, or s(x) ≥ e₀ and s(x⁺) ≥ e₁.

Full Shift gives Closed Shift, with C the set of all points below e_p. Closed Shift gives Marked Shift. Indeed s(x⁺) = j(s(x)). If s(x) < e₀ it is fixed. If s(x) ≥ e₀ then j(s(x)) ≥ j(e₀) = e₁.

**Example.** Let k = t = 1, and let the rule accept z when z < y and s(y) = y. So s(x) is the least z for which some y with z < y < x has s(y) = y. On the points 0, 1, 2, 3, 4 the scores are 0, 1, 0, 0, 0. With p = 2, the marks 0, 1, 2 fail: j(1) = 2, so s(1) = 1 would force s(2) = 2. The marks 2, 3, 4 work, with j fixing 0 and 1.

**The chain of closed sets.** Let D₀ = P(A), and let Dᵢ be the set of points jⁱ(z) where the i-fold iterate is defined. Then D₀ ⊇ D₁ ⊇ … ⊇ D_p.

- *Each Dᵢ is closed under scores.* Let x ∈ A have coordinates in Dᵢ, so x = jⁱx′. By condition 2, used i times backwards, x′ ∈ A. The scores of x′, jx′, …, jⁱ⁻¹x′ lie in the domain of j, and s(x) = jⁱ(s(x′)).
- *Each Dᵢ (1 ≤ i ≤ p) omits eᵢ₋₁, which Dᵢ₋₁ contains.* We have eᵢ₋₁ = jⁱ⁻¹(e₀). If this were jⁱ(z), then e₀ = j(z), since j is injective. But j(z) = z < e₀ for z < e₀, and j(z) ≥ e₁ for z ≥ e₀.

So this is a chain of closed sets, each omitting a value that the previous one has, with scores that agree at corresponding points. The size condition of a Jónsson cardinal has become the existence of j.

## 3. From an infinite board to a finite one

Let κ be an infinite limit ordinal. Define s on all k-tuples of ordinals below κ by the same recursion, with all ordinals below κ as points. Let M = (κ, <, s).

**Lemma 1.** Let H be an elementary substructure of M, let J: H → M be an elementary map, and let e₀ < … < e_p be ordinals below κ. Assume that H contains every ordinal below e₀ and the points e₀,…,e_{p−1}, that J fixes every ordinal below e₀, and that J(eᵢ) = eᵢ₊₁ for i < p. Then the instance (k, t, p, D) of Closed Shift holds. If moreover e_p ∈ H and J maps H into H, then this instance of Full Shift holds.

*Proof.* Let j₀ be J restricted to the elements of H below e_p. It is strictly increasing.

*Orbits are finite.* Elements below e₀ are fixed. Conversely j₀(w) < e₀ only for w < e₀, since w ≥ e₀ gives j₀(w) ≥ e₁. Say that z is in block i when eᵢ ≤ z < eᵢ₊₁ (i < p), and in block p when z ≥ e_p. If w ∈ H is in block i ≤ p−2, then j₀(w) is in block i+1, because eᵢ₊₁ ∈ H. If w is in block p−1, then j₀(w) ≥ e_p is outside the domain of j₀. So j₀ raises the block of every element that it moves by exactly one. Hence a tuple has only finitely many images under the iterates of j₀ and of its inverse, where they are defined.

*Attaining lists.* For a tuple x with s(x) < |x|, let L(x) consist of the lexicographically least list (y₁,…,y_t) of tuples with |yᵢ| < |x| that shows that s(x) is accepted by D, together with the constant tuple (s(x),…,s(x)). Otherwise L(x) is empty. L is definable in M without parameters. So if x has coordinates in H, then s(x) ∈ H, all coordinates of L(x) lie in H, J(s(x)) = s(Jx) and J(L(x)) = L(Jx).

*The finite set.* Let A₀ be the least set that contains {e₀,…,e_p}ᵏ and, with each x, all tuples made from coordinates of x and all members of L(x). It is finite: by induction on |x|, the closure of x consists of the finitely many tuples y made from coordinates of x and of the closures of the members of the finitely many lists L(y), and these members have a largest coordinate below |x|. Let A be the set of all images of members of A₀ under iterates of j₀ and of its inverse, where defined. A is finite.

*A is closed under both operations.* For tuples made from the same coordinates this is clear. For L it is enough to see that one step commutes with L. Forward: if all coordinates of x are in H and below e_p, then the coordinates of L(x) are in H and below |x| < e_p, so j₀(L(x)) is defined and equals L(j₀x). Backward: if x = j₀x′, then L(x) = j₀(L(x′)) by the same fact, so the inverse is defined on L(x) and gives L(x′).

*Scores.* On A the score s_A computed inside A is the restriction of s. Use induction on |x|. A list inside A uses the correct lower scores, so it is also a list in the infinite board, and s_A(x) ≥ s(x). If s(x) < |x|, then s(x) is a point of A and L(x) ⊆ A, so s_A(x) ≤ s(x).

*The conditions.* Let C = P(A) ∩ H ∩ e_p and let j be the restriction of j₀ to C. Every point of A below e₀ is in C. If x ∈ A has coordinates in C, then s(x) ∈ H, s(x) ≤ |x| < e_p, and s(x) is a point of A. So C is closed under scores. By the choice of A, jx ∈ A for such x, and x ∈ A whenever jx ∈ A. Also s(jx) = j(s(x)). This is Closed Shift.

If also e_p ∈ H and J maps H into H, then A₀ consists of tuples from H, hence so does A. Then C contains every point of A below e_p. This is Full Shift.

Finally number the points of A by natural numbers in increasing order. ∎

## 4. Upper bounds

**Theorem 2.** Each of the following is proved in ZFC.

- (a) A Jónsson cardinal implies Full Shift. So does a [Rowbottom](../../../definitions/README.md) cardinal.
- (b) An [ω-Erdős cardinal](../../../definitions/omega-erdos.md) implies Full Shift.
- (c) If there is a [p-subtle](../../../definitions/n-ineffable-and-n-subtle.md) cardinal, then Closed Shift holds for this p and all k, t, D.
- (d) If there is a 2p-subtle cardinal, then Full Shift holds for this p and all k, t, D. (The argument is from report b.)

*Proof of (a).* Let κ be Jónsson and M as in section 3. Take a proper elementary substructure B of M with κ elements. Its increasing enumeration is a bijection J: κ → B, since B has order type κ. Let s′ be the score of B carried back to κ along J. M satisfies the sentence that s obeys the recursion with all elements as points. So B satisfies it, and so does (κ, <, s′). The recursion has one solution on κ, so s′ = s. Hence J: M → M is elementary. It is not the identity, because B ≠ κ. Let e₀ be the least ordinal it moves. Then J(e₀) > e₀, and eᵢ = Jⁱ(e₀) is strictly increasing. Apply Lemma 1 with H = M.

Let κ be Rowbottom, with κ > ℵ₁ as in the definition, and let f color the finite subsets of κ with κ colors. Replace every color ≥ ω₁ by 0. Some set H of size κ uses only countably many of the new colors, so f omits a color below ω₁ on it. So κ is Jónsson.

*Proof of (b).* Let κ be ω-Erdős. Fix a one-to-one coding of pairs (formula of the language of M, finite list of ordinals below κ) by ordinals below κ. κ is regular and uncountable, since every ω-Erdős cardinal is inaccessible ([Wilson 2018, p. 2](https://arxiv.org/pdf/1807.02207#page=2)). So the infinite limit ordinals α < κ such that the codes of pairs with ordinals below α are below α form a closed unbounded set E. Color a set a₁ < … < a_{2n} of members of E by 1 plus the least code of a formula φ and a list w of ordinals below a₁ such that φ(w, a₁,…,aₙ) and φ(w, aₙ₊₁,…,a₂ₙ) have different truth values. Use 0 if there is none, and 0 for sets of odd size. This is regressive. Take an increasing sequence ι₀ < ι₁ < … in E on which the color depends only on the size.

No color is nonzero. Otherwise one φ and one w would have different truth values on each two of three successive blocks of n points, which is impossible for two truth values. So, for two increasing n-tuples u, v from the sequence and parameters below the first points of both, u and v satisfy the same formulas: compare both with a block above them.

Let H be the set of elements definable in M from ordinals below ι₀ and the points ιₙ. It is an elementary substructure, because the order gives definable least witnesses. Send the element defined by φ from w < ι₀ and ι_{i₁},…,ι_{iₙ} to the element defined by φ from w and ι_{i₁+1},…,ι_{iₙ+1}. By the last paragraph this is well defined and elementary. It maps H into H, fixes all ordinals below ι₀, and sends ιₙ to ιₙ₊₁. Apply Lemma 1 with eᵢ = ιᵢ.

*Proof of (c).* Let κ be p-subtle, with the coding and the closed unbounded set E as in (b). To an increasing p-tuple a = (a₀,…,a_{p−1}) from E assign the set S(a) ⊆ a₀ of the codes of all pairs (φ, w) with w below a₀ such that M satisfies φ(w, a₀,…,a_{p−1}). To other tuples assign the empty set. There are points e₀ < … < e_p in E on which this is homogeneous. So S(e₀,…,e_{p−1}) and S(e₁,…,e_p) agree below e₀. This says that (e₀,…,e_{p−1}) and (e₁,…,e_p) satisfy the same formulas with parameters below e₀.

Let H be the set of elements definable from ordinals below e₀ and e₀,…,e_{p−1}. As in (b), replacing each eᵢ by eᵢ₊₁ in the definitions gives an elementary map J: H → M that fixes all ordinals below e₀. Apply Lemma 1. Here J need not map H into H, so Full Shift does not follow from this argument.

*Proof of (d).* The idea is to take more homogeneous points than marks. Put q = 2p and let κ be q-subtle. As in (c) there are e₀ < … < e_q in E such that (e₀,…,e_{q−1}) and (e₁,…,e_q) satisfy the same formulas with parameters below e₀. Let H be the set of elements definable from ordinals below e₀ and e₀,…,e_{q−1}, and let J: H → M replace each eᵢ by eᵢ₊₁ in the definitions. J is elementary and fixes all ordinals below e₀.

Use only e₀,…,e_p as marks. Since p ≤ q − 1, they all lie in H. The hypotheses of the first part of Lemma 1 hold. Form j₀, A₀, A and C = P(A) ∩ H ∩ e_p as in its proof. Everything in Full Shift is proved there, except that C contains *every* point of A below e_p. So let w < e_p be a point of A. We show w ∈ H.

The map j₀ is injective. So each member of A has the form j₀ⁿ(x) with x ∈ A₀ and n an integer, where negative powers are powers of the inverse. Thus w = j₀ⁿ(v) for a coordinate v of some x ∈ A₀. The set A₀ comes from {e₀,…,e_p}ᵏ by reselecting coordinates and by the definable operation L. Hence v is definable from ordinals below e₀ and e₀,…,e_p.

- *n < 0.* Then w is in the domain of j₀, so w ∈ H.
- *n = 0.* Then w = v ∈ H, because p ≤ q − 1.
- *n > 0.* If v < e₀, then w = v ∈ H. Otherwise v is in some block i ≥ 0. Each step raises the block by one, and w < e_p, so i + n ≤ p − 1 and n ≤ p − 1. Let v be defined by a formula φ from a list u of ordinals below e₀ and e₀,…,e_p. By induction on l ≤ n, the point j₀ˡ(v) is defined by φ from u and e_l,…,e_{l+p}. Indeed, for l < n all of these marks are among e₀,…,e_{q−1}, since l + p ≤ 2p − 2, so J may be applied. For l = n we get that w is definable from u and eₙ,…,e_{n+p}. As n + p ≤ 2p − 1 = q − 1, w ∈ H.

So C is the set of all points of A below e_p, and this is Full Shift. ∎

Write [T](../../../definitions/finite-subtlety-scheme.md) for ZFC with a separate axiom "there is a d-subtle cardinal" for each standard d ≥ 1. Part (c) is one proof in ZFC with p as a variable. So [U](../../../definitions/all-subtle-degrees.md), which has the single axiom for all d, proves Closed Shift. Each instance (k, t, p, D) says that a finite search succeeds, and T proves each instance. Hence PA proves: if T is sound for such statements (Σ⁰₁ soundness), then Closed Shift holds.

Part (d) is also one proof with p as a variable. In the same way, U proves Full Shift, and PA proves that Σ⁰₁ soundness of T implies Full Shift.

## 5. Lower bound: one shift gives full regularity

Let E be a set of points of a board with Eᵏ ⊆ A. Following Friedman (p. 836), s is **regressively regular** over E if, for all x, y ∈ Eᵏ with the same order type, s(x) < min(x) implies s(y) = s(x) < min(y). Write **F₃** for the statement of his [Lemma 5.3](https://arxiv.org/pdf/math/9811187#page=38): for every k, t, m and rule D there is a board whose score is regressively regular over some E with m points.

(★) compares only a tuple with its next shift. F₃ compares all tuples of one order type.

**Theorem 3.** Marked Shift and F₃ are equivalent. The proof is elementary and can be carried out in PA. So Closed Shift and Full Shift each imply F₃ over PA.

*Proof that F₃ implies Marked Shift.* Take E = {e₀ < … < e_p} regressively regular for the same rule. Let x be as in (★). Then x and x⁺ have the same order type. Suppose s(x) < min(x). Then s(x⁺) = s(x). The same value is below min(y) for every y in Eᵏ of this type, and one such y contains e₀. So s(x) < e₀. Suppose s(x) ≥ min(x). Then s(x⁺) ≥ min(x⁺), since otherwise regularity from x⁺ to x would give s(x) < min(x). So s(x) ≥ e₀ and s(x⁺) ≥ e₁.

*Proof that Marked Shift implies F₃.* The idea is to search downward for copies of e₀. Given k, t, m and D, let K = k + m and p = k + m. We use one rule D′ for K-tuples.

*Notation.* An order type τ of k-tuples with q = q(τ) different values assigns to each increasing q-tuple u a k-tuple u_τ. There are at most kᵏ types. Two kinds of K-tuples have a meaning.

- **f-codes.** For a k-tuple x let ⌜x⌝ = (x, |x|,…,|x|), and write f(x) = s(⌜x⌝).
- **gᵢ-codes**, for 1 ≤ i ≤ m. For z₁ < … < z_{k+i} the code is (z₁,…,z_{k+i}, z_{k+i},…,z_{k+i}). Write gᵢ(z₁,…,z_{k+i}) for its score.

In an f-code, entry k+1 is the maximum of the first k entries. In a gᵢ-code it is larger than all of them. The number of different entries gives i. So the order pattern of a tuple shows which kind it is.

*The rule D′.* On an f-code it runs D, reading f-codes only. On other tuples that are not gᵢ-codes it accepts nothing. On the code of (z₁,…,z_{k+i}) it accepts w if w < z₁ and the following hold. Put b_l = g_l(z₁,…,z_{k+l}) for 1 ≤ l < i, and c_τ = f((z₁,…,z_{q(τ)})_τ) for each type τ.

- (i) b₁ < … < b_{i−1} < w, and c_τ < w for every τ with c_τ < z₁.
- (ii) For every τ and every set I ⊆ {1,…,i−1} with |I| + 1 ≤ q(τ), let u be the increasing q(τ)-tuple that consists of the b_l with l ∈ I, then w, then z₁,…,z_{q(τ)−|I|−1}. Then ⌜u_τ⌝ is in the board. If c_τ < z₁, then f(u_τ) = c_τ. If c_τ ≥ z₁, then f(u_τ) ≥ min(u).

All tuples read here have largest entry at most z_{k+i−1}, which is below z_{k+i}. They and their scores can be listed as lower witnesses, and conditions (i) and (ii) depend only on the order pattern of the list. Their number is bounded in terms of k and m. So D′ is a rule with some number t′ of lower witnesses. Shorter lists are padded by repetition.

Apply Marked Shift to K, t′, p and D′. We get a board A and points e₀ < … < e_p with (★). The k-tuples x with ⌜x⌝ ∈ A form a board A_k with the same points, and f is its score for the rule D. From now on c_τ = f((e₀,…,e_{q(τ)−1})_τ).

*Claim.* For i = 0, 1, …, m: the numbers b_l = g_l(e₀,…,e_{k+l−1}), 1 ≤ l ≤ i, satisfy b₁ < … < bᵢ < e₀. If i ≥ 1, then b₁ is larger than every c_τ that is below e₀. And

> (†ᵢ) for every τ and every I ⊆ {1,…,i} with |I| ≤ q(τ), let u consist of the b_l with l ∈ I and then e₀,…,e_{q(τ)−|I|−1}. Then u_τ ∈ A_k. If c_τ < e₀, then f(u_τ) = c_τ. Otherwise f(u_τ) ≥ min(u).

For i = 0 the set I is empty, f(u_τ) = c_τ, and there is nothing to prove.

*Step from i−1 to i.* Let x be the gᵢ-code of (e₀,…,e_{k+i−1}). Then x⁺ is the gᵢ-code of (e₁,…,e_{k+i}). First we show that **the rule accepts w = e₀ at x⁺**.

- The numbers that the rule reads as b_l at x⁺ are g_l(e₁,…,e_{k+l}). By (★) they equal b_l, because b_l < e₀.
- By (★), the number read as c_τ at x⁺ is c_τ itself if c_τ < e₀, and is at least e₁ otherwise. So both cases in (i) and (ii) are decided at x⁺ as they are for e₀.
- Condition (i) holds, since b_{i−1} < e₀ and every c_τ < e₀ is below w = e₀. Also w < e₁.
- In condition (ii) the tuple u consists of b_l (l ∈ I), then e₀, then e₁,…,e_{q(τ)−|I|−1}. This is the tuple of (†ᵢ₋₁) for the same I. So (ii) holds.

Therefore s(x⁺) ≤ e₀ < e₁. By (★), bᵢ = s(x) < e₀. This is below |x|, so bᵢ was accepted by the rule at x. Condition (i) gives b_{i−1} < bᵢ and, for i = 1, that b₁ is above every c_τ < e₀. Condition (ii) at x says exactly that (†ᵢ) holds for the sets I ∪ {i} with I ⊆ {1,…,i−1}. For sets without i it is (†ᵢ₋₁). This proves the claim.

*End.* Let E′ = {b₁,…,b_m}. Let y ∈ E′ᵏ have type τ. Then y = u_τ, where u lists the different values of y. Use (†ₘ) with |I| = q(τ). We get y ∈ A_k. If c_τ < e₀, then f(y) = c_τ < b₁ ≤ min(y), the same value for all y of type τ. Otherwise f(y) ≥ min(y) for all y of type τ. So f is regressively regular over E′ on the board A_k. This is F₃. Every step is a bounded argument about finite sets. ∎

**Consequence.** Friedman's argument from Lemma 5.3 onwards (Lemmas 5.5 to 5.90 and [Theorem 5.91](https://arxiv.org/pdf/math/9811187#page=90)) derives the consistency of T in ZFC. The repository already uses his proof in this way ([Strength, §6](../../supercompact/exact-and-cover/Strength.md#6-consequences-and-logical-accounting)). I did not check his later lemmas. If this is right, then over ZFC

Σ⁰₁ soundness of T ⟹ Full Shift ⟹ Closed Shift ⟹ Marked Shift ⟺ F₃ ⟹ Con(T).

The first arrow is Theorem 2 (d). The last arrow is a draft. If the last arrow is right and T is consistent, then T does not prove any of these statements.

**A limit from above.** ZFC with a Jónsson cardinal proves Full Shift. So if that theory is consistent, Full Shift does not imply its consistency over ZFC, by Gödel's second theorem. The same holds with an ω-Erdős cardinal, and, by (c) and (d), for Closed Shift and Full Shift with any recursively axiomatized theory that proves U. The finite form therefore loses the strength of Jónsson and Rowbottom cardinals.

## 6. The erasure test

**Omission without agreement: a theorem of ZFC.**

**Theorem 4.** ZFC proves: for all k, t, p and every rule D there are a board A, points e₀ < … < e_p with {e₀,…,e_p}ᵏ ⊆ A, and for each l ≤ p a set X_l of points of A that is closed under scores, contains every point of A below e_l and all of e_{l+1},…,e_p, and omits e_l.

*Proof.* Let κ = ω_{p+1} and M as in section 3. For a set X ⊆ κ let Hull(X) be the set of elements definable in M from members of X. Choose e_p, e_{p−1}, …, e₀ in this order, with ω_l ≤ e_l < ω_{l+1} and

Hull(e_l ∪ {e_{l+1},…,e_p}) ∩ ω_{l+1} = e_l,

where e_l is also read as the set of smaller ordinals. This is possible. For α < ω_{l+1} the hull of α ∪ {e_{l+1},…,e_p} has at most ℵ_l elements. So its part below ω_{l+1} is bounded in ω_{l+1}. Closing off ω times above ω_l gives the required e_l. Let A₀ be the finite set from the proof of Lemma 1. It is closed as a board, and it contains L(x) for each of its members x. The induction in the paragraph "Scores" of that proof uses only these two facts. So the scores of A₀ are the true ones. Let X_l = P(A₀) ∩ Hull(e_l ∪ {e_{l+1},…,e_p}). It omits e_l, it is closed under scores because s is definable, and it has the required points. ∎

It also gives a nested chain. The sets P(A₀) ∩ Hull(e₀ ∪ {eᵢ,…,e_p}) for i = 1, …, p decrease with i. The i-th one omits e₀,…,eᵢ₋₁, because its hull is contained in each hull used above to omit e_l with l < i. So a chain of closed sets, each omitting a value that the previous one has, costs nothing beyond ZFC. This is the finite trace of the fact that ordinary cardinal arithmetic gives proper closed sets of *smaller* size.

**Agreement without omission: trivial.** If all the clauses j(eᵢ) = eᵢ₊₁ are dropped, the identity satisfies everything else. It is not enough to drop only j(e₀) = e₁: for p ≥ 2 the clause j(e₁) = e₂ remains, and the identity violates it. I did not study that version.

So the strength does not come from omission as such. It comes from a closed part that omits a value *and* looks like the whole.

**The variant not settled.** Keep j(eᵢ) = eᵢ₊₁ and agreement of scores, but do not ask that j fix the points below e₀. I did not decide whether ZFC proves this. When j is defined on all points below e_p, the missing clause comes back by itself, up to one condition on the board.

**Proposition 5.** (The argument is from report b.) Let A, e₀ < … < e_p and j be as in Full Shift, except that j need not fix the points below e₀. Then there are points m₀ < … < m_p with mᵢ ≤ eᵢ such that A, these points and the restriction of j to the points below m_p have all properties in Full Shift, except perhaps {m₀,…,m_p}ᵏ ⊆ A.

*Proof.* The points below e_p are an initial segment of the finite order P(A), and j is strictly increasing on them. So j(z) ≥ z for each of them, by induction on z. Let m₀ be the least point with j(m₀) > m₀. It exists and m₀ ≤ e₀, because e₀ moves. All points below m₀ are fixed. Put mᵢ₊₁ = j(mᵢ) for i < p. By induction mᵢ ≤ eᵢ: if i < p and mᵢ ≤ eᵢ < e_p, then j(mᵢ) is defined and is at most j(eᵢ) = eᵢ₊₁. The mᵢ increase strictly, because m₀ < j(m₀) and j is strictly increasing. Since m_p ≤ e_p, condition 2 holds for all tuples with coordinates below m_p. ∎

So on boards of the form P(A)ᵏ, where the last condition is automatic, this version and Full Shift say the same. In general the question is which tuples the board contains. The proofs in section 4 do not give boards of the form P(A)ᵏ.

## 7. Prior work and judgement

- **In the repository.** The earlier [Jónsson direction, §4](../../strong/three-points/three-points-and-directed-families.md) shows that no list of size bounds on generated closed sets can give a finite principle. Here sizes are not used at all, which avoids that obstruction. [Definably Jónsson](../../../definitions/definably-jonsson.md) colors infinite sequences and is unrelated to this form.
- **Rowbottom is already Friedman's case.** "Few colors on a large set" has the finite form "few values below the minimum". His Proposition A asks for at most kᵏ regressive values on a cube Eᵏ, for every suitable system of finite functions (see its use in the proof of Lemma 5.1, p. 836). I propose no separate Rowbottom statement.
- **CS.** [CS](../../../principles/cs.md) also asks for maps that preserve scores and fix everything below the first source point. It has maps as letters, return maps, and targets disjoint from the source. The present statements have none of these. They have one map, which is applied again to its own values. I claim no implication between CS and Full Shift. CS implies Marked Shift over PA, if CS implies F₃ there. That has two steps. From CS to the original return-map principle: [Reduction over PA](../../supercompact/exact-and-cover/common-source.md#reduction-over-pa), checked by a second reader. From there to F₃: the paragraph "Lower bound with attribution" in [Strength, §6](../../supercompact/exact-and-cover/Strength.md#6-consequences-and-logical-accounting), a draft. So this remark is a draft too.
- **Shifts.** Friedman's later work has statements in which a finite set is invariant under an "upper shift" that fixes the small coordinates, with announced strength near T. The repository lists them ([KG, UK, US](../../../literature/finitary-literature.md#shifts-kernels-and-invariant-choice)). The idea of a shift that fixes what is below it is therefore not new. I did not compare the statements in detail.
- **Web search.** Three searches, for finite versions of Jónsson algebras with regressive functions, for virtual embeddings with ω-Erdős cardinals, and for regressive colorings with omitted values, found no statement of this form. Priority is open.

Against the [criteria](../../../method/criteria.md):

| criterion | verdict |
|---|---|
| short and finite (1, 3) | fair: one recursion and one map |
| not a model in disguise (4, 5) | passes: no rule was added for the lower bound |
| strength from the cardinal's own ability (10) | passes as a mechanism: a self-copy whose first moved point is an omitted value |
| substantial lower bound (13) | passes through F₃, by citation |
| different from Friedman (16) | **fails** for Marked Shift. Closed Shift and Full Shift are in the same region, by Theorem 2 (c) and (d) |
| a new part of the hierarchy (17) | **fails** as far as known: no strength near Jónsson cardinals |

**Lesson.** A finite board can record that a copy fixes what is below it and moves one point. It does not record that the copy is as large as the whole. Indiscernible points supply the former, and p-subtle cardinals already have enough of them.

**Decision.** Redirect for Jónsson and Rowbottom cardinals. Keep Theorem 3 as a tool: to get F₃ from a new principle, it is enough to find one sequence of marks with (★).

## 8. Finite check

[check-one-shift.py](check-one-shift.py) is plain Python. This is the version changed after the reports. It ran for 9 seconds and printed:

```
part 1: Closed Shift, p=1, least number of points -> number of rules: [(2, 128), (3, 128)]
part 1: Closed Shift, p=2, least number of points -> number of rules: [(3, 32), (4, 128), (5, 80), (6, 16)]
part 1: Closed Shift, p=3, least number of points -> number of rules: [(4, 32), (5, 128), (6, 80), (7, 16)]
part 1: Full Shift, p=1, least number of points -> number of rules: [(2, 128), (3, 128)]
part 1: Full Shift, p=2, least number of points -> number of rules: [(3, 32), (4, 128), (5, 80), (6, 16)]
part 1: Full Shift, p=3, least number of points -> number of rules: [(4, 32), (5, 128), (6, 80), (7, 16)]
part 2: k=1 m=1 points=7: 20000 boards, shift condition held on 13273, b_1..b_m regular on all of them; regressive types met 4088 times, b differs from 0..m-1 on 4088
part 2: k=1 m=2 points=7: 6000 boards, shift condition held on 1060, b_1..b_m regular on all of them; regressive types met 140 times, b differs from 0..m-1 on 140
part 2: k=1 m=3 points=8: 300 boards, shift condition held on 6, b_1..b_m regular on all of them; regressive types met 0 times, b differs from 0..m-1 on 0
part 2: k=2 m=1 points=7: 3000 boards, shift condition held on 473, b_1..b_m regular on all of them; regressive types met 242 times, b differs from 0..m-1 on 251
part 2: k=2 m=2 points=8: 200 boards, shift condition held on 5, b_1..b_m regular on all of them; regressive types met 6 times, b differs from 0..m-1 on 2
```

Part 1 finds the least number of points of a board for Closed Shift and for Full Shift with k = t = 1, for all 256 rules. The two lists of numbers are the same. Part 2 computes the rule D′ on random boards with random rules D. All rules D in part 2 have one lower witness (t = 1). They may accept any order pattern of their lists. Whenever (★) held, it confirmed the end of the proof of Theorem 3: the bᵢ increase, they lie below e₀, and f is regular over them. This tests the bookkeeping of that proof in very small cases. It says nothing about strength, and it does not test sections 3, 4 and 6.

## 9. What is not shown

- **No lower bound near Jónsson, Rowbottom or ω-Erdős cardinals**, for any of the statements.
- **Full Shift from a p-subtle cardinal is open.** Theorem 2 (d) uses a 2p-subtle one. The obstacle in the proof of (c): a point of the board below e_p may come from an attaining list of a tuple that contains e_p. It need not be definable from e₀,…,e_{p−1}, so the map is not defined there.
- **Full Shift from Closed Shift, and Closed Shift from F₃, are open.** Smallest version of the first question: does PA prove Full Shift with p steps from Closed Shift with some larger number of steps? The extra marks of (d) help only if the map is also defined on the attaining lists, and Closed Shift asks only that C is closed under scores. The obstacle for the second is that closing a set under scores may need terms of unbounded depth, while F₃ controls only scores of tuples of marks.
- **Equivalence with Σ⁰₁ soundness of T is open**, as it is for the related principles here.
- **The dependence on p for a fixed p is not determined.** Theorem 3 uses p = k + m.
- **Con(T)** rests on Friedman's published proof after Lemma 5.3. It was not rechecked.
- **Theorem 2 (d) and Proposition 5 have one reader each**, report c, apart from the jobs that found them and wrote them out. All are the same model.
- **The variant of section 6 on general boards** is not decided.
- **The base theory for Theorem 4** was not studied. The proof uses p + 1 uncountable cardinals.

## 10. Changes after review

The letter is the report, the number its finding. No statement or proof of Lemma 1, Theorem 2 (a) and (c) or Theorem 3 was changed.

1. **Full Shift from finite subtlety** (b1, a7). The note called this open. Report b answers it: a 2p-subtle cardinal is enough. Added as Theorem 2 (d), with the consequences in sections 1, 4, 5, 7 and 9. Report a gives a different argument from a (3p+2)-ineffable cardinal. It is not used here, since (d) is shorter and asks for less.
2. **"Agreement without omission: trivial"** (a1, b2). The sentence was false for p ≥ 2. All the clauses j(eᵢ) = eᵢ₊₁ must be dropped, not only the first. Outcome 4 of section 1 stands in this form.
3. **Operations given in advance** (a2, b4). The note said, without naming a statement, that statements about marks alone are theorems of ZFC. For (★) this is false, and the predecessor refutes it. The weaker statement that ZFC does prove is now written out with a proof.
4. **A copy of the structure inside itself** (b3). The opening of section 1 said this of every structure. It is false in general. It is now restricted to operations that are determined by the order, with a counterexample. The proof of Theorem 2 (a) uses only the restricted form.
5. **CS and Marked Shift** (a3, b5). The dependence on a draft was not stated. It is now in the header and in section 7.
6. **Regularity of ω-Erdős cardinals** (b6). A source is given in the proof of (b).
7. **Scores on A₀ in Theorem 4** (a6). Lemma 1 was proved for A, not for A₀. The same induction applies, and the reason is now given.
8. **Which points cause the trouble** (a5). "Below e_{p−1}" is now "below e_p" in section 9.
9. **The script** (a4). For k = 2 it left out order patterns with more than four values. It now lists all. The numbers in the last two lines of section 8 changed for this reason. That t = 1 throughout is now said. A search for Full Shift with k = t = 1 was added. Its numbers agree with those that report b found with its own program.
10. **The variant without fixed points** (b7). A remark, not an error. Added as Proposition 5.

## 11. Changes after the third reading

Made by the third reader, Claude (claude-opus-5-6), on 2027-01-01. No statement or proof of a theorem, lemma or proposition was changed. Section 10 is left as it was written.

1. **The opening sentence of section 1** (finding 1 of report c). It spoke of operations "determined by the order alone". That was still too wide. An operation can be determined by the order through a definition that a closed part does not obey. Example: in the model L[U], built from a normal measure U on κ, there is a well-order of the whole universe that can be defined from ordinals. Take the least structure on κ, in this well-order, that is isomorphic to (V_κ, ∈) with Skolem functions. It depends on κ alone, and the argument of section 1 shows that it has no proper copy inside itself. What the proof of Theorem 2 (a) uses is a recursion on the order, stated in the structure itself. The sentence now says this.
2. **"A limit from above" in section 5** (finding 2 of report c). Gödel's theorem needs a recursively axiomatized theory. The words are added.
3. **Status words.** Theorem 2 (d), what follows from it, Proposition 5, the example in section 1 and the ZFC theorem in section 2 are no longer marked as drafts. The sentence that T does not prove these statements now carries its condition, the draft step to Con(T).

## Sources

- Harvey M. Friedman, [*Finite functions and the necessary use of large cardinals*](https://arxiv.org/pdf/math/9811187), Annals of Mathematics 148 (1998), 803–893. Read for this note: pages 804–806, 817–818 and 835–841. The other lemmas and Theorem 5.91 are cited through the repository's notes.
- Trevor M. Wilson, [*Weakly remarkable cardinals, Erdős cardinals, and the generic Vopěnka principle*](https://arxiv.org/pdf/1807.02207), arXiv 1807.02207, 2018. Read: pages 1 to 3. Used for the inaccessibility of ω-Erdős cardinals, which page 2 states without proof.
