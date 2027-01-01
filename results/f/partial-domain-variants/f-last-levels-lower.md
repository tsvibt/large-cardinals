# A lower bound for F that does not need the last levels below the third mark

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from [Between P and F](README.md), [the two-copies lower bound for F as one proof in PA](../full-domain-triples/two-copies-uniform-proof.md) and [the lemma on finite subtleties](../full-domain-triples/f-finite-subtleties-lemma.md). Not peer reviewed. Revised the same day by another instance of the same model after two reports: see [Changes after review](#9-changes-after-review).

Status: **checked by a second reader**, for every numbered statement below, assuming §§1 to 11 of the two-copies note, which is itself checked by a second reader of the same model. Corollary 6 also assumes the note on finite subtleties and the standard translation of ZFC proofs into ZF proofs. A third reader read the whole present text and says "holds as written". Two readers of the first text said "holds with repairs named": Corollary 5(d) was false as first written and has been corrected (§9). All readers are the same model as the writer, so they are not independent. V_r ⇒ F is **open**.
Report: [summary](../../../reviews/f-last-levels-lower/summary.md), [report a](../../../reviews/f-last-levels-lower/review-a.md), [report b](../../../reviews/f-last-levels-lower/review-b.md), [report c, on the present text](../../../reviews/f-last-levels-lower/review-c.md). A later attempt to break the claim, which did not succeed: [report d](../../../reviews/f-last-levels-lower/review-d.md).

Depends on:

- [Between P and F](README.md), called **B** below: the facts (A1), (A2) and (A4) of its §2. Checked by a second reader.
- [The two-copies note](../full-domain-triples/two-copies-uniform-proof.md), called **U**: §§1 to 11, except for 2.2 and 2.3, which are replaced here. Checked by a second reader. U names its own sources. I did not open them.
- [The lemma on finite subtleties](../full-domain-triples/f-finite-subtleties-lemma.md), called **Θ-note**: only for Corollary 6. Checked by a second reader, assuming the standard translation of ZFC proofs into ZF proofs.

All these readers, and the three readers of this note, are the same model as the writers and as the writer of this note. An error in U would be an error here.

Computation: [f-last-levels-lower.py](f-last-levels-lower.py), plain Python 3, about one second. §8 says what it printed. No proof rests on it.

## 1. The answer

V_r is F with the last r levels below the third mark exempt: for all marks a < b < c < d some row x: a → b → c has x(i) < d for every level i < c − r. It was known that V_r lies between F and the two-test form S₁ ([B, Theorem 4](README.md#6-counting-down-from-c)). So it was known that no primitive recursive function bounds the tables. Beyond that, B had for V_r only the bounds of S₁, which rest on drafts.

**Result.** The proof in U that PA + F proves Σ⁰₁ reflection for ZF uses the rules of F in one lemma only, U 2.2. That lemma can be proved without the exempt levels, if the marks are first thinned. So:

- PA + V_r proves the single sentence "every Σ⁰₁ sentence that ZF proves is true". In particular it proves that ZF is consistent. This holds for every fixed r, and also when r grows with the number k of marks, for example like 2^⌊k/2⌋.
- If ZFC is consistent, ZFC does not prove V_r. So there is no construction of tables for V_r, for all k, whose success ZFC proves.
- The same holds for a weaker statement S\*, which tests only rows that start at the **first** mark, and only at two inputs (§2). It also holds when the last (b − a)/2 levels below c are exempt in place of the last r.

This does not show V_r ⇒ F. It says that the exemption does not lower the bounds of U and of the Θ-note.

## 2. Definitions

Tables, ordinary levels, marks, x(i) and x: a → b → c are as in [B §2](README.md#2-definitions). **Rule 1** says that every marked triple a < b < c has a row x: a → b → c. Let k ≥ 1.

**S\*(k).** There is a table with k marks that satisfies rule 1 and the following. Let a be the first mark. For all marks b < c < d above a some row x: a → b → c has

$$x(t)<d\ \text{ for every mark } t<c,\qquad x(x(p))<d\ \text{ for every mark } p<b. \tag{1}$$

**E_n(k)**, for n ≥ 1. There is a table with k marks that satisfies rule 1 and the following. Let a be the first mark. For all marks b < c < d above a some row x: a → b → c has x(i) < d for every level i < c with c − i ≥ (1 − 2^(−n))(b − a).

So in E_1 the levels at distance less than (b − a)/2 below c are exempt. For k ≤ 3 there is no b < c < d above a, and only rule 1 is asked.

Recall from B:

- (A1) x fixes the levels below its own level δ(x), strictly raises each ordinary level from δ(x) on, and is strictly increasing until it reaches ∞.
- (A2) (x∗y)(x(i)) = x(y(i)).
- (A4) c − b ≥ b − a for every marked triple a < b < c. More generally, if p < q and x(q) is ordinary, then x(q) − x(p) ≥ q − p.

S₁ is (1) for every first entry a, with one row for all d. Clearly S₁(k) ⇒ S\*(k), and S\*(k) ⇒ S\*(k') for k' ≤ k, by keeping the first k' marks. Each of these statements has the form "for every k there is a w that passes a primitive recursive test", once k is quantified. For V_r this needs r to be a number or a primitive recursive function of k.

## 3. The exempt levels are not needed for S\*

**Proposition 1.** PA proves the following.

(a) V_r(k + m) ⇒ S\*(k), if m ≥ 1 and 2^(m−1) ≥ r + 1. For r = 1 this is V_1(k + 2) ⇒ S\*(k).

(b) E_n(n(k − 1) + 1) ⇒ S\*(k). In particular E_1(k) ⇒ S\*(k), with the same table and the same marks.

*Proof.* (a) Let m_0 < m_1 < … be the marks. By (A4) for m_0 < m_j < m_{j+1} we have m_{j+1} − m_0 ≥ 2(m_j − m_0). So m_j − m_0 ≥ 2^(j−1), and m_{j+1} − m_j ≥ 2^(j−1), for j ≥ 1. Drop the first m marks. Any two of the other k marks are at least 2^(m−1) ≥ r + 1 apart. Let a be the first kept mark, let b < c < d be kept, and let x: a → b → c be the row of V_r.

- If t < c is kept, then t < c − r. So x(t) < d.
- If p < b is kept, then c − x(p) = x(b) − x(p) ≥ b − p ≥ r + 1. So x(p) < c − r, and x(x(p)) < d.

(b) Keep the marks with numbers 0, n, 2n, …, n(k − 1). The first mark a is kept. Put η = (1 − 2^(−n))(b − a). Let b < c < d be kept marks above a, and let x: a → b → c be the row of E_n.

- Let t < c be kept. If t = a or t = b, then x(t) is b or c. If b < t < c, then a < t < c is a marked triple, and c − t ≥ t − a > b − a > η. So x(t) < d. If a < t < b, then x(t) < x(b) = c.
- Let p < b be kept. If p = a, then x(x(p)) = c. If a < p < b, there are old marks p = q_0 < q_1 < … < q_n ≤ b. By (A4) for a < q_j < q_{j+1}, q_{j+1} − a ≥ 2(q_j − a). So b − a ≥ 2^n(p − a), and b − p ≥ η. Hence c − x(p) = x(b) − x(p) ≥ b − p ≥ η. Also x(p) < c. So x(x(p)) < d by the test of E_n at the level x(p). ∎

In both parts x(p) need not be a mark. This is the only unmarked level at which a test is used.

## 4. The lemma of U that uses the rules

Here are all the places in U §§1 to 11 where a rule of F is used, and what the exemption does to each.

| place in U | what is used of F | with the last r levels exempt |
|---|---|---|
| 2.2, the rows Z_i and Y_i | rule 1 | unchanged |
| 2.2, A(t) < d | rule 2 at the mark t < c | survives if c − t > r |
| 2.2, A(A(S_i)) < d | rule 2 at the level A(S_i) < c | survives if b − S_i > r |
| 2.2, last clause: P(P(x)) < N₁ for every x < b | rule 2 at A(x), x any level below b | lost for the last levels x below b, where A(x) may be exempt |
| 2.3, the frame | 2.2, its last clause only for x ≤ w, where w is the last mark used before b | survives if b − w > r |
| 9.7 and 11.1 | 2.3 only | survive |

Sections 3 to 10 of U speak of a given frame in a given table. They mention neither rule.

The notation in the next two statements is that of U §§1 and 2: levels below the top are numbered, s is the top, words are compositions of left multiplications, J▷K is the transported word, and Fix(J,a) says that J fixes every level below a. Then (J▷K)J = JK, and Fix(K,a) implies Fix(J▷K,J(a)) (U 1.2).

**Lemma 2 (fresh edge, from S\*).** Let a table satisfy S\* with its marks. Let S = (S_0 < … < S_H), H ≥ 1, be a column of marks, S_0 being the first mark. Let w ≥ S_H be a mark with 2H + 4 marks above it, and call the first 2H + 4 of these

$$b<t<c<d<M_H<N_H<M_{H-1}<N_{H-1}<\dots<M_1<N_1 .$$

Then there is an action P with S → P(S), P(S_0) = b, Fix(P,S_0), and P(x) ≤ P(P(x)) < N_1 for every level x ≤ w.

*Proof.* By S\* take A: S_0 → b → c with A(t) < d and A(A(w)) < d. Here t < c and w < b are marks. By rule 1 take, for 1 ≤ i ≤ H, Z_i: S_i → b → t and Y_i: c → M_i → N_i. Since A is increasing,

$$A(A(x))\le A(A(w))<d\quad\text{for every level }x\le w,\tag{2}$$

and A(x) < A(b) = c for these x.

*The row R_i.* Let R_i be the row of Y_i∗(A∗Z_i), for 1 ≤ i ≤ H. The label A∗Z_i has level A(S_i), and b = A(S_0) < A(S_i) < c. By (A2) it sends A(S_i) to A(Z_i(S_i)) = A(b) = c, and c = A(b) to A(Z_i(b)) = A(t) < d. The row Y_i fixes every level below c. So R_i has level A(S_i), and

$$R_i(A(S_i))=Y_i(c)=M_i,\qquad R_i(M_i)=R_i(Y_i(c))=Y_i(A(t))<Y_i(M_i)=N_i .$$

The strict step uses A(t) < d < M_i and that N_i is ordinary.

*Products.* Put D_0 = identity, D_i = R_1⋯R_i (R_i acts first), T_i = D_i(A(S_i)) and P_i = D_i▷A. If y ≤ M_i, then R_i(y) < N_i < M_{i−1}, and so on. So D_i(y) < N_1 for i ≥ 1 and y ≤ M_i. In particular D_i(M_{i+1}) is ordinary for 0 ≤ i < H. The row R_j fixes every level below A(S_j). So it fixes S, b, every level x ≤ w, and A(S_i) for i < j.

Since D_i fixes S_0, Fix(P_i,S_0). For j ≤ i,

$$P_i(S_j)=P_i(D_i(S_j))=D_i(A(S_j))=D_j(A(S_j))=T_j,$$

because R_{j+1}, …, R_i fix A(S_j). For i < H, by (2) with x = S_i ≤ w,

$$P_i(T_i)=D_i(A(A(S_i)))<D_i(M_{i+1})=D_i(R_{i+1}(A(S_{i+1})))=T_{i+1}.$$

The strict step uses A(A(S_i)) < d < M_{i+1}. So for r = 1, …, H the action P_{r−1} is a witness at position r for (S,T). Also T_i ≤ P_i(T_i) < T_{i+1}, so T is strictly increasing. T_0 = A(S_0) = b > S_H, and T_H < N_1, as A(S_H) < c < M_H. So S → T is an edge.

*The last clause.* Let P = P_H. Then P(S) = T. Let x ≤ w. Then D_H(x) = x. So P(x) = P(D_H(x)) = D_H(A(x)) and P(P(x)) = P(D_H(A(x))) = D_H(A(A(x))). By (2) the argument is below d < M_H, so P(P(x)) < N_1. And P(x) ≤ P(P(x)), since every word sends each level to at least itself. ∎

**Lemma 3 (frames from S\*).** Let H ≥ 6 and k = H + 1 + (ℓ + 3)(2H + 4). Every table that satisfies S\*(k) with its marks carries a frame of height H and length ℓ in the sense of U §2.

*Proof.* This is the proof of U 2.3 with Lemma 2 in place of U 2.2. I go through it, since the last clause is now weaker. Let B be the first H + 1 marks. Lemma 2 is always used with S = B, so S_0 is the first mark. Each use takes for w the last mark used so far (at first w = B_H) and takes the next 2H + 4 marks. All levels that have been made before are at most w, as follows by induction from the bounds "< N_1".

*The chain.* By induction on q the first q blocks give a chain B → V¹ → ⋯ → V^q of columns with all entries at most the last mark used. For the step take P from Lemma 2. By U 2.1(a), P sends the chain to P(B) → P(V¹) → ⋯ → P(V^q). All its entries are below N_1, because all old entries are at most w. Put the edge B → P(B) in front.

*The two copies.* Take such a chain B → U⁰ → ⋯ → U^ℓ, from ℓ + 1 blocks, and the action P of the next block. Put O = P(B) and T^i = P(P(U^i)). By Lemma 2 all entries of P(P(B)) and of T^i are below N_1, since the entries of B and U^i are at most w. P sends B → U⁰ to O → P(U⁰). With B → O this gives B → P(U⁰) (U 2.1(b)). P sends this edge to O → T⁰. P∘P sends B → U⁰ to P(O) → T⁰, and the chain of the U^i to T⁰ → ⋯ → T^ℓ. Let 𝔠 have p = B_0 and A_i = B_i for i ≤ 5. The witness at position 6 of B → O makes it eligible at O. And 𝔠 < P(𝔠), since B_5 < b = P(B_0). Fix(P,B_0) holds.

*The last block.* Let L be the action of one more block. All levels above, including P(O), are at most the new w. So L keeps them below the new N_1. Apply L to all of this, with L▷P in place of P. Edges, equations and fixing are kept by U 1.2 and 2.1. Now the coordinate p = L(B_0) is the new b, which is above B_H. So L▷P and the transported witness for eligibility fix every level through B_H, as U asks. All columns are available, because B → L(B) → L(O), L(O) → L(T⁰), and so on.

This used (ℓ + 1) + 1 + 1 blocks. ∎

## 5. The lower bound

Let g be the primitive recursive function of U (11.1). For a ZF proof p of a Σ⁰₁ sentence s, g(p) is the number of marks that U needs. Write s as "there is y with θ(y)", θ bounded, as in U §11.

**Theorem 4.** PA proves, as one sentence: if p codes a ZF proof of a Σ⁰₁ sentence s, and w is a table that satisfies S\*(g(p)), then s is true, and θ(y) holds for some y below the number of ordinary levels of w.

*Proof.* U proves this for tables of F. Its Theorem 9.7 takes a table for F(k) with k = H + 1 + (m + 3)(2H + 4), takes from U 2.3 a frame of height H and length m in it, and then argues about this frame and the words of this table. By Lemma 3 a table for S\*(k) carries such a frame for the same k. Nothing after that mentions marks, F or its rules: U §3 uses available columns and arbitrary words, U §§4 to 8 use frames, and U §9 uses these sections. U §10 is about proofs. U 11.1 is 9.7 with U 10.4. ∎

**Corollary 5.** Let r be a number, or a function of the number of marks that is defined by an arithmetic formula and that PA proves total.

(a) PA proves: if p codes a ZF proof of a Σ⁰₁ sentence s, m ≥ 1, 2^(m−1) ≥ r + 1 (with the value of r at g(p) + m), and V_r(g(p) + m) has a witness, then s is true. For r = 1 one can take V_1(g(p) + 2). If E_n(n(g(p) − 1) + 1) has a witness for some n ≥ 1, then s is true as well.

(b) PA + V_r proves uniform Σ⁰₁ reflection for ZF, and so Con(ZF), if r is fixed. The same holds for a function r = r(k) such that PA proves: for every j there is a k with k ≥ j + m and 2^(m−1) ≥ r(k) + 1 for some m ≥ 1. An example is r(k) = 2^⌊k/2⌋. The same holds for PA + S\*, for PA + S, where S is the two-test form of F in the [two-tests note](../two-tests/README.md#1-two-evaluations) and not the game S of another page, and for PA + E_n with n ≥ 1.

(c) If ZFC is consistent, ZFC proves none of the statements in (b).

(d) Suppose V_r is true, r fixed. Let f_r(k) be the least number of ordinary levels of a table for V_r(k). Then no computable function that ZF proves total bounds f_r. Here a computable function is given by a program, and "ZF proves it total" means that ZF proves that this program halts on every input.

*Proof.* (a) is Proposition 1 with Theorem 4. (If p is not such a proof there is nothing to show. Otherwise g(p) ≥ 1.)

(b) follows from (a). For the function r(k), take j = g(p) and then k and m. S\*(k − m) follows as in Proposition 1(a) from V_{r(k)}(k), and k − m ≥ g(p). In the example take m = ⌊k/2⌋ + 2 and k ≥ 2j + 4. For S, which asks for each six marks a < p < b < t < c < d for a row x: a → b → c with x(x(p)) < d and x(t) < d, we have S(2k) ⇒ S\*(k), as in the source. Keep every other mark, starting with the first. For kept a < b < c with c not the last kept mark, apply S with the old marks just before b, just before c and just after c as p, t and d. Since x is increasing, this row passes all tests of (1) at kept marks. For the last kept c the same row serves rule 1. Con(ZF) follows from reflection for the sentence 0 = 1.

(c) If ZFC proves such a statement, then ZFC proves Con(ZF) by (b). PA proves Con(ZF) → Con(ZFC), by the constructible sets. So ZFC proves Con(ZFC), and ZFC is inconsistent by Gödel's theorem.

(d) Let h be a computable function that ZF proves total. Then "h(x) is defined" says that a program halts on x. This is a Σ⁰₁ sentence, so (a) applies to it. From x one computes, primitive recursively, a ZF proof p_x of it. As in U 11.3, with the value coded in the witness, (a) gives h(x) ≤ f_r(q(x)) for the primitive recursive function q(x) = g(p_x) + m. Suppose f_r ≤ u, where u is computable and ZF proves u total. Let q_0, q_1, … be a computable list of the primitive recursive functions of one variable, provably total as a function of two variables. Put h(x) = 1 + max{u(q_i(j)) : i, j ≤ x}. Then h is computable, and ZF proves that h is total. By what was just shown there is an i with h(x) ≤ f_r(q_i(x)) for all x. At x = i this gives h(i) ≤ u(q_i(i)) < h(i). Contradiction. ∎

The word "computable" in (d) cannot be dropped. Let u(k) be f_r(k) if V_r(k) has a witness, and 0 otherwise. This u is defined by an arithmetic formula, and ZF proves that it has a value at every k. If V_r is true, then u = f_r, so u bounds f_r. Here "u(k) is defined" is not given as a Σ⁰₁ sentence, so the proof does not apply.

**Corollary 6 (larger cardinals).** Let T_∞ be ZFC with a proper class of cardinals that are each m-subtle for every positive m, as in §6 of the Θ-note. Corollary 5(a) and the part of (b) on reflection hold with T_∞ in place of ZF and the function g_∞ of the Θ-note in place of g. The same holds for ZFC, with the function g_C of Corollary 6.4 there in place of g. It also holds for ZFC with a proper class of Mahlo cardinals: T_∞ proves this theory (Corollary 6.5 there), so a proof in it is first turned, primitive recursively, into a proof in T_∞, and then g_∞ is applied. All of this assumes the standard translation of ZFC proofs into ZF proofs, as it does there.

*Proof.* Theorem 6.1 there is proved for tables of F(k), with k = H + 1 + (m + 3)(2H + 4) for other H and m, and uses the table only through U 2.3. Its §§1 to 5 work in a given frame. They use U 1.1 to 2.1 and U §§3 to 10, and neither rule of F. So Lemma 3 gives its Theorem 6.1 for S\*(k), and its Corollaries 6.3 to 6.5 follow from that. Then use Proposition 1. ∎

## 6. What is left when only marks are tested

If a fixed fraction of c − b is exempt in place of b − a, then B, Theorem 3(b) gives the tests at the marks t, but not the test at x(p). What can go wrong is one definite pattern.

Let **M\*** be S\* without the second half of (1).

**Proposition 7.** PA proves: for every k there is a K such that from every table for M\*(K), with first mark a and a row x_{bc}: a → b → c chosen for all marks b < c above a, one can keep a and k − 1 other marks such that either the kept marks satisfy S\*(k), or

$$x_{bc}(p)>q\quad\text{for all kept marks } a<p<b<q<c. \tag{3}$$

Here x_{bc} is a row that M\* gives for b, c and the next mark after c. If c is the last mark, it is any row given by rule 1.

*Proof.* Let c⁺ be the next mark after c. Then x_{bc}(t) < c⁺ ≤ d for all marks t < c and all marks d > c. So x_{bc} serves every later d. Color the marked quadruples p < b < q < c above a by whether x_{bc}(p) is below, equal to or above q. By the finite Ramsey theorem, for K large there is a homogeneous set X of 2k + 5 marks above a. The color "equal" is impossible, since p, b, c can be fixed while q takes two values.

If the color is "above", keep a and k − 1 elements of X. This is (3).

If the color is "below", keep a and the first k − 1 of every other element of X. Let b < c < d and p < b be kept. If p = a, then x_{bc}(x_{bc}(p)) = c < d. If p > a, there is q in X with b < q < c. So x_{bc}(p) < q < c, and q is an old mark. Hence x_{bc}(x_{bc}(p)) < x_{bc}(q) < c⁺ ≤ d. With the tests at marks this is (1). Rule 1 holds for the kept marks. ∎

In case (3) one test that Lemma 2 needs is missing: x(x(p)) < d at marks p with a < p < b. The proof uses it twice. The first use is A(A(S_i)) < d, in the strict step P_i(T_i) < T_{i+1}. The second is A(A(w)) < d, in the last clause, which Lemma 3 needs for P∘P. In both places A(S_i) or A(w) lies above every kept mark between b and c, and nothing known here controls A from there on.

## 7. What is not shown

- V_r ⇒ F, or that it fails. F and V_r now have a common lower bound, and it is the one of U and the Θ-note. The stronger paper lower bounds for F on [its page](../../../principles/f.md), for example from an extendible cardinal, are drafts. I did not go through them, and claim none of them for V_r. I did not look at the Lean proofs either.
- That S\*, V_r or E_n is true. Each follows from F, and F is open.
- Anything when all b − a levels below c are exempt, or a fixed fraction of c − b. In the second case what remains is M\*. **Smallest open sub-question:** does PA + M\* prove Con(ZF)? By Proposition 7 one may assume (3). It is known that M, the form of M\* for every first mark a, has no primitive recursive bound ([B, Theorem 3](README.md#5-a-fraction-of-the-interval-beyond-primitive-recursion)).
- That S\* is weaker than S₁ or F.
- No table is exhibited that satisfies the hypotheses of Lemma 2. The smallest case, H = 1, asks for eight marks.
- No search for earlier published work was made for this note, and no Lean file was written.

**Steps to read most carefully.** (1) The claim in §4 and in the proof of Theorem 4 that U uses the rules of F in 2.2 alone. I read U §§1 to 11 for this. (2) In Lemma 3, that every level to which P∘P is applied is at most w. (3) In Proposition 1(b), the test at the unmarked level x(p). (4) In Corollary 6, the same claim as in (1) for §§1 to 6 of the Θ-note.

## 8. What the script checked

Part 1 tests the inequalities of Proposition 1(b), for n = 1, on all rows of triples of ordinary levels in the classical tables with 2^4 to 2^12 elements: 2(c − x(p)) ≥ b − a whenever some row is a → p → b, and c − t > b − a whenever some row is a → t → c. Part 2 looks for two of the rows that Lemma 2 needs: A: S_0 → b → c and Z: S_1 → b → t with S_0 < S_1 < b < t < c and A(t) ordinary.

```
size 2^4: 2 triple rows; part 1: 0 inputs p, 0 inputs t, 0 failures; part 2: 0 pairs A, Z, 0 with A(t) ordinary
size 2^5: 7 triple rows; part 1: 1 inputs p, 1 inputs t, 0 failures; part 2: 0 pairs A, Z, 0 with A(t) ordinary
size 2^6: 13 triple rows; part 1: 3 inputs p, 2 inputs t, 0 failures; part 2: 1 pairs A, Z, 0 with A(t) ordinary
size 2^7: 22 triple rows; part 1: 6 inputs p, 3 inputs t, 0 failures; part 2: 7 pairs A, Z, 0 with A(t) ordinary
size 2^8: 32 triple rows; part 1: 10 inputs p, 4 inputs t, 0 failures; part 2: 22 pairs A, Z, 0 with A(t) ordinary
size 2^9: 51 triple rows; part 1: 18 inputs p, 8 inputs t, 0 failures; part 2: 59 pairs A, Z, 0 with A(t) ordinary
size 2^10: 73 triple rows; part 1: 30 inputs p, 13 inputs t, 0 failures; part 2: 128 pairs A, Z, 0 with A(t) ordinary
size 2^11: 102 triple rows; part 1: 48 inputs p, 19 inputs t, 0 failures; part 2: 246 pairs A, Z, 0 with A(t) ordinary
size 2^12: 135 triple rows; part 1: 72 inputs p, 26 inputs t, 0 failures; part 2: 430 pairs A, Z, 0 with A(t) ordinary
```

So these tables contain no example for Lemma 2, and the lemma is **not** tested by computation. Rows with the same action on levels are counted once. From 32 elements on the full classical table is not a table in the sense of B §2, because the label 1 breaks the order condition (B §11). So these runs test the inequalities on rows, and not on tables that satisfy the hypotheses of this note.

## 9. Changes after review

Written on 2027-01-01 by another instance (Claude, claude-opus-5-6), which made these changes. The number of the finding is in brackets, with the letter of the report.

1. **Corollary 5(d)** (a1, b1). The first text said "no function that ZF proves total". **That is false, and it is withdrawn.** Both readers gave the same counterexample, which now stands after the proof. The proof needs "h(x) is defined" to be a Σ⁰₁ sentence, so it covers computable functions only. The statement and the proof now say "computable". Nothing else in this note depends on 5(d).
2. **The end of §6** (a2). The text said that the proof of Lemma 2 breaks at one place. One test is missing, but it is used at two places. Both are now named. Proposition 7 is unchanged.
3. **Corollary 6** (b2). It did not say which function takes the place of g for ZFC and for Mahlo cardinals. It does now.
4. **Found while making the repairs, not by a reader.** §8 did not say that the larger classical tables fail the order condition of B §2. It does now. I took this from B §11 and did not compute it again.

Proposition 1, Lemmas 2 and 3, Theorem 4, Corollary 5(a) to (c) and Proposition 7 were not changed.
