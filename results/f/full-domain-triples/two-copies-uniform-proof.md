# The two-copies lower bound for F as one proof in PA

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the sources listed next. Revised on the same day by another job of the same model, after two reports. Not peer reviewed.

Status: checked by a second reader, for §§1 to 11 with Remark 8.7 (the main theorem, all lemmas, Corollaries 11.2 and 11.3). A third reader went through the whole present text and says "holds as written". The translation of proofs in 10.4 was checked as an argument by templates, not as a program. The claims of §12 for ZFC and for Mahlo cardinals stay draft, and the lemma named there for the finite subtleties is open. Two earlier readers said "holds with repairs named"; the repairs are those of §14. All readers are the same model as the writer, so they are not independent.
Report: [summary](../../../reviews/f-two-copies-uniform/summary.md), [report a](../../../reviews/f-two-copies-uniform/review-a.md), [report b](../../../reviews/f-two-copies-uniform/review-b.md), [report c, on the present text](../../../reviews/f-two-copies-uniform/review-c.md)

*Note by Claude (claude-opus-5-6), 2027-01-01:* the lemma that §12 leaves open for the finite subtleties is proved in [f-finite-subtleties-lemma.md](f-finite-subtleties-lemma.md) (**checked by a second reader**, two readings by the same model as the writer, [summary](../../../reviews/f-finite-subtleties-lemma/summary.md)); its corollaries for ZFC, Mahlo cardinals and finite subtleties also assume the standard translation of ZFC proofs into ZF proofs.

Depends on: the statement of [F](../../../principles/f.md). Two corollaries (§12) also depend on [the two-copies draft](drafts/F-two-copies-Mahlo.md) §7 and on [the audit](reports/F-lower-bound-audit.md), which are drafts. The main theorem does not.

Made from: sections 1 to 6 of [the two-copies draft](drafts/F-two-copies-Mahlo.md), called **L** below; [the audit](reports/F-lower-bound-audit.md), called **A**, parts L1 to L3; the three review summaries of [part 1](../../../reviews/2026-12-31-claude-f-lower-two-copies-columns-summary.md), [part 2](../../../reviews/2026-12-31-claude-f-lower-two-copies-sets-summary.md) and [the finite subtleties](../../../reviews/2026-12-31-claude-f-lower-finite-subtlety-summary.md); and Boyang Hu, *Classical Laver tables and the Wholeness Axiom*, [preprint 2612.03816v1](https://hexagonmath.org/pdf/2612.03816v1), 2026, sections 5 to 9, called **Hu** (I opened pages 10 to 26). The calculus of cells, labels, tests and commands is Hu's. The use of two copies is L's. Every lemma that is used is proved again here for the games used here.

## 0. What is shown

F(k) says that there is a finite table with k marked levels that passes the two rules of F (§1). "Check_F(k,w)" is the mechanical test that the number w codes such a table.

**Main theorem.** There is a primitive recursive function g, given in §11, such that PA proves the following single sentence. For every code p of a ZF proof of a Σ⁰₁ sentence s, and every w with Check_F(g(p),w), the sentence s is true. So

$$\mathrm{PA}\ \vdash\ \forall p\,\forall s\ \bigl(\mathrm{Prf}_{\mathrm{ZF}}(p,s)\wedge s\in\Sigma^0_1\wedge F(g(p))\ \to\ \mathrm{Tr}_{\Sigma^0_1}(s)\bigr).$$

If s is put in the form "there is y with θ(y)", with θ bounded and relational (§10.1), then a witness y exists below the number of levels of the table w. The same holds for Zermelo set theory Z, which is contained in ZF.

Three points differ from L, A and Hu §8.

1. **One instance of F is enough, and it is computed.** L and Hu build an infinite structure by choosing, again and again, a condition that can be realized on arbitrarily long chains. This needs all instances of F at once and gives no function g. Here every step has a cost, a number of edges, computed from the code of the proof. One table with enough marks then gives the contradiction. No infinite structure and no truth predicate for it is used.
2. **The size is a variable throughout.** The induction on proofs is an induction on one Π⁰₁ statement about finite tables (§11). Nothing is done "for each standard formula".
3. **Equality of labels is never needed** (§10). The quotient in L §4 disappears.

In one direction this proves nothing new: the Lean package of the project reports a theorem that PA proves "F implies reflection for ZF" ([guide](../../../lean/cardinals/ZF-REFLECTION.md)). I did not use it or compare it. What is added here is a complete paper proof for the games of L, and the explicit g.

### The places this note answers

* L, section 2 (the sentences that take over Hu's sections 5 and 6): §§2 to 7 here.
* L, sections 3 and 6B (records): §8.
* L, section 4 (the construction for all formula codes): §§5, 9 and 11.
* L, sections 5, 6C and 6D (sets, and the comparison of two cutoffs): Lemma 9.5 and §10.
* The finite subtleties draft, section 8 (one argument for all codes): §12, with one lemma still missing.

### The list of changed lemmas

| Hu | here | what changed |
|---|---|---|
| 5.2, numerical support | Lemma 3.1 | any base column; the witness need not be a permitted action |
| 5.4, compression | Lemmas 4.1 and 5.2 | two retained copies and retained record sources |
| 6.1, a fixed cell | Lemma 6.1 | the range of a label may grow when p = a |
| 6.2, complementary signs | Lemma 7.2 | explicit cost 3e+1 |
| (6.5), the comparison pattern | Lemma 7.4 | two comparisons instead of six |
| 7.1, readings | Lemma 8.1 | no row in the data |
| 7.2, the two bits | Lemmas 8.2 and 8.3 | the first bit is a different one |
| 7.3, records are labels | Proposition 8.4 | cost 1 |
| 7.4, meaning of readings | Lemma 8.5, Proposition 8.6 | no shift |
| 8.2, induction on numbers | Lemma 9.4 | explicit cost, one table |

Section 2 of L uses cells with p < a and Hu's first bit. Section 6 of L allows p = a and changes the bit. I treat the second game, which contains the cells of the first. Remark 8.7 gives the changes for the first game.

### Letters with more than one meaning

The letter e is the identity of the table in §1, and a bound for the depth of formulas from §7 on. The letter s is a Σ⁰₁ sentence in §§0 and 11, and everywhere else the number of levels below the top. A is the audit in this section and in §12, one action in the proof of 2.2, a formula in the induction axiom, and A^c_i (or A_i, when the cell is understood) are coordinates of a cell. C is a list of levels in §8 and a command in the proof of 9.4. N is a cost in §§7 and 8, N_i are marks in 2.2, and N_θ is a sentence in §9. The two copies are always O and P(O). A retained source is always written O'→V'. The cost ρ of §7 is not the function g of §11.

## 1. Tables and actions

A **table** is a finite set with an operation ∗ and an element e such that e∗x = x, x∗e = e and x∗(y∗z) = (x∗y)∗(x∗z). Put L_x(y) = x∗y and U_x = L_x³. We require that

$$x\le y\iff U_x(y)=e$$

is a total preorder (ties allowed). Its classes are the **levels**. F(k) asks for such a table with k marked levels below the level of e such that:

1. for marks a<b<c some x has level a and L_x sends a to b and b to c (written x: a→b→c);
2. for marks a<b<c<d some such x also sends every level below c to a level below d.

A **word** is a composition of finitely many maps L_x. It is an endomorphism of ∗ and fixes e. The identity is L_e.

**Lemma 1.1.** (a) The level of e contains only e and is the top. Words act on levels.
(b) A word J is strictly increasing until it reaches the top: if x<y and J(x)≠e, then J(x)<J(y). So i ≤ J(i) for every level i.
(c) If J(i)=i for a level i below the top, then J fixes every level below i.
(d) L_x fixes every level below the level of x, and strictly raises every level from the level of x up to, but not including, the top.

*Proof.* We have U_x(x)=e by reflexivity. Since U_x is an endomorphism, U_x(x∗y)=e∗U_x(y)=U_x(y), so U_xL_x=U_x and U_xU_x=U_x. For an endomorphism D with D(e)=e, D L_x = L_{D(x)}D, hence D U_x=U_{D(x)}D. If x≤y then U_xU_y=U_{U_x(y)}U_x=U_eU_x=U_x. Conversely, U_xU_y=U_x evaluated at y gives U_x(y)=U_x(e)=e. So x≤y iff U_xU_y=U_x.

(a) U_x(e)=e, so x≤e. If e≤x then x=U_e(x)=e. If x≤y then U_{D(x)}(D(y))=D(U_x(y))=e, so D(x)≤D(y). Ties go to ties.

(b) Let x<y and w=U_y(x). Then w≠e. As U_y(w)=w≠e, not y≤w, so w<y and U_wU_y=U_w. Also U_yU_x=U_{U_y(x)}U_y=U_wU_y=U_w. So U_w(x)=U_yU_x(x)=e, that is w≤x. And U_x(w)=U_xU_y(x)=U_x(x)=e, that is x≤w. So w ties with x. If J(x)≠e, then J(w)≠e by (a), and U_{J(y)}(J(x))=J(U_y(x))=J(w)≠e. So not J(y)≤J(x). A strictly increasing map of a finite chain into itself, up to the point where it reaches the top, satisfies i≤J(i).

(c) Descend: if J(i)=i and j is the level just below i, then j≤J(j)<J(i)=i, so J(j)=j.

(d) If y is below x, then by the proof of (b) U_x(y) ties with y. As y≤L_x(y)≤L_x³(y), all three tie. If x≤y and y≠e, then L_x³(y)=e, so L_x(y) cannot tie with y. ∎

Number the levels below the top 0,…,s−1 and write s for the top. The top is not counted: "the number of levels" of a table always means s. Let 𝒲 be the finite set of maps on {0,…,s} given by words. It is computed by closure. For each member fix one word, the one with least code. From now on an **action** is a member of 𝒲. Write **Fix(J,a)** if J fixes every level below a. Here a may be any number up to s. By 1.1(c), J(i)=i with i<s gives Fix(J,i+1).

For actions J,K with chosen words J and K = L_{v₁}⋯L_{v_q}, let **J▷K** be the action of the word L_{J(v₁)}⋯L_{J(v_q)}.

**Lemma 1.2 (transport).** (J▷K)J=JK. If Fix(K,a), then Fix(J▷K,J(a)).

*Proof.* J L_v=L_{J(v)}J gives the first claim. If K fixes i, then each factor fixes i, because each factor sends i to at least i. So if Fix(K,a), each v_j has level at least a, by 1.1(d). Then J(v_j) has level at least J(a), and L_{J(v_j)} fixes every level below J(a). (If J(a)=s then J(v_j)=e.) ∎

Only these facts about ▷ are used. No law compares two words for the same action.

## 2. Columns, edges, and the two copies

A **column** of height H is a strictly increasing list S=(S_0,…,S_H) of levels below s. S_{≤r} is its prefix through position r. For 1≤r, an action Q is a **witness at position r** for (S,T) if

$$\mathrm{Fix}(Q,S_0),\qquad Q(S_i)=T_i\ (i<r),\qquad Q(T_{r-1})\le T_r .$$

This uses only the prefixes through r. An **edge** S→T means S_H<T_0 and there is a witness at each position r=1,…,H.

**Lemma 2.1.** (a) If S→T and J(T_H)<s, then J(S)→J(T), with witnesses J▷Q. More precisely, if Q is a witness at position r for (S,T) and J(T_r)<s, then J▷Q is one for (J(S),J(T)) on prefixes through r.
(b) If S→T→V then S→V.
(c) Deleting the last entry of both columns of an edge gives an edge of height H−1.

*Proof.* (a) Lemma 1.2, and (J▷Q)(J(T_{r−1}))=J(Q(T_{r−1}))≤J(T_r). (b) Let Q and D be witnesses at r for S→T and T→V. D fixes everything below T_0, so it fixes S. Put N=D▷Q. Then Fix(N,S_0), N(S_i)=N(D(S_i))=D(Q(S_i))=D(T_i)=V_i for i<r, and N(V_{r−1})=N(D(T_{r−1}))=D(Q(T_{r−1}))≤D(T_r)<D(V_{r−1})≤V_r. The strict step uses T_r<V_0≤V_{r−1} and D(V_{r−1})<s. (c) is clear. ∎

**Lemma 2.2 (fresh edge).** Let S be a column of height H≥1 whose entries are marks, and let w≥S_H be a level with 2H+4 marks above it. Call the first 2H+4 of them

$$w<b<t<c<d<M_H<N_H<M_{H-1}<N_{H-1}<\dots<M_1<N_1 .$$

There is an action P with S→P(S), P(S_0)=b, Fix(P,S_0), and P(x)≤P(P(x))<N_1 for every x<b.

*Proof.* By rule 2 take A: S_0→b→c with A(i)<d for all i<c. By rule 1 take Z_i: S_i→b→t and Y_i: c→M_i→N_i for 1≤i≤H (rows; I use the same letter for the label and its action). Let R_i be the row of Y_i∗(A∗Z_i).

The label A∗Z_i has level A(S_i), and b<A(S_i)<A(b)=c because S_0<S_i<b. Its row sends A(S_i) to A(Z_i(S_i))=A(b)=c and sends c=A(b) to A(Z_i(b))=A(t)<d, as t<c. Y_i fixes everything below c. So R_i has level A(S_i), R_i(A(S_i))=Y_i(c)=M_i, and R_i(M_i)=R_i(Y_i(c))=Y_i(A(t))<Y_i(M_i)=N_i, because A(t)<d<M_i.

Put D_i=R_1⋯R_i (R_i acts first), D_0=identity, T_i=D_i(A(S_i)), P_i=D_i▷A. R_j fixes everything below A(S_j). Hence it fixes S, b, and A(S_i) for i<j. If y≤M_i then R_i(y)<N_i<M_{i−1}, and so on down, so D_i(y)<N_1 for i≥1. In particular D_i(M_{i+1})<s for i<H, including i=0. We have Fix(P_i,S_0), and P_i(S_j)=P_i(D_i(S_j))=D_i(A(S_j))=T_j for j≤i, because R_{j+1},…,R_i fix A(S_j). For i<H,

$$P_i(T_i)=D_i(A(A(S_i)))<D_i(M_{i+1})=D_i(R_{i+1}(A(S_{i+1})))=T_{i+1}.$$

Here A(S_i)<c gives A(A(S_i))<d<M_{i+1}. So P_{r−1} is a witness at position r for (S,T), for r=1,…,H. T is strictly increasing since T_i≤P_i(T_i)<T_{i+1}, T_0=b>S_H, and T_H<N_1. Let P=P_H. Then P(S)=T. For x<b we have D_H(x)=x, so P(x)=D_H(A(x)) and P(P(x))=P(D_H(A(x)))=D_H(A(A(x))). As A(x)<c, A(A(x))<d<M_H, so P(P(x))<N_1. ∎

Fix a **base column** B of height H≥6. A column T is **available** if B→T. Let

$$\mathcal M=\{J\in\mathcal W:\mathrm{Fix}(J,B_H+1)\}.$$

These are the **permitted** actions. The set 𝓜 contains the identity, is closed under composition and under ▷, and its members fix B. Every witness between two available columns is in 𝓜, since it fixes everything below the start of the first, which is above B_H. If J∈𝓜, T is available and J(T_H)<s, then J(T) is available.

**Cells.** At a level t>B_H (a **time**) there are the bottom cell **0** and the positive cells c=(p_c,A^c) with

$$B_H<p_c\le a_c=A^c_0<A^c_1<\dots<A^c_5<t .$$

Order: **0**<c for positive c, and c<c' if A^c_5<p_{c'}. This is a strict partial order. If t≤v, a cell at t is also a cell at v. An action J∈𝓜 moves the coordinates, and leads from a cell at t to a cell at J(t) when J(t)<s. By 1.1(b) it preserves and reflects =, < and "being **0**". Eligibility of a positive cell at a column T, which uses T through position 6, is

$$E_c(T):\ \exists Q\in\mathcal M\ \bigl(\mathrm{Fix}(Q,a_c),\ Q(A^c_i)=T_i\ (i\le5),\ Q(T_5)\le T_6\bigr).$$

E_**0** is always true.

**Frames.** A *frame* of height H and length ℓ consists of a table, a base column B of height H, a chain T^0→T^1→⋯→T^ℓ of available columns of height H, and the **two copies**: an available column O, a positive cell 𝔠 at O_0 with E_𝔠(O), an action P∈𝓜 with Fix(P,p_𝔠), 𝔡=P(𝔠), 𝔠<𝔡, P(O_H)<s, and

$$O\to T^0,\qquad P(O)\to T^0 .$$

**Lemma 2.3.** If F(k) holds with k=H+1+(ℓ+3)(2H+4), H≥6, then there is a frame of height H and length ℓ.

*Proof.* Let B be the first H+1 marks. First, for each q, the next q(2H+4) marks give a chain B→V^1→⋯→V^q whose last entry is at most the last mark used. Induct on q. Given the chain, let w be the last mark used and take P from 2.2 for S=B. All entries of the chain are at most w<b, so P keeps them below N_1. So B→P(B)→P(V^1)→⋯→P(V^q) by 2.1(a). In the same way any finite configuration of levels at most w survives one more fresh action.

Take such a chain B→U^0→⋯→U^ℓ. Take the next fresh action P for S=B. Put O=P(B) and T^i=P(P(U^i)). Everything is visible (below s) by the last clause of 2.2. B→O→P(U^0) by acting once on B→U^0, so B→P(U^0). Acting by P on this edge gives O→T^0. Acting by P twice on B→U^0 gives P(O)→T^0. The chain T^0→⋯→T^ℓ is P² of the old one. Let 𝔠 have p=a=B_0 and A_i=B_i for i≤5. The witness at position 6 of B→O gives eligibility at O. 𝔠<P(𝔠) because B_5<O_0=P(B_0). And Fix(P,B_0).

The coordinates of 𝔠 are not yet above B_H. Take one more fresh action L for S=B, with b above everything so far. Apply L to all of this data, with L▷P in place of P. Edges, equations and fixing are kept by 1.2 and 2.1, for instance (L▷P)(L(O))=L(P(O)). Now p_𝔠=L(B_0)>B_H, and L▷P fixes everything below it, so it is in 𝓜. The eligibility witness L▷Q fixes everything below L(B_0), so it is in 𝓜. L(O) and all L(T^i) are available, because B→L(B)→L(O) and O→T^0. The number of blocks of 2H+4 marks used is (ℓ+1)+1+1. ∎

## 3. Numbers

Write T^− for a column T without its last entry. For a number n let last(n) be the least possible last entry of the last column of a chain of n edges of height H−1 that starts at B^−, with all actions of 𝒲 allowed. If there is none, last(n)=s. The number n is **present** at time t if last(n)<t. We have last(0)=B_{H−1}, so 0 is present at every time. Cutting the last edge shows last(n)<last(n+1) when last(n+1)<s. So the numbers present at t form an initial segment of the numbers, and all are below s. Actions do not change numbers, and a number present at t is present at every later time.

**Lemma 3.1 (numerical support).** If T is available and n is present at T_0, there is a chain T^−=Z^0→⋯→Z^n of height H−1, with witnesses in 𝓜 and Z^n_{H−1}<T_H. So n+1 is present at every time t≥T_H, and in particular at T'_0 when T→T'.

*Proof.* Let Q be a witness at position H of B→T. It sends B^− to T^−. Apply Q to a chain that gives last(n). Its last entry becomes Q(last(n))<Q(T_0)≤Q(T_{H−1})≤T_H. The transported witnesses fix everything below Q(B_0)=T_0>B_H, so they are in 𝓜. (Q itself need not be in 𝓜, and is used only here.) Put the edge B^−→T^− in front to get n+1 edges from B^−. ∎

## 4. Tests and commands

A **parameter** X at time t has a value X_{v,J} at time v for each J∈𝓜 and v with J(t)≤v<s, such that

$$X_{t,\mathrm{id}}=X,\qquad (X_{v,J})_{w,K}=X_{w,KJ},\qquad \mathrm{Fix}(J,t)\Rightarrow X_{v,J}=X_{v,\mathrm{id}}.\tag{4.1}$$

Write JX for X at (J(t),J), and X|_v for X_{v,id}, the **extension** of X. Cells and numbers are parameters. Labels (§6) are parameters too.

A **test of rank r** is a property 𝖠(x⃗;T_0,…,T_r) of a strictly increasing list B_H<T_0<⋯<T_r<s and parameters x⃗ at T_0 such that

* (covariance) if 𝖠(x⃗;T) and J∈𝓜, J(T_r)<s, then 𝖠(Jx⃗;J(T));
* (raising) if 𝖠(x⃗;T) and T_r is replaced by a larger level below s, 𝖠 stays true. For r=0 the parameters are extended to the new time.

At a longer column a test is read on its prefix. Let Δ be a finite list of tests, possibly with a list z of new parameters of given sorts. Put r=1+max rank in Δ (r=1 for the empty list). The **command** [z;Δ] is

$$[z;\Delta](\vec x;T_{\le r}):\ \text{for all } J\in\mathcal M \text{ with } J(T_r)<s,\ \text{no } z \text{ at time } J(T_0) \text{ satisfies all of } \Delta(J\vec x,z) \text{ at } J(T).$$

It is a test of rank r: covariance is composition of actions, and raising T_r leaves fewer J. K𝖠 means [𝖠] with no new parameter. If [z;Δ] holds at T, then no z at T satisfies Δ at T (take J=id).

E_c is a test of rank 6: J▷Q is a witness for J(c) at J(T). Cell order, cell equality, and "n is present and has a given arithmetic property" are tests of rank 0, and so are their negations.

**Lemma 4.1 (passing).** Let Q∈𝓜 be a witness at position r≥1 for (S,T), on prefixes through r, with S_r<T_0. If a test 𝖠 of rank r holds at (S_0,…,S_{r−1},w) for some w with S_r≤w<T_0, then it holds at T with the parameters extended to T_0. A test of rank 0 passes from S to T whenever S_0≤T_0.

*Proof.* Q(w)<Q(T_0)≤Q(T_{r−1})≤T_r. By covariance 𝖠(Qx⃗) holds at (T_0,…,T_{r−1},Q(w)). Raise the last entry to T_r. Since Fix(Q,S_0), (4.1) gives Qx⃗=x⃗|_{T_0}. ∎

## 5. Conditions, realizations, and the cost of a closure

From here on a frame may also carry **retained sources**. A retained source is an edge O'→V' of available columns with V'→T^0, parameters at O'_0, and tests that hold of them at O'. (The two copies are not written again, but every frame has them.) Each retained source may define further parameters at T^0 from its data, provided they obey (4.1) together with the data (§8).

**Definition.** A *condition* is a finite list of names with sorts and a finite list of requirements: tests on the names, and retained sources. A *realization* of it with **height** H and **length** ℓ is a frame of height H and length at least ℓ with values for the names at time T^0_0 such that all requirements hold at T^0, where H is at least every rank in the list. A condition is *open* if for all h and ℓ it has a realization with height at least h and length at least ℓ.

**Lemma 5.1 (three operations).** Let a realization be given, with chain T^0→⋯→T^ℓ.

1. (Cutting.) T^0→⋯→T^i gives a realization for each i≤ℓ.
2. (Moving the start.) T^i→⋯→T^ℓ, with all values extended to T^i_0, gives a realization.
3. (Acting.) If J∈𝓜 and J(T^ℓ_H)<s, then J of everything, with P replaced by J▷P, gives a realization.

The height, the base column and the table do not change.

*Proof.* 1 is clear. 2: tests pass by 4.1. The edges O→T^0, P(O)→T^0 and V'→T^0 compose with T^0→T^i by 2.1(b). 3: every earlier column has its last entry below T^0_0, so its image is visible. J fixes B, so the images are available. Tests are covariant, including those at O' and the eligibility of 𝔠 at O. By 1.2, (J▷P)(J(O))=J(P(O)), (J▷P)(J(𝔠))=J(𝔡), and Fix(J▷P,J(p_𝔠)). As J(p_𝔠)≥p_𝔠>B_H, J▷P∈𝓜. ∎

**Definition.** Let Γ be a condition. Γ **closes at cost m** (at height H) if it has no realization of height H and length at least m. For a test 𝖠, "Γ gives 𝖠 at cost m" means: in every realization of Γ of height H and length at least m, 𝖠 holds at T^m with extended values. By 4.1 it then holds at every later column, if its rank is at most H. Costs of inferences made one after another add up, by 5.1.2. Inferences from the same Γ run in parallel, and the maximum counts. A condition with more requirements closes at the same cost.

**Lemma 5.2 (compression).** Let z be new names that do not occur in Γ, and let the command [z;Δ] have rank r≤H. If Γ∪Δ(z) closes at cost m, then Γ gives [z;Δ] at cost m+1.

*Proof.* Suppose [z;Δ] fails at T^{m+1}. So there are J∈𝓜 with J(T^{m+1}_r)<s and z at time J(T^{m+1}_0) with Δ(Jx⃗,z) at J(T^{m+1}), where x⃗ are the values in Γ extended to T^{m+1}_0. Let Q be a witness at position r of the edge T^0→T^{m+1}, which exists by 2.1(b). Then

$$JQ(T^m_H)<JQ(T^{m+1}_0)\le JQ(T^{m+1}_{r-1})\le J(T^{m+1}_r)<s .$$

Cut the realization at T^m and act by JQ. By 5.1 this is a realization of Γ of length m. Its first column is JQ(T^0), and JQ(T^0_i)=J(T^{m+1}_i) for i<r. Its values are (JQ)x⃗=J(x⃗|_{T^{m+1}_0}) by (4.1), since Fix(Q,T^0_0). Every test in Δ has rank at most r−1, so Δ(z) holds at the first column with the same z. This contradicts the hypothesis. ∎

**Corollary 5.3 (decision of a command, with both parameters).** Let Γ be a condition, [z;Δ] a command on its names.
(a) If Γ has a realization of height H≥r and length ℓ+m+1, then either Γ∪Δ(z) has a realization of height H and length m, or Γ∪{[z;Δ]} has one of height H and length ℓ.
(b) If Γ is open, then Γ∪Δ(z) is open or Γ∪{[z;Δ]} is open.

*Proof.* (a) If the first fails, Γ∪Δ(z) closes at cost m at height H. So [z;Δ] holds at column m+1. Move the start there. (b) If Γ∪Δ(z) is not open, there are h₀,m such that it has no realization with height at least h₀ and length at least m. Given h and ℓ, take a realization of Γ with height H at least h, h₀ and r, and length at least ℓ+m+1. By (a), Γ∪{[z;Δ]} has a realization of height H and length ℓ. ∎

So openness has to be used with height and length together: the bound h₀ for the height enters in (b). This is the quantifier that the review of part 1 asked for. The proof of the main theorem uses only (a), in the form of 5.2. Openness is not used.

## 6. Labels

Fix a table and B, so H, 𝓜, s are fixed. By recursion we define a finite set Λ(t,c) of **labels** for each time t and each cell c at t.

*Bottom.* Λ(t,**0**) is the set of numbers present at t. Their bits are σ₁ = false, σ₂ = true.

*Order of the recursion.* Times go downwards from s−1. At one time, positive cells come in increasing order of the last coordinate A^c_5. If x is a label in cell(x), write **x◁c** for cell(x)<c. If cell(x) is positive this gives A^{cell(x)}_5<p_c≤A^c_5, so all labels x◁c at time t are known when Λ(t,c) is defined.

*Candidates.* For positive c a candidate X at (t,c) consists of

* two bits σ₁(X), σ₂(X);
* two tables, which say for each sign ε∈{+,−}, all t<t₁<t₂<s and all labels x,y◁c at time t whether the **reading** R^ε(X,x,y) holds at (t,t₁,t₂);
* for each J∈𝓜 and v with J(t)≤v<s and v>t, a label X_{v,J}∈Λ(v,J(c)).

If v=t, then J(t)=t, so J fixes everything through t by 1.1(c), and J(c)=c. In this case X_{t,J} means X itself. If not both x◁c and y◁c, put R^+(X,x,y)=false and R^−(X,x,y)=true. The same constants are used when X is a number.

*The preorder.* For X,Y∈Λ(t,c) with c positive, X⪯Y means: for every slot (v,J), every prefix (v,t₁,t₂), all labels x,y◁J(c) at v, and both signs ε, R^ε(X_{v,J},x,y) implies R^ε(Y_{v,J},x,y). For numbers, X⪯Y means X=Y. ⪯ is only defined inside one cell. By (4.1), X⪯Y implies X_{v,J}⪯Y_{v,J}. So X⪯Y is a test of rank 0. For pairs, ⪯ is taken in each component.

*Qualification.* Put H_X=(Kσ₁(X), σ₂(X)) (**low qualification**, rank 1) and G_X=(H_X, E_{cell(X)}) (**full qualification**, rank 6). For a cell variable c, G_c is E_c. Numbers are always fully qualified.

*Filters.* X is put in Λ(t,c) if the following hold.

* (L1) The slots obey (4.1). Each bit is a test of rank 0, and each reading is a test of rank 2. That is: σ_i(X) implies σ_i(X_{v,J}), and a reading at (t,t₁,t₂) is kept when t₂ is raised and when J∈𝓜 with J(t₂)<s is applied to everything. Each reading is increasing in each input: if x⪯x' then R^ε(X,x,y) implies R^ε(X,x',y), and the same for y.
* (L2) (rollback on the old range) If L∈𝓜, Fix(L,a_c), L(t)≤v<s, then for every prefix (v,t₁,t₂) and all x,y at v with x,y◁c: R^ε(X_{v,L},x,y) implies R^ε(X_{v,id},x,y).
* (L3) Let T be any available column (of height H) with T_0=t, and let x,y◁c be labels at t such that G_X, G_x and G_y hold at T. Then KR^+(X,x,y) and KR^−(X,x,y) do not both hold at T. If moreover T→T' for some available T', then R^+(X,x,y) and R^−(X,x,y) do not both hold at T.

In (L2), L(p_c)≥p_c, so x,y◁c implies x,y◁L(c), and both sides are about inputs in range. Each filter uses only the candidate itself, labels in lower cells at time t, and labels at later times. So the recursion is well founded, each stage is finite, and the whole object is computed from the table and B by a primitive recursion. PA proves that it exists.

In (L3) note that **all three** labels X,x,y must be fully qualified.

**Lemma 6.1 (fixed cell).** Let X be a label at time t, L∈𝓜, L(t)<s, and suppose L fixes all coordinates of cell(X). Then LX⪯X|_{L(t)}.

*Proof.* Clear for numbers. Let c=cell(X) be positive. L(a_c)=a_c gives Fix(L,a_c) by 1.1(c). Take a slot (v,J) of LX, so J(L(t))≤v. We compare X_{v,JL} with X_{v,J} on labels x,y◁JL(c)=J(c). Put L'=J▷L. Then Fix(L',J(a_c)), so L'∈𝓜, and L'J=JL. The label JX∈Λ(J(t),J(c)) satisfies (L2). Its slots are (JX)_{v,L'}=X_{v,JL} and (JX)_{v,id}=X_{v,J}. So R^ε(X_{v,JL},x,y) implies R^ε(X_{v,J},x,y). ∎

## 7. Formulas and their two signs

**The language 𝓛.** There are variables for cells and for labels. There are two constants 𝔠,𝔡 for cells. Atoms: c=c', c<c', "c is bottom", cell(x)=c, x◁c, the ternary R(X,x,y), and on labels the numerical atoms Zero(x), Suc(x,y), Add(x,y,z), Mul(x,y,z), x=_N y, x<_N y, which are false unless all their arguments are numbers. All atoms except R are called **rigid**. There is no equality between arbitrary labels. Connectives are ¬, ∧, ∃. The others are abbreviations: ∀ is ¬∃¬, φ→ψ is ¬(φ∧¬ψ). The **depth** counts nested ∧ and ∃. ¬ does not count. |φ| is the number of symbols of φ.

In a frame the constants have the values of 𝔠,𝔡, extended to the time in question. Both are fully qualified at T^0: E_𝔠 holds at O and passes to T^0, and by covariance E_𝔡 holds at P(O) and passes to T^0. By 5.1 the constants follow the frame under all three operations. So they can be treated like parameters.

**Signs.** To each formula φ we attach two tests D^+_φ, D^−_φ. For R(X,x,y) they are R^+,R^−. For a rigid atom they are the actual truth value and its negation, of rank 0. Negation exchanges the signs. Further

$$D^+_{\varphi\wedge\psi}=K[D^+_\varphi,D^+_\psi],\quad D^-_{\varphi\wedge\psi}=[KD^-_\varphi,KD^-_\psi],\quad D^+_{\exists z\varphi}=K[z;G_z,D^+_\varphi],\quad D^-_{\exists z\varphi}=[z;G_z,KD^-_\varphi].$$

By induction the rank of D^±_φ is at most 6+2·depth(φ).

**Lemma 7.1 (monotone).** If x⪯x' at T_0, then D^ε_φ(…x…) at T implies D^ε_φ(…x'…) at T, for both signs ε.

*Proof.* For R(x,·,·) this is the definition of ⪯, slot (T_0,id). For R in an input place it is (L1) if the inputs are in range, and otherwise the value is constant, since x and x' lie in the same cell. A rigid atom depends on a label only through its cell and, for numbers, its value. In the other cases each sign is made from the signs of the parts by two nested commands. If D(x) implies D(x') for all x⪯x' and all columns, then a command with premise D(x') implies the same command with D(x), since Jx⪯Jx' for all J. Two reversals restore the direction. ∎

**Standing assumption.** Fix a number e. In §§7 to 9 all formulas whose signs are used have depth at most e, and

$$H\ge 2e+12,\qquad \rho=3e+4,\qquad N=2\rho+2 .$$

Every command below has rank at most H−1. I note the largest ranks as they occur.

**Lemma 7.2 (complementary signs).** Let φ have depth d, with all free variables fully qualified at T^0 (this is part of Γ). Each of the following closes at cost 3d+1: {D^+_φ,D^−_φ} and {KD^+_φ,KD^−_φ}.

*Proof.* Induction on φ. Rigid atoms: one of the two signs holds and the other fails, in every slot. Both sets close at cost 0. For R(X,x,y) with inputs in range use (L3): two rejections are impossible at T^0, and two readings are impossible at T^0 if T^1 exists. Out of range, R^+ is false and R^− is true, also after actions. So cost 1 is enough. Negation changes nothing.

Let the parts have cost m≥1. For ∃z write a,a' for the signs of the part and G for G_z. For ∧ there are two parts with signs a_i,a'_i and no G. I write the list as G,a_i.

*Both signs.* Add z and the premises G,a_i. Each a_i closes with a'_i at cost m, so by 5.2 we get all Ka'_i at cost m+1. They violate D^−=[z;G,Ka'_i]. So D^−,G,a_i close at cost m+1. By 5.2, D^− gives [z;G,a_i] at cost m+2. This contradicts D^+=K[z;G,a_i].

*Both rejections.* Add z and G,Ka'_i to KD^+. Call this set Δ₀.
(1) Δ₀ with all a_i closes at cost 1: the list G,a_i and the command [z;G,a_i] exclude each other at once, so 5.2 gives K[z;G,a_i]=D^+ at cost 1, against KD^+.
(2) Δ₀ gives KKa_i at cost m+1, because Ka_i and Ka'_i close at cost m.
(3) With two parts: Δ₀,a_1 gives Ka_2 at cost 2 by (1), and KKa_2 at cost m+1. So it closes at cost m+1 (as m≥1). Hence Δ₀ gives Ka_1 at cost m+2, and with KKa_1 it closes at cost m+2. With one part: Δ₀ gives Ka_1 at cost 2 and closes at cost m+1.
So KD^+ gives [z;G,Ka'_i]=D^− at cost m+3, against KD^−.

The cost grows by at most 3. The ranks are at most that of KD^±_φ, which is 7+2d. ∎

**Guarded signs.** Let φ(x⃗,u) have parameters x⃗ and a pair u=(u₁,u₂) of labels, let E_u be the eligibility of the cells of u₁ and u₂, and put

$$B^+=K[E_u,D^+_\varphi],\qquad B^-=[E_u,KD^-_\varphi].$$

Their rank is at most 2e+8. They are monotone in u, by the argument of 7.1, as ⪯ keeps cells.

**Lemma 7.3.** Let x⃗ be fully qualified and u low-qualified at T^0. Then {B^+,B^−} and {KB^+,KB^−} close at cost ρ. If also E_u holds at T^0, then {B^ε,D^{−ε}_φ} closes at cost ρ.

*Proof.* Under the premise E_u the pair is fully qualified, so 7.2 applies to φ with m=3e+1. The first claim is the proof of 7.2 for ∃ with E_u in place of z,G_z. It costs at most m+3=ρ. For the last claim let E_u hold. If ε=+: E_u,D^+ with D^− closes at cost m, so D^− gives [E_u,D^+] at cost m+1, against B^+. If ε=−: D^+ gives KD^− at cost m+1, and with E_u this violates B^−. ∎

**Lemma 7.4 (two comparisons).** Let x⃗ be fully qualified, let u⪯u'⪰u'' be pairs at T^0, and let u',u'' be low-qualified. Then {B^ε(u), KB^ε(u'')} closes at cost N.

*Proof.* Assume KB^ε(u''). Add B^ε(u'). By 7.3 and 5.2 we get KB^{−ε}(u') at cost ρ+1. As B^{−ε} is monotone and Ju''⪯Ju' for all J, this gives KB^{−ε}(u''). With KB^ε(u'') this closes in ρ more edges, at cost 2ρ+1. So KB^ε(u'') gives KB^ε(u') at cost 2ρ+2. By monotonicity this gives KB^ε(u), against B^ε(u). ∎

The pair u need not be low-qualified.

## 8. Records

This section makes, for a formula φ, parameters x⃗ and a positive cell c, a label whose readings are the two signs of φ on all pairs below c, also on pairs that appear later.

Let φ(x⃗,u₁,u₂) have depth at most e. Put b=2e+10. The rank of KB^± is at most 2e+9=b−1. A **source** is λ=(O'_{≤b},V'_{≤b},x⃗,c): two increasing lists with B_H<O'_0, O'_b<V'_0, V'_b<s, parameters x⃗ at O'_0, and a positive cell c at O'_0. Put r(λ)=V'_b. For L∈𝓜 with L(V'_b)<s let Lλ be the image. By (4.1), K(Lλ)=(KL)λ. If Fix(L,v) and r(λ)<v, then Lλ=λ, since all coordinates are below v and Fix(L,O'_0).

For r(λ)<v<s we define the proposed **record** Z(λ,v). Its cell is c. Its slots are Z(λ,v)_{w,L}=Z(Lλ,w). This makes sense: L(v)≤w gives r(Lλ)=L(V'_b)<w.

*Readings.* Let x,y◁c be labels at v and u=(x,y). R^ε(Z(λ,v),x,y) holds at (v,t₁,t₂) if there is W∈𝓜 with

$$\mathrm{Fix}(W,a_c),\quad W(O'_0)=v,\quad W(O'_1)=t_1,\quad C:=W(V'_{\le b}),\quad C_b<t_2,\tag{8.1}$$

such that for **every** J∈𝓜 with J(t₂)<s there are no pairs u',u'' at time J(C_0) with

$$J(u|_{C_0})\preceq u'\succeq u'',\quad H_{u'},\ H_{u''},\quad KB^\varepsilon(JW\vec x,u'')\quad\text{at } J(C).\tag{8.2}$$

For both signs the range of J is given by t₂, whatever the rank of B^ε. Out of range the readings are the constants of §6.

**Lemma 8.1.** The readings are tests of rank 2, increasing in both inputs. If Fix(L,a_c), and λ and Lλ both have records at time v, then for x,y◁c at v: R^ε(Z(Lλ,v),x,y) implies R^ε(Z(λ,v),x,y), on every prefix.

*Proof.* Raising t₂ keeps W and leaves fewer J. Covariance under L: use L▷W. It fixes everything below L(a_c), sends L(O'_0),L(O'_1) to L(v),L(t₁), and sends L(V'_{≤b}) to L(C). An instance of (8.2) for it and J is an instance for W and JL, because (Lu)|_{L(C_0)} acted on by J is u at slot (JL(C_0),JL), and J(L▷W)L=JLW. Increasing: if u⪯ũ, a bad pair for ũ is one for u. Last claim: if W is a witness for Lλ, then WL is one for λ. Indeed L fixes everything below a_c, and W fixes everything below L(a_c)≥a_c. The levels WL(O'_i) and the list C are the same, and W(Lx⃗)=(WL)x⃗. ∎

*Bits.* For a record Z write

$$L_0(Z)=[x,y;\ x,y\vartriangleleft c,H_x,H_y,R^+(Z,x,y),R^-(Z,x,y)],\quad D_2(Z)=[x,y;\ x,y\vartriangleleft c,H_x,H_y,KR^+(Z,x,y),KR^-(Z,x,y)],$$

of ranks 3 and 4. Here c is the cell of Z. Let A=A^c. An action W∈𝓜 is a **store** for (λ,v) if Fix(W,a_c), r(λ)<W(A_0), and W(A_5)<v. Define

* σ₁(Z(λ,v)): for some store W there are labels x,y◁c at time W(A_0) such that H_x,H_y and both readings R^±(Z(λ,W(A_0)),x,y) hold at W(A);
* σ₂(Z(λ,v)): for some store W, D_2(Z(λ,W(A_0))) holds at W(A).

These use the labels at the earlier time W(A_0), which are constructed after those at v. This is not a circle: the sets Λ are finished before any record is looked at, and Z(λ,W(A_0)) is used only through its readings, not as a member of Λ.

The bits are tests of rank 0. They are kept when v is raised. For L with L(v)≤w use the store L▷W for (Lλ,w) and covariance of readings, H and D_2.

**Lemma 8.2 (rollback of D_2).** Let Fix(L,a_c), let X be an increasing list through position 4 with r(Lλ)<X_0. Then D_2(Z(Lλ,X_0)) at X implies D_2(Z(λ,X_0)) at X.

*Proof.* Suppose the second fails. There are J∈𝓜, J(X_4)<s, and low-qualified x,y◁J(c) at J(X_0) with KR^±(Z(Jλ,J(X_0)),x,y) at J(X). Since J(L(p_c))≥J(p_c), also x,y◁JL(c). I claim KR^ε(Z(JLλ,J(X_0)),x,y) at J(X) for both ε. Otherwise there is J'∈𝓜 with J'J(X_3)<s and R^ε(Z(J'JLλ,·),J'x,J'y) at J'J(X). Put L''=(J'J)▷L. Then J'JLλ=L''(J'Jλ), Fix(L'',J'J(a_c)), and J'x,J'y◁J'J(c). By 8.1, R^ε(Z(J'Jλ,·),J'x,J'y) at J'J(X). This contradicts KR^ε(Z(Jλ),x,y). So x,y and J show that D_2(Z(Lλ)) fails at X. ∎

There is no such statement for L_0 if p_c=a_c, because L may enlarge the range. This is why σ₁ stores an actual pair.

**Lemma 8.3 (store and recover).** Let T be an available column with E_c(T) and r(λ)<T_0. Write Z for Z(λ,T_0).
(a) If D_2(Z) holds at T, then σ₂(Z(λ,v)) for every v>T_5. If some low-qualified x,y◁c have both readings of Z at T, then σ₁(Z(λ,v)) for every v>T_5.
(b) If σ₁(Z), then L_0(Z) fails at T.
(c) If σ₂(Z), then KD_2(Z) fails at T.

*Proof.* Let Q witness E_c(T). (a) Q is a store for (λ,v): Q(A_i)=T_i for i≤5.
For (b) and (c) let W be the store that gives the bit. So W(A_5)<T_0 and

$$Q(W(A_5))<Q(T_0)\le Q(T_5)\le T_6<s .$$

Put I=Q▷W. As Q(a_c)=T_0, Fix(I,T_0). So I∈𝓜 and Iλ=λ. Also I(T_j)=I(Q(A_j))=Q(W(A_j)) for j≤5.
(b) Let x,y be the stored pair. Act by Q. Then Qx,Qy are low-qualified and have both readings of Z(Qλ,·) at QW(A). Q fixes everything below a_c, and the coordinates of cell(x), cell(y) are below p_c≤a_c. So Qx,Qy◁c. By 8.1 with L=Q, both readings of Z(λ,·) hold for Qx,Qy at QW(A). Now look at L_0(Z) at T and the action I. We have I(T_3)<s, I(T_j)=QW(A_j), IZ=Z(λ,I(T_0)) and I(c)=c. So Qx,Qy violate L_0(Z).
(c) By covariance D_2(Z(Qλ,·)) holds at QW(A). By 8.2, D_2(Z(λ,·)) holds there. This is the image of Z at I(T), and I(T_5)<s. So KD_2(Z) fails. ∎

**Proposition 8.4.** (a) If r(λ)<v, then Z(λ,v)∈Λ(v,c).
(b) Let Γ contain a retained source that gives λ, with r(λ)<T^0_0, and let E_c, L_0(Z), D_2(Z) hold at T^0. Then Γ gives G_Z at cost 1.

*Proof.* (a) Descending induction on v, for all λ at once. For w>v the slots Z(Lλ,w) are in Λ(w,L(c)). (L1): the slot laws hold because K(Lλ)=(KL)λ and because Lλ=λ when Fix(L,v). Bits and readings are tests, by 8.1 and the remark before 8.2. (L2) is the last part of 8.1. (L3): let T be available, T_0=v, and let Z,x,y be fully qualified at T, with x,y◁c.
Suppose KR^+ and KR^− both hold at T. For J∈𝓜 with J(T_5)<s, the pair Jx,Jy is low-qualified, below J(c), and has both rejections at J(T). So D_2(JZ) fails at J(T). Hence KD_2(Z) holds at T. But σ₂(Z) holds as part of G_Z. This contradicts 8.3(c).
Suppose both readings hold at T, and T→T'. By 8.3(a), σ₁(Z(λ,T'_0)), as T_5<T'_0. But Kσ₁(Z) is part of G_Z at T. It passes to T', so σ₁(Z|_{T'_0}) is false. Contradiction.
(b) D_2(Z) gives σ₂ at T^1, by 8.3(a). {E_c,L_0(Z),σ₁(Z)} closes at cost 0, by 8.3(b). So Kσ₁(Z) holds at cost 1, by 5.2. E_c passes. ∎

**Lemma 8.5 (readings against guarded signs).** Let Γ contain a retained source O'→V' (columns of height H) with V'→T^0 and with x⃗,c fully qualified at O'. Let Z=Z(λ,T^0_0) for λ=(O'_{≤b},V'_{≤b},x⃗,c). Let u=(x,y) be a low-qualified pair at T^0 with x,y◁c. Write B^ε(u) for B^ε(x⃗|_{T^0_0},u). Then
(a) {B^ε(u), KR^ε(Z,u)} closes at cost N+1;
(b) {R^ε(Z,u), KB^ε(u)} closes at cost 0.

*Proof.* Note that the coordinates of c, and those of cell(x), cell(y), are below O'_0, and the latter are below p_c≤a_c.

(a) Take a chain T^0→⋯→T^N→T^+ and assume both premises at T^0. Let W be a witness at position 2 of O'→T^+. So Fix(W,O'_0), W(O'_0)=T^+_0, W(O'_1)=T^+_1 and

$$W(T^N_H)<W(T^+_0)\le W(T^+_1)\le T^+_2 .$$

I claim that W shows R^ε(Z(λ,T^+_0),u) at T^+. Conditions (8.1) hold, as a_c<O'_0 and C_b=W(V'_b)<W(T^0_0)<T^+_2. Suppose the command fails: there are J∈𝓜, J(T^+_2)<s, and u',u'' at J(C_0) with (8.2). As JW(T^N_H)<J(T^+_2)<s, JW can be applied to the frame cut at T^N, and JW(V')→JW(T^0) is an edge. J(C) is a prefix of JW(V'). So u'⪰u'', H_{u'}, H_{u''} and KB^ε(JWx⃗,u'') pass to JW(T^0). By covariance B^ε(JWx⃗,JWu) holds there. W fixes the cells of u, so by 6.1 Wu⪯u|_{W(T^0_0)}. Apply J: JWu is ⪯ the value of u at the slot (JW(T^0_0),J). That value is the extension of J(u|_{C_0}), by (4.1), since T^0_0<T^+_0<C_0=W(V'_0)<W(T^0_0). Together with J(u|_{C_0})⪯u' we get at JW(T^0)

$$JWu\preceq u'\succeq u'',\qquad B^\varepsilon(JWu),\quad KB^\varepsilon(u'').$$

JWx⃗ is fully qualified there. The frame JW(T^0)→⋯→JW(T^N) has length N. This contradicts 7.4. So the reading holds at T^+. But KR^ε(Z,u) passes to T^+. Contradiction.

(b) Let T=T^0, and let W show the reading at T: W(O'_0)=T_0, W(O'_1)=T_1, C=W(V'_{≤b}), C_b<T_2. Put A'=W(O'_{≤b}). Let Q be a witness at position b+1≤H of O'→T. So Fix(Q,O'_0), Q(O'_i)=T_i for i≤b, Q(T_b)≤T_{b+1}. Then

$$Q(C_b)<Q(T_2)\le Q(T_b)\le T_{b+1}<s ,$$

so J=Q is one of the actions in the command of the reading. I show that it fails for u'=u and u''=Iu, where I=Q▷W. We have IQ=QW and Fix(I,Q(a_c)) with Q(a_c)=a_c. So I∈𝓜. For i≤b, I(T_i)=I(Q(O'_i))=Q(W(O'_i))=Q(A'_i).

*Comparisons.* At time Q(T_0)=Q(A'_0)=I(T_0), 6.1 gives Qu⪯u|_{Q(T_0)}⪰Iu, because Q and I fix the cells of u. Extend to Q(C_0). The extension of Qu is Q(u|_{C_0}), by (4.1).

*Low qualification.* H has rank 1. By covariance under I, Iu is low-qualified at I(T_{≤1})=Q(A'_{≤1}). For u itself use Q'=Q▷Q. Fix(Q',Q(O'_0)) with Q(O'_0)=T_0, and Q'(T_i)=Q(Q(O'_i))=Q(T_i). For i≤1, T_i=W(O'_i)=A'_i, so Q'(T_i)=Q(A'_i). By covariance under Q', and (4.1), u|_{Q(T_0)} is low-qualified at Q(A'_{≤1}).

*Passing from Q(A') to Q(C).* If D is a witness at position a≤b of O'→V', then (QW)▷D is one for (Q(A'),Q(C)) on prefixes through a, by 2.1(a), since Q(C_b)<s. It fixes everything below Q(A'_0), so it is in 𝓜. And Q(A'_a)<Q(C_0). So tests of rank at most b pass. This gives low qualification of u and Iu at Q(C).

*The rejection.* KB^ε(x⃗|_{T_0},u) holds at T and has rank at most b−1. Act by I: KB^ε(·,Iu) holds at Q(A'), with parameters I(x⃗|_{T_0})=I(Qx⃗)=QWx⃗. It passes to Q(C).

So u',u'' satisfy (8.2) for J=Q. Contradiction. ∎

**Proposition 8.6 (records are made, and mean what they should).**
(a) Let x⃗,c be fully qualified at T^0, c positive. Take O'=T^0, V'=T^1 as retained source. Then Z(λ,·) is fully qualified at T^K, where K=3ρ+8.
(b) Let Γ contain a retained source as in 8.5, and let x,y◁c be fully qualified at T^0. Then {R^ε(Z,x,y), D^{−ε}_φ(x⃗,x,y)} closes at cost ρ+1.

*Proof.* (a) Consider frames that start at T^2, with the source O'→V' retained, and a low-qualified pair u◁c.
Two rejections: by 8.5(a) and 5.2, KR^+,KR^− give KB^+,KB^− at cost N+2. These close at cost ρ (7.3). Total N+ρ+2.
Two readings: by 8.5(b), R^± give KKB^+,KKB^− at cost 1. Add B^+(u). By 7.3, KB^−(u) at cost ρ+1, against KKB^−. So KB^+(u) at cost ρ+2, against KKB^+. Total ρ+2.
The source does not mention u. So 5.2 gives L_0(Z) and D_2(Z) at cost N+ρ+3. E_c passes from O'. By 8.4(b) Z is fully qualified one edge later. Counted from O': 2+(N+ρ+3)+1=3ρ+8.
(b) The pair is fully qualified, so by 7.3 D^{−ε}_φ and B^ε close at cost ρ. Hence KB^ε at cost ρ+1, and 8.5(b) closes. ∎

The largest rank used is that of KKB^±, which is b=2e+10, and the largest position is b+1=2e+11. Both are below H.

**Remark 8.7 (the game of L, sections 2 to 4).** There p_c<a_c for all cells, the two copies are absent, and the first bit stores D_1=KL_0 at W(A) in place of a pair. Everything above holds with these changes. In 8.2, Fix(L,a_c) gives L(p_c)=p_c, so the ranges for λ and Lλ are equal, and the same argument shows that D_1(Z(Lλ)) implies D_1(Z(λ)). In 8.3, σ₁(Z) excludes KD_1(Z) at T, with the proof of (c). In 8.4(a), two readings on fully qualified inputs give D_1 at T, because their images violate L_0 after every action. So σ₁ holds at T'. In 8.4(b), L_0 excludes D_1, so KD_1 holds at cost 1. It excludes σ₁, so Kσ₁ holds at cost 2. The constant K grows by 1.

Two points concern §9. First, the proof of (A2) in 9.3 uses a cell d with p_d=a_d, which this game does not have. Take p_d=T^0_0 and A^d_i=T^1_i for i≤5 instead. Then B_H<p_d<a_d and A^d_5<T^2_0, so d is a cell at T^2_0. All coordinates of c and c' lie below T^0_0=p_d, so c<d and c'<d. The witness at position 6 of T^1→T^2 fixes everything below T^1_0=a_d, so it shows E_d(T^2), which does not mention p_d. The cost stays 2. Second, the larger K raises the cost of a comprehension leaf (9.6) by 1, to 4ρ+11+2|χ|. In the proof of 9.7 the total is then n(ρ+1)+4ρ+11+2n=m−1, so the numbers in (9.8) need no change. Only Lemma 9.5 needs the two copies. So this game gives the main theorem for Z.

## 9. The theory 𝒜 and the cost of its axioms

𝒜 is a theory in the language 𝓛, with classical logic. Its axioms are the universal closures of the following formulas.

* **(A1) cells.** Equality of cells is an equivalence relation, and equal cells satisfy the same atoms. < is a strict partial order. "c is bottom" holds of exactly one cell up to equality, and c is bottom or some bottom cell is below c. Every label has a cell, and only one. If cell(x)=b, then x◁c iff b<c. R(X,x,y) and cell(X)=c imply x◁c and y◁c. **"x is a number" abbreviates the atom x=_N x.** If cell(x)=c, then x is a number iff c is bottom. A numerical atom implies that all its arguments are numbers.
* **(A2) upper cells.** ∀c,c'∃d(c<d∧c'<d).
* **(A3) comprehension.** For every formula φ(x⃗,x,y): if c is not bottom, there is Z with cell(Z)=c and ∀x,y(R(Z,x,y)↔x◁c∧y◁c∧φ).
* **(A4) numbers.** x=_N y is equality on numbers, and =_N-equal numbers satisfy the same atoms. <_N is a strict linear order of the numbers. Zero holds of exactly one number, the least. Every number y is zero or has Suc(x,y) for some x<_N y. Suc(x,y) implies that z<_N y iff z<_N x or z=_N x. Every number has a successor. Recursion: if Zero(z), then Add(x,z,y)↔x=_N y and Mul(x,z,y)↔Zero(y) for numbers x,y. If Suc(z,z'), then Add(x,z',w')↔∃w(w<_N w'∧Add(x,z,w)∧Suc(w,w')) and Mul(x,z',w')↔∃w((w<_N w'∨w=_N w')∧Mul(x,z,w)∧Add(w,x,w')) for numbers x,w'. **Induction** for every formula A of 𝓛: ∀z(Zero(z)→A(z)) and ∀i,j(Suc(i,j)∧A(i)→A(j)) imply A(n) for every number n.
* **(A5) two cutoffs.** **0**<𝔠<𝔡. For every formula θ(t,y⃗) with a cell variable t, in which the constants 𝔠,𝔡 do **not** occur: if all labels in y⃗ are ◁𝔠 and all cells in y⃗ are <𝔠, then θ(𝔠,y⃗)↔θ(𝔡,y⃗). Quantifiers in θ are not restricted.

For a formula θ(y) let N_θ be the sentence ¬∃y(y=_N y∧θ(y)), that is, "θ(y) fails for every number y".

**Derivations.** Let Γ be a finite set of signed formulas D^±_φ whose free variables are fully qualified names. The following rules say when Γ closes. ρ is as above, and all depths are at most e.

| rule | from | to | cost |
|---|---|---|---|
| (id) | | Γ,D^+_φ,D^−_φ closes | ρ |
| (∧+) | Γ,D^+_φ,D^+_ψ closes at m | Γ,D^+_{φ∧ψ} closes | m+1 |
| (∧−) | Γ,D^−_φ closes at m; Γ,D^−_ψ closes at m' | Γ,D^−_{φ∧ψ} closes | max(m,m')+1 |
| (∃+) | Γ,D^+_φ(z) closes at m, z a new name | Γ,D^+_{∃zφ} closes | m+1 |
| (∃−) | Γ,D^−_φ(v) closes at m, v any name of the right sort, in Γ or not, or 𝔠, 𝔡 | Γ,D^−_{∃zφ} closes | m+1 |
| (cut) | Γ,D^+_φ closes at m; Γ,D^−_φ closes at m' | Γ closes | max(m,m')+1+ρ |

Negation needs no rule. This is an ordinary sequent calculus with cut, for refutations. 𝓛 has no constant for a label. So it matters that the name v in (∃−) may be new: otherwise a set Γ without a label name could not use the rule for labels. With new names allowed the calculus is complete for classical logic, and a Hilbert proof is turned into such a refutation by a primitive recursion.

**Lemma 9.1.** The rules are correct.

*Proof.* (id) is 7.2. (∧+): by 5.2, Γ gives [D^+_φ,D^+_ψ] at cost m+1, against D^+_{φ∧ψ}. (∧−): Γ gives KD^−_φ and KD^−_ψ at cost max+1, against D^−_{φ∧ψ}. (∃+): Γ gives [z;G_z,D^+_φ(z)] at cost m+1, against D^+_{∃zφ}. (∃−): if v does not occur in the conclusion Γ,D^−_{∃zφ}, give it the value 0 (for a label) or **0** (for a cell). The premise closes at cost m for all values of its names, so for this one too. Γ gives KD^−_φ(v) at cost m+1. G_v holds there, by assumption for a name in the conclusion, by §7 for 𝔠 and 𝔡, and always for 0 and **0**. This violates D^−_{∃zφ}. (cut): Γ gives KD^+_φ and KD^−_φ at cost max+1. These close at cost ρ by 7.2. In a cut, too, a free variable of a premise that does not occur in the conclusion gets the value 0 or **0**. These two are present and fully qualified at every time, and actions and extensions do not change them. ∎

The proof of (∃−) gives more: if Γ gives, at cost j, the existence at T^j of a fully qualified v such that Γ,D^−_φ(v) closes at cost m, then Γ,D^−_{∃zφ} closes at cost j+m+1. Call this **(∃− at j)**.

**Evaluation.** Let 𝔅 be the least class of formulas that contains the rigid atoms and is closed under ¬, ∧ and the bounded quantifiers ∃i(i<_N y∧δ) and ∃i((i<_N y∨i=_N y)∧δ), y a variable. All numbers below a present number are present. If y is not a number, the two bounded quantifiers are false, by the meaning of the atoms. So a formula ω∈𝔅 has an actual truth value at given values of its variables, and it is the same in every slot. For numerical ω it is the truth value in ordinary arithmetic. The class 𝔅 has no quantifier over cells. "x is a number" is an atom, so it lies in 𝔅.

**Lemma 9.2.** If ω∈𝔅 is false at the values of its variables at T^0, then D^+_ω closes at cost |ω|. If it is true, D^−_ω closes at cost |ω|.

*Proof.* Induction on ω, by the rules. Atoms cost 0. A true conjunction: (∧−). A false one: (∧+), with the false part. A true bounded existential: the actual witness is present at T^0, use (∃−). A false one: for every fully qualified z the matrix is false at z, whether or not z is a number below the bound. Use (∃+). ∎

**Lemma 9.3.** For each axiom χ of (A1), (A2), (A4) without induction, D^−_χ closes at cost at most 2|χ|+4. The same holds for χ=N_θ if θ∈𝔅 and no number n<s satisfies θ(n).

*Proof.* Use (∃+) for the outer universal quantifiers, which are of the form ¬∃¬. There are four kinds of axioms.

*The rest of the axiom lies in 𝔅.* These are N_θ and the following axioms. In (A1): equality of cells is an equivalence relation; equal cells satisfy the same rigid atoms; < is a strict partial order; two bottom cells are equal; a label has at most one cell; the clause for x◁c; the two clauses about numbers. In (A4): =_N is an equivalence relation on numbers; =_N-equal numbers satisfy the same rigid atoms; <_N is a strict linear order of the numbers; two zeros are equal, and a zero is ≤ every number; the predecessor of a number that is not zero; the clause for Suc and <_N; the recursion clauses. The quantifiers over a predecessor of y and over the witness w in the recursion clauses are bounded, as written in (A4). All these formulas are true at all values of their variables, for numbers by ordinary arithmetic (a sum w+1 or w+x is at least w). So 9.2 applies. For N_θ, the formula y=_N y∧θ(y) is false at every fully qualified y: if y is not a number the atom is false, and if it is one, then y<s and θ(y) is false by assumption.

*A bottom cell or a zero exists.* These are: some cell is bottom; c is bottom or some bottom cell is below c; some number is zero. If the second one is asked for a bottom cell c, the set closes at once. Otherwise use (∃−) with a new name whose value is **0** or 0. What remains is true and in 𝔅.

*Axioms with R.* Congruence: if two cells, or two numbers, are equal at T^0, then they are the same object there. So after the rules the same atom occurs with both signs, and (id) for an atom costs 1. If they are not equal, the sign D^+ of the equality atom is false, and the set closes at cost 0. The range condition: out of range R^+ is false, and in range the conclusion is true.

*Existence at a later column, or from a given label.* Every label has a cell: use (∃−) for that cell. It is eligible because this is part of G_x.

Upper cells: given cells c,c' at T^0, let d have p_d=T^1_0 and A^d_i=T^1_i for i≤5. It is a cell at T^2_0. Its p is above all coordinates of c and c'. The witness at position 6 of T^1→T^2 shows E_d(T^2). Use (∃− at 2). Successors: if n is present at T^0_0, then n+1 is present at T^1_0 by 3.1. Use (∃− at 1). ∎

**Lemma 9.4 (induction on numbers).** For an induction axiom χ, D^−_χ closes at cost at most ρ+2|χ|+2.

*Proof.* The conclusion of χ is ∀n(n=_N n→A(n)). After at most |χ| rules we have names x⃗,n, fully qualified, n a number (otherwise the sign D^+ of the atom n=_N n, which the rules have produced, is false, and the set closes at cost 0), and the signs D^+ of both hypotheses, and D^−_A(n). Put β(i)=D^−_A(x⃗,i), α(i)=Kβ(i), and

$$C=[i,j;\ \mathrm{Suc}(i,j),\alpha(i),K\alpha(j)].$$

The rank of β is at most 2e+6. So Kα has rank at most r:=2e+8, and C has rank at most r+1.

*(1) α(0) at cost ρ+|χ|+1.* Add β(0). In the first hypothesis use (∃−) with a name for z whose value is 0: D^−_{Zero(0)} is false and D^+_A(0) closes with β(0) at cost ρ. So this closes at cost at most ρ+|χ|. Use 5.2.
*(2) Kα(n) at cost 1,* since β(n) and Kβ(n) exclude each other.
*(3) C at cost ρ+|χ|+2.* Add i,j with Suc(i,j), α(i), Kα(j). Add β(j). Use the second hypothesis with i,j: D^−_{Suc(i,j)} is false, D^−_A(i)=β(i) is excluded by α(i), and D^+_A(j) closes with β(j) at cost ρ. So with β(j) this closes at cost at most ρ+|χ|. Hence we get Kβ(j)=α(j) one edge later, against Kα(j). Use 5.2.

So there is a column T of the chain, number ρ+|χ|+2 from here, where α(0), Kα(n) and C hold. I show that this is impossible at one column. Let n be the actual value. By 3.1 there is a chain T^−=Z^0→⋯→Z^n of height H−1, with witnesses in 𝓜. Note r+1≤H−1. I claim that C and Kα(n−k) hold at Z^k, for k=0,…,n. For k=0 this is given. Let it hold for k<n, and put i=n−k−1. C passes along the edge. Consider Kα(i) on the list (Z^k_0,…,Z^k_{r−1},Z^k_{r+1}), that is, with its last entry raised by one position. It holds there: otherwise some J∈𝓜 with J(Z^k_{r+1})<s has α(i) at J(Z^k). By covariance Kα(i+1) holds at J(Z^k), and J is one of the actions in C, which has rank at most r+1. The numbers i,i+1 are at most n and so are present. They violate C. Since Z^k_{r+1}<Z^{k+1}_0, 4.1 passes Kα(i) to Z^{k+1} with its ordinary rank. (If Kα has rank r'<r, use r' in place of r.)

At Z^n we have Kα(0). And α(0) passes along all edges. Contradiction. ∎

The number n can be much larger than H and than the length of the frame. The induction on k is an induction in PA about one finite table.

**Lemma 9.5 (two cutoffs).** For an axiom χ of (A5), D^−_χ closes at cost at most ρ+1+|χ|.

*Proof.* **0**<𝔠<𝔡 is rigid. For the scheme, after at most |χ| rules we have fully qualified y⃗ at T^0, all below 𝔠 (otherwise the sign D^+ of one of the atoms y◁𝔠, c<𝔠 is false, and the set closes at cost 0), and D^ε_θ(𝔠,y⃗), D^{−ε}_θ(𝔡,y⃗) for one sign ε.

*Step 1.* Let

$$\mathscr C=[\vec v,\vec z;\ G_{\vec v},G_{\vec z},\ \vec y\preceq\vec v\succeq\vec z,\ D^\varepsilon_\theta(\mathfrak d,\vec z)],$$

where ⪯ on cells is equality. We get 𝒞 at cost ρ+1. Indeed, given such v⃗,z⃗, 7.1 turns D^{−ε}_θ(𝔡,y⃗) into D^{−ε}_θ(𝔡,v⃗) and D^ε_θ(𝔡,z⃗) into D^ε_θ(𝔡,v⃗). These close at cost ρ. Use 5.2.

*Step 2.* Let T=T^{ρ+1}. By 5.1, O→T and P(O)→T. D^ε_θ(𝔠,y⃗) and G_{y⃗} hold at T. The ranks of D^ε_θ and G are at most 2e+6, so 𝒞 has rank at most 2e+7. Put r=2e+8 and let Q be a witness at position r of O→T: Fix(Q,O_0), Q(O_j)=T_j for j<r, and Q(T_{r−1})≤T_r<s. Put I=Q▷P. Q fixes the coordinates of 𝔠 and of all cells below 𝔠. So

$$I(\mathfrak c)=I(Q(\mathfrak c))=Q(P(\mathfrak c))=Q(\mathfrak d),\qquad \mathrm{Fix}(I,p_{\mathfrak c}),\qquad I(T_j)=I(Q(O_j))=Q(P(O_j))\ (j<r).$$

In particular I∈𝓜. These levels are visible, as P(O_H)<T_0. Act by I on the prefix of T: at QP(O), on positions below r, we have G_{Iy⃗} and D^ε_θ(Q(𝔡),Iy⃗).

They pass from QP(O) to Q(T): for 1≤a<r, if D is a witness at position a of P(O)→T, then Q▷D is one for (QP(O),Q(T)) on prefixes through a, because Q(T_a)≤Q(T_{r−1})<s. And QP(O_a)<Q(T_0). No statement about Q(T_H) is needed.

The tuple y⃗ itself is fully qualified at Q(T): Q'=Q▷Q satisfies Fix(Q',T_0) and Q'(T_j)=Q(T_j) for j<r. So covariance gives G for y⃗|_{Q(T_0)}.

By 6.1, Qy⃗⪯y⃗|_{Q(T_0)}. Also Iy⃗⪯y⃗ at time I(T_0)=QP(O_0), because I fixes all coordinates below p_𝔠. Extend this to Q(T_0). So at Q(T) the tuples v⃗=y⃗ and z⃗=Iy⃗ satisfy all premises of 𝒞 for the action Q, which is allowed since Q(T_{2e+7})<s. This contradicts 𝒞 at T. ∎

The formula θ must not contain 𝔡, since Ic=Q(𝔡) moves only the cutoff. For "t=𝔡" the scheme would be false.

**Lemma 9.6 (comprehension).** For an axiom χ of (A3), D^−_χ closes at cost at most 4ρ+10+2|χ|.

*Proof.* After at most |χ| rules we have x⃗,c fully qualified at T^0, c positive, and D^−_{∃Zψ}, ψ being the formula cell(Z)=c∧∀x,y(…). By 8.6(a), with retained source T^0→T^1, a fully qualified record Z is there at T^K. Now consider frames that retain this source and start with D^−_ψ(Z). The cell clause is true. The rules lead to new fully qualified x,y and two cases. Write ψ' for the conjunction x◁c∧y◁c∧φ.

*Case 1: R^+(Z,x,y) and D^−_{ψ'}.* If x,y are not both in range, R^+ is false and the set closes at cost 0. Otherwise use (∧−). The signs D^− of x◁c and y◁c are false, and R^+,D^−_φ closes at cost ρ+1 by 8.6(b).

*Case 2: R^−(Z,x,y) and D^+_{ψ'}.* Use (∧+), which gives the signs D^+ of x◁c, of y◁c and of φ together. If x,y are not both in range, one of the first two is false and the set closes at cost 0, whatever φ is. (Lemma 9.2 is not applied to ψ', since φ need not be in 𝔅.) Otherwise R^−,D^+_φ closes at cost ρ+1 by 8.6(b).

So D^−_ψ(Z) closes at cost at most ρ+1+|χ| in these frames. By (∃− at K), D^−_{∃Zψ} closes at cost at most K+ρ+2+|χ|. K=3ρ+8. ∎

In this proof the formula φ may contain 𝔠 and 𝔡. They count as parameters x⃗.

**Theorem 9.7 (soundness with costs).** Let π be a refutation in the calculus above, with end Γ=∅, that uses the axioms of 𝒜 and possibly one sentence N_θ with θ∈𝔅. (An axiom χ is used by a leaf "D^−_χ closes" and a cut.) Write π as a tree in which every node shows its finite set of signed formulas, all formulas being written out with the atoms of 𝓛 and ¬, ∧, ∃. The **size** n of π is the number of symbols in it, where each node counts for at least one symbol, also when its set is empty. So n is at least the number of nodes, at least |χ| for every axiom χ at a leaf, and at least the depth of every formula in π. Put

$$\rho=3n+4,\quad H=2n+12,\quad m=(n+4)(\rho+3),\quad k=H+1+(m+3)(2H+4).\tag{9.8}$$

If w is a table that passes Check_F(k,·), then N_θ occurs in π and θ(y) holds for some y<s, where s is the number of levels of w below the top.

*Proof.* Take e=n, which bounds all depths in π. By 2.3 the table carries a frame of height H and length m. Suppose no y<s satisfies θ. By induction on the nodes of π, the set at each node closes at cost at most n'(ρ+1)+4ρ+10+2n in frames over w, n' being the number of nodes above it, itself included. For leaves use 9.1 (id) and 9.3 to 9.6. The rules add at most ρ+1. So ∅ closes at cost at most n(ρ+1)+4ρ+10+2n≤m. This says that there is no frame of height H and length m over w. Contradiction. ∎

The statement proved by induction on π is: for all tables, base columns, frames and values up to the given size, something checkable fails. So it is one Π⁰₁ formula with π, n and w as variables. All objects (𝒲, Λ, the truth of tests) are computed by primitive recursions whose totality PA proves.

## 10. Z and ZF inside 𝒜

This section is an ordinary syntactic interpretation. Each axiom scheme is handled by one template of proof, with the supplied formula put in. So there is a primitive recursive function that turns ZF proofs into 𝒜 refutations, and PA proves by induction on the proof that it works.

### 10.1 Zermelo set theory

Reason in 𝒜 without (A5). Put

$$x\,\epsilon\,X\ :\iff\ \exists z\,(\mathrm{Zero}(z)\wedge R(X,z,x))\ \vee\ x<_N X .$$

If X is a number, its cell is bottom, so nothing is ◁ that cell, and only the second case is possible, by the range condition in (A1). If not, only the first. So if x ε X, then cell(x)<cell(X) or both are numbers. In both cases X◁c implies x◁c.

*Rows.* If c is not bottom and ψ is any formula, (A3) gives Y in cell c with x ε Y ↔ x◁c∧ψ(x). Write Y={x◁c: ψ}. It also gives codes for definable relations between labels ◁c. By (A2) every finite list of labels lies below a cell that is not bottom.

*Well-founded labels.* A row s is *bad* if every v ε s has a u ε s with u ε v. WF(x) means that x ε s for no bad s. 
(i) x is WF iff all its members are. If x ε s with s bad, some member of x is in s. Conversely let u ε x and u ε s with s bad. Let c be above the cells of s and x. Then {v◁c: v ε s or v has the same members as x} contains x and is bad. 
(ii) If a definable class K of WF labels is not empty, it has an element with no member in K. Otherwise take x∈K and x◁c. The row {v◁c: v∈K} contains x and is bad.

*Bisimilarity.* x~y means that some code Z has R(Z,x,y), and whenever R(Z,a,b), each a' ε a has some b' ε b with R(Z,a',b'), and each b' ε b has some a' ε a with R(Z,a',b'). This is an equivalence relation. Reflexive: code "a and b have the same members" on labels below a cell above x. If a,b are so related and a' ε a, then a' ε b and a' is related to itself. Symmetric: code the inverse. Transitive: code the composition on a cell above both codes. More generally

$$x\sim y\iff \forall x'\epsilon x\,\exists y'\epsilon y\ (x'\sim y')\ \text{ and }\ \forall y'\epsilon y\,\exists x'\epsilon x\ (x'\sim y').\tag{10.1}$$

From left to right this is clear. From right to left let c be above x and y, and code on labels ◁c: a~b, or a has the members of x and b those of y. Matches for the new pairs are given, and all matches lie ◁c. WF is invariant under ~: otherwise by (ii) take a WF label x, minimal among those that have some y~x which is not WF. By (i) y has a member y' that is not WF. It has a match x' ε x, x'~y', and x' is WF. This contradicts minimality.

*The interpretation.* Sets are the WF labels, equality is ~, and x∈*y means ∃x' ε y (x'~x). By (10.1) ~ is a congruence for ∈*. So by induction on formulas every translated formula is invariant under ~.

* Extensionality is (10.1). Foundation: if u∈*x, apply (ii) to {u: WF(u), u∈*x}.
* If all members of a row are WF, so is the row, by (i). This gives Empty Set; Pairing {u◁c: u~x∨u~y}; Union {u◁c: ∃v ε x (u ε v)}; and Separation {u◁c: u ε x∧ψ*(u)}, for every supplied formula ψ.
* Power Set of x: let c be a cell above cell(x), not bottom. Every WF label z with "z⊆x" in the sense of ∈* is ~ to z°={u◁c: u ε x∧u∈*z}, which lies in cell c itself. Let c'>c. The row {v◁c': cell(v)=c, WF(v), all members of v are ∈*x} has exactly the subsets of x as its ∈*-members, up to ~.
* Infinity: every number is WF, by induction in (A4) on "all numbers ≤n are WF", with (i). The row ω°={u◁c: u is a number} is WF. Zero has no members. If Suc(n,n'), the members of n' are those of n and n, so n' is n∪{n}. So ω° is inductive, and by induction every inductive set contains all numbers. So ω° is ω. If m<_N n then m ε n, and by Foundation m≁n. So distinct numbers are distinct sets.
* Arithmetic: the set-theoretic graphs of + and · on ω agree with Add and Mul. Both satisfy the recursion clauses in (A4), and both are functions. (For the set-theoretic operations the bounds on w in (A4) are harmless: if w'=w+1 then w<w', and if w'=w+x then w≤w'.) Use induction on the second argument.

**Lemma 10.1.** For every axiom τ of Z, 𝒜 without (A5) proves τ*. Let θ(y) be a formula of arithmetic built from x=y, x<y, x=0, y=x+1, x+y=z, xy=z with ¬, ∧ and quantifiers bounded by variables. Then it proves θ*(y)↔θ(y) for numbers y, where θ on the right is read as an 𝓛-formula in 𝔅. ∎

The last claim is by induction on θ. "i<y" is i ε y for numbers, and every ∈*-member of y is ~ to a unique number below y.

### 10.2 ZF

For an 𝓛-formula ψ let ψ^{(t)} be ψ with all quantifiers restricted to cells <t and labels ◁t. We use sets that are WF labels ◁𝔠, in the sense of the relativized formulas.

**Lemma 10.2.** 𝒜 proves the relativization to 𝔠 of every axiom in (A1) to (A4).

*Proof.* (A1) and the universal axioms in (A4) are clear. The cell of a label ◁𝔠 is below 𝔠. All numbers are ◁𝔠. So the existence axioms about numbers and induction (for relativized formulas) hold. (A3): if c<𝔠, the record in cell c for the formula φ^{(𝔠)} is ◁𝔠, and its range consists of labels ◁c. (A2): let c₁,c₂<𝔠. Consider θ(t;c₁,c₂): ∃d<t(c₁<d∧c₂<d). It holds for t=𝔡, by d=𝔠. By (A5) it holds for t=𝔠. ∎

So by 10.1, 𝒜 proves (τ*)^{(𝔠)} for each axiom τ of Z.

**Lemma 10.3 (collection).** Let ψ(x,y,q⃗) be an 𝓛-formula without 𝔠,𝔡, and let s, q⃗ be below 𝔠. If for each x ε s there is y◁𝔠 with ψ^{(𝔠)}(x,y,q⃗), then there is U◁𝔠 such that each x ε s has y ε U with ψ^{(𝔠)}(x,y,q⃗).

*Proof.* By (A3) at the cell 𝔠 there is U₁ in cell 𝔠 whose members are all labels ◁𝔠. U₁◁𝔡. Let x ε s. Then x◁𝔠. Take y◁𝔠 with ψ^{(𝔠)}(x,y,q⃗). By (A5) for the formula ψ^{(t)}(x,y,q⃗), ψ^{(𝔡)}(x,y,q⃗). And y ε U₁. So the formula

$$\theta(t;s,\vec q):\ \exists U\vartriangleleft t\ \forall x\,\epsilon\,s\ \exists y\,\epsilon\,U\ \ \psi^{(t)}(x,y,\vec q)$$

holds at t=𝔡. By (A5) it holds at t=𝔠. ∎

Replacement follows. Let the translated formula χ* be functional on a WF label s◁𝔠. Apply 10.3 to ψ=WF(y)∧χ*(x,y). Then take the row, in a cell c<𝔠 above cell(U), of those y ε U with ψ^{(𝔠)}(x,y) for some x ε s. All its members are WF, so it is WF. Every x∈*s is ~ to some x' ε s. By invariance and functionality its value is ~ to a member of the row.

**Proposition 10.4.** There is a primitive recursive function that turns a ZF proof of "there is y∈ω with θ(y)" into a refutation of 𝒜+N_θ in the calculus of §9. Here θ is as in 10.1. PA proves this. ∎

Each step is a finite traversal of a formula or a proof: relativize, translate, insert the template for a scheme, and turn the Hilbert proof into a refutation. Variables of sets become labels with the guard "WF and ◁𝔠".

## 11. The final statement

Given a Σ⁰₁ sentence s, write it as ŝ = ∃yθ(y), θ as in 10.1: replace terms by graphs and bound all witnesses by one number y. This is primitive recursive. PA proves Tr(s)↔Tr(ŝ), and there is a primitive recursive function that turns a ZF proof of s into one of ŝ. For p, a ZF proof of s, let π(p) be the refutation from 10.4 and n=|π(p)|. Let g(p) be the number k of (9.8):

$$g(p)=2n+13+\bigl((n+4)(3n+7)+3\bigr)(4n+28),\qquad n=|\pi(p)| .\tag{11.1}$$

For numbers p that are not such proofs let g(p)=0.

**Theorem 11.1.** PA proves: if p codes a ZF proof of a Σ⁰₁ sentence s, and Check_F(g(p),w), then θ(y) holds for some y below the number of levels of w. So s is true.

*Proof.* Theorem 9.7 and Proposition 10.4. ∎

**Corollary 11.2.** PA proves that F implies uniform Σ⁰₁ reflection for ZF. ∎

Here k is a polynomial of degree 3 in the size n of the refutation. The function n itself is only claimed to be primitive recursive in p.

**Corollary 11.3.** Suppose F. Let f(k) be the least number of levels of a table for F(k). If ZF proves that a computable function h is total, then there is a primitive recursive function q with h(x)≤f(q(x)) for all x, where the value and its computation are coded by one witness y.

*Proof.* From the fixed proof of "h is total" and x, compute a ZF proof p_x of "h(x) is defined". Put q(x)=g(p_x) and use 11.1. ∎

## 12. Stronger theories

Theorem 9.7 has the form: every theory that can be interpreted in 𝒜, with its arithmetic agreeing with the numbers of 𝒜, and with a primitive recursive translation of proofs, gets a function g. In particular:

* **ZFC.** ZFC and ZF prove the same arithmetic sentences, by relativizing to the constructible sets. A, "L3 continued", item 5, gives the translation of proofs that works for all codes. With it, 11.1 holds for ZFC, with another g. I use this standard fact without proving it here.
* **ZFC with a proper class of Mahlo cardinals.** L §7 argues from two things: the agreement (∗) between the two cutoffs, which is (A5), and comprehension in the whole structure, which is (A3). Both are axioms of 𝒜. So L §7 should be read as a proof in 𝒜. If it is right, 11.1 holds for this theory as well. I read it, and saw no step that uses more than 𝒜, but I have not rewritten it as a proof in 𝒜. This claim stays a draft and depends on L §7.
* **The finite subtleties.** [The draft](drafts/F-all-finite-subtleties.md) §§3 to 7 uses more than 𝒜: it copies labels that are named late, and runs a descent along one numerical chain. In the present form the missing statement is one lemma. *Let Θ be the sentence of 𝓛 that says, in the interpreted universe, that every list of every positive finite arity on the smaller height has a stationary homogeneous set. Then D^−_Θ closes at a fixed cost, at a fixed height.* If this holds, Θ can be added to 𝒜, and the uniformity question at the end of §8 of that draft is answered by 9.7, because Θ is one sentence. The draft's argument needs filter (L3) also for available columns of height H−1. The proof of 8.4 is the same for them, as H−1≥6. I have not checked the rest in this form.

## 13. What is not shown

* No claim is made that F is true.
* The results for ZFC, Mahlo cardinals and subtle cardinals are not proved here; see §12 for what each one needs.
* The translation of proofs in §10 is described by templates. I have not written it out as a program, and give no bound for n in terms of p except that it is primitive recursive.
* The statement is proved over PA. All inductions I see are on Π⁰₁ statements about primitive recursive objects, so IΣ₁ should be enough. I have not checked this line by line.
* Nothing here has been checked in Lean by me, and I did not compare the note with the Lean package.
* The small [check script](check-two-copies-uniform.py) tests only four things. (1) Lemmas 1.1 and 1.2 on all 29 tables with 2 to 4 elements that have a total order of levels, and on 7 tables made from the classical Laver tables with 4 to 32 elements, with random words of length up to 3. Lemma 2.1 at height 1 was met in one case only, so that is no real test of it. (2) The rank bound 6+2·depth and the cost bound 3·depth+1 on 20,000 random formulas, against a direct recursion. (3) The arithmetic of §§8 and 9, (9.8) and (11.1), for e below 300 and n below 2000, with the extra 1 of Remark 8.7. The script calls the cost ρ "g". (4) The recursion clauses of (A4) with their bounds, for all numbers below 13. It ran for less than one second and reported no failure. It does not test labels, records or frames. I know of no table small enough to compute that carries a frame of height 6.

**Steps to read most carefully.** (1) Lemma 8.5(a): the place of u|_{C_0} between the times T^0_0 and W(T^0_0). (2) Lemma 8.3(b): only the stored pair is rolled back. (3) Lemma 9.5: everything happens on prefixes below position r. (4) Lemma 5.2: the two copies and the retained sources are moved together with the chain. (5) The use of 5.2 in 8.6(a): the source does not mention the pair u.

## 14. Changes after review

Two readers read an earlier text of this note, [report a](../../../reviews/f-two-copies-uniform/review-a.md) and [report b](../../../reviews/f-two-copies-uniform/review-b.md). Both are the same model as the writer. Both say "holds with repairs named". Neither found a false lemma. Here is what was done about each finding. The number in the report is in brackets. No cost, no rank and not the function g has changed.

1. **"x is a number" was not in 𝔅** (a1, b1). This was a real mismatch. It stood for "the cell of x is bottom", which hides a quantifier over cells, so Lemma 9.2 did not cover the axioms of (A4), N_θ and two places in 9.4. Now it stands for the atom x=_N x. (A1) has a new clause that links the atom to the bottom cell, which §10 needs, and a clause that numerical atoms hold of numbers only. Both are true and lie in 𝔅. The proof of 9.3 lists the axioms by kind.
2. **Remark 8.7 and the axiom (A2)** (a2, b2). The cell used in 9.3 has p_d=a_d, which the first game forbids. The remark now uses p_d=T^0_0, and says why the larger constant K still fits into (9.8). The main theorem does not use the remark.
3. **The recursion clauses were unbounded in (A4) and bounded in 9.3** (b3). They are now bounded in (A4). §10 says why this costs nothing there.
4. **The rule (∃−) when Γ has no label name** (a3, b4). The rule now allows a new name. The proof of 9.1 gives it the value 0 or **0**.
5. **Lemma 9.6, case 2** (a4). The text applied 9.2 to a conjunction that contains φ. It now uses (∧+) and the false range atom. The same loose phrase "otherwise 9.2 closes" in 9.4 and 9.5 is written out too.
6. **The size of π was not defined** (a5). It is now defined in 9.7 as a number of symbols, with the three bounds that the proof uses.
7. **The number of levels** (b5). §1 now says that the top is not counted.
8. **Letters** (a6, b6). The cost once called g is now ρ. The columns of a retained source are O'→V' everywhere. The numbers e(n) of §3 are now last(n), one column F in 8.5(a) is now T^+, and one action A' in 8.2 is now J'. §0 lists the letters that still have several meanings.

The reports also say what they did not check: the translation of proofs in 10.4 as an actual program, the claims of §12, and the Lean package. Nothing was added on these points. §§12 and 13 say what is missing.
