# The finite subtleties as one cheap sentence

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the sources listed next. Small changes of wording on the same day by another job of the same model, after two reports (§8). Not peer reviewed.

Status: **checked by a second reader** for §§1 to 5 (the lemma of U §12, Theorem 5.1), Theorem 6.1 and Lemma 6.2. Corollaries 6.3 to 6.5: **checked by a second reader, assuming the standard translation of ZFC proofs into ZF proofs**, which is cited and not proved here. There are two reports, both with the verdict "holds as written". Both readers are Claude (claude-opus-5-6), the same model as the writer, so they are not independent.
Report: [summary](../../../reviews/f-finite-subtleties-lemma/summary.md), [report a](../../../reviews/f-finite-subtleties-lemma/review-a.md), [report b](../../../reviews/f-finite-subtleties-lemma/review-b.md). A later attempt to break the claim, which did not succeed: [report c](../../../reviews/f-finite-subtleties-lemma/review-c.md).

Depends on: [the two-copies lower bound for F as one proof in PA](two-copies-uniform-proof.md), called **U** below, §§1 to 11 (checked by a second reader of the same model). Corollaries 6.3 to 6.5 also use the standard translation of ZFC proofs into ZF proofs by way of the constructible sets, which is cited and not proved here.

Made from: U, and [the draft on all finite subtleties](drafts/F-all-finite-subtleties.md), called **S**, with [the summary of its two reports](../../../reviews/2026-12-31-claude-f-lower-finite-subtlety-summary.md). The idea of pairing a label with its second copy, and the set calculation of §4, are those of S. I opened no source outside this repository.

## 0. The question and the answer

U attaches to every table for F a finite game and a theory 𝒜 of cells and labels. Each axiom χ of 𝒜 is *cheap*: the test D^−_χ ("χ is rejected") cannot hold at the start of a long enough chain of columns. U §12 leaves one lemma open:

> Let Θ be the sentence of 𝓛 that says, in the interpreted universe, that every list of every positive finite arity on the smaller height has a stationary homogeneous set. Then D^−_Θ closes at a fixed cost, at a fixed height.

**Answer: the lemma is proved below** (Theorem 5.1). The precise form of Θ is in §4. In short:

**Theorem.** There are fixed numbers e₀ and c₀ such that PA proves: in every table, at every height H ≥ 2e₀+12, D^−_Θ closes at cost c₀.

U §12 expected two difficulties: labels are copied that are named late, and a descent runs along a numerical chain of short columns. Both are met by one change.

* S keeps the pairs (label, copy) as data outside the game, and carries all of them down a chain of columns of height H−1. Here "x' is a second copy of x" is itself a **test** of the game: some older column O and some action P exist that produce x' from x (§1). So it can stand inside a command.
* Then "there is no bad pair of arity i" is one command α(i). The proof of U 9.4 (induction on numbers) never uses that its command comes from a formula. It works for α (§3). Each single step of the descent takes place on a long chain of full columns.
* So the filter (L3) is needed for full columns only. The change of the game that S makes in its §2, and that U §12 repeats for height H−1, is not needed.

What U §12 may claim is said in §6. Two claims of U §12 should be kept apart from the lemma. The claim of U §12 for ZFC does not rest on it, and neither did the claim for Mahlo cardinals. The first rests on the constructible translation, the second on another draft. The lemma gives the second claim in a new way, by 6.5.

### Conventions

All notation is that of U: tables, actions, 𝓜, columns, edges, frames (§§1, 2), tests, commands, K (§4), conditions, realizations, "closes at cost m" (§5), labels, ⪯, G (§6), signs D^±, the number e and ρ=3e+4 (§7), the theory 𝒜 and the rules (§9). H is the height of the frames, s the top level. A superscript or subscript "|_v" means extension to time v. "Passing" is U 4.1. Recall:

* an action J∈𝓜 moves the constants 𝔠,𝔡 together with the frame;
* (4.1) says (X_{v,J})_{w,K}=X_{w,KJ}, and X_{v,J}=X_{v,id} if J fixes every level below the time of X. I write X_{v,J} for the slots and use this all the time;
* U 5.2 (compression): if Γ∪Δ(z) closes at cost m, z new, and [z;Δ] has rank at most H, then Γ gives [z;Δ] at cost m+1. Γ may be any condition, so it may contain any tests, not only signs of formulas;
* the rules (id), (∧+), (∧−), (∃+), (∃−), (cut) of U §9 are proved there from U 5.2 and U 7.2 alone. So they also hold when Γ contains further tests. Likewise U 9.3 to 9.6, since a condition with more requirements closes at the same cost.

Fix e, to be chosen in §5. All formulas whose signs are used have depth at most e. Put

$$r=2e+8,\qquad H\ge 2e+12=r+4 .$$

D^±_φ has rank at most 2e+6=r−2, and G has rank 6≤r−2.

## 1. Being a second copy is a test

Let x⃗=(x₁,…,x_q) and x⃗'=(x'₁,…,x'_q) be tuples of labels at time T₀, q≥0.

**Definition.** Pair(x⃗;x⃗') holds at T_{≤r} if there are levels B_H<O_0<⋯<O_r, an action P∈𝓜 and labels x̄₁,…,x̄_q∈Λ(O_0,𝔠) such that

1. all coordinates of 𝔠 are below O_0, Fix(P,p_𝔠), P(𝔠)=𝔡, and P(O_r)<T_0;
2. for each a=1,…,r there is a witness at position a for (O,T) and one for (P(O),T), on prefixes through a;
3. each x̄_i is fully qualified at O, each x_i lies in cell 𝔠, x_i⪯x̄_i|_{T_0}, and x'_i=(Px̄_i)|_{T_0}.

The pair (O,P) is called an *anchor*. It need not be the pair of copies that the frame carries. By 1.1(b) of U, O_r≤P(O_r)<T_0. The x'_i lie in cell 𝔡.

**Lemma 1.1.** (a) Pair is a test of rank r.
(b) In every frame, Pair(;) with q=0 holds at T^0.
(c) Pair(x⃗;x⃗') implies Pair for every subtuple, the same places being kept on both sides.

*Proof.* (c) is clear. (b) Take O_{≤r} and P from the frame. All clauses are in the definition of a frame: P(O_H)<T^0_0 because P(O)→T^0.

(a) *Raising.* T_r occurs only in clause 2, for a=r, in the form Q(T_{r−1})≤T_r. *Covariance.* Let J∈𝓜 with J(T_r)<s. Take the anchor (J(O),J▷P) and the labels Jx̄_i.

Clause 1: Fix(J▷P,J(p_𝔠)) by U 1.2, and J(p_𝔠)≥p_𝔠>B_H, so J▷P∈𝓜. (J▷P)(J𝔠)=J(P𝔠)=J𝔡, and (J▷P)(J(O_r))=J(P(O_r))<J(T_0).
Clause 2: if Q is a witness at position a for (O,T), then J▷Q is one for (J(O),J(T)), by U 2.1(a), as J(T_a)<s. The same holds for P(O), whose image is J(P(O))=(J▷P)(J(O)).
Clause 3: Jx̄_i is fully qualified at J(O), since G is a test and J(O_6)<s. The relation ⪯ is kept by slots, and J(x̄_i|_{T_0})=(x̄_i)_{J(T_0),J}=(Jx̄_i)|_{J(T_0)}. Finally Jx'_i=(x̄_i)_{J(T_0),JP}=(x̄_i)_{J(T_0),(J▷P)J}=((J▷P)(Jx̄_i))|_{J(T_0)}. ∎

So by U 4.1, Pair passes along edges, like every test.

**Lemma 1.2 (a late label gets a copy).** Let Γ be a condition that contains Pair(x⃗;x⃗'), and a label name z with the requirements G_z and cell(z)=𝔠. Let z' be a new name. If

$$\Gamma\cup\{\mathrm{Pair}(\vec x,z;\vec x',z'),\ G_{z'}\}$$

closes at cost m, then Γ closes at cost m+1.

*Proof.* Suppose Γ has a realization with chain T^0→⋯→T^{m+1}. Let (O,P) be an anchor for Pair at T^0, and E=T^{m+1}. By U 2.1(b), applied to prefixes, T^0→E and clause 2 give witnesses at all positions a≤r for (O,E). (The proof of U 2.1(b) treats one position at a time and uses the edges only through that position.) Let Q be the one at position 7, which is allowed as r≥8:

$$\mathrm{Fix}(Q,O_0),\quad Q(O_i)=E_i\ (i\le 6),\quad Q(E_6)\le E_7<s .$$

Then Q∈𝓜, as O_0>B_H. Further Q(T^m_H)<Q(E_0)≤Q(E_6)<s. So we can cut the realization at T^m and act by Q. By U 5.1 the result is a realization of Γ of height H and length m, with first column Q(T^0) and the values Qx⃗, Qx⃗', Qz and so on. Since the coordinates of 𝔠 are below O_0, Q𝔠=𝔠. The constant 𝔡 becomes Q𝔡.

By the proof of 1.1(a), the anchor (Q(O),Q▷P) shows Pair(Qx⃗;Qx⃗') at Q(T^0). With the same anchor we add z. Put

$$\bar z=z|_{E_0}\in\Lambda(E_0,\mathfrak c)=\Lambda(Q(O_0),Q\mathfrak c),\qquad z'=\bigl((Q\triangleright P)\bar z\bigr)\big|_{Q(T^0_0)} .$$

* z̄ is fully qualified at Q(O): G_z passes from T^0 to E, has rank 6, and Q(O)_i=E_i for i≤6.
* Qz⪯z̄|_{Q(T^0_0)}: first E_0=Q(O_0)<Q(T^0_0). Since Q fixes the coordinates of cell(z)=𝔠, U 6.1 gives Qz⪯z|_{Q(T^0_0)}=z̄|_{Q(T^0_0)}.
* z' makes sense: (Q▷P)(Q(O_0))=Q(P(O_0))<Q(T^0_0).
* G_{z'} holds at Q(T^0): z̄ is fully qualified at Q(O). Act by Q▷P∈𝓜. The image of Q(O_6) is Q(P(O_6))<s. So (Q▷P)z̄ is fully qualified at Q(P(O)), and this passes to Q(T^0) by the witness at position 6 for (Q(P(O)),Q(T^0)).

So the larger condition has a realization of length m. Contradiction. ∎

The label z was arbitrary. It can have been found at the last moment, after the anchor was fixed. This is the "pairing lemma" of S §3, for the test Pair.

## 2. Copies agree on formulas

**Lemma 2.1.** Let φ(t,x⃗,y⃗) be a formula of 𝓛 in which t is a cell variable and 𝔠,𝔡 do not occur. Let Γ contain Pair(x⃗;x⃗'), the full qualification of x⃗, x⃗', y⃗, and the tests y◁𝔠 for the labels and y<𝔠 for the cells in y⃗. Then for each sign ε the condition

$$\Gamma\cup\{D^{\varepsilon}_\varphi(\mathfrak c,\vec x,\vec y),\ D^{-\varepsilon}_\varphi(\mathfrak d,\vec x',\vec y)\}$$

closes at cost ρ+1.

*Proof.* On cells let ⪯ mean equality.

*Step 1.* Let 𝒞 be the command

$$\mathscr C=[\vec v;\ G_{\vec v},\ \vec y\preceq\vec v,\ D^\varepsilon_\varphi(\mathfrak d,\vec x',\vec v)],$$

of rank at most 2e+7=r−1. We get 𝒞 at cost ρ+1. Indeed, for such v⃗, U 7.1 turns D^{−ε}_φ(𝔡,x⃗',y⃗) into D^{−ε}_φ(𝔡,x⃗',v⃗). The two signs close at cost ρ by U 7.2, since 𝔡, x⃗', v⃗ are fully qualified. Use U 5.2.

*Step 2.* Let T=T^{ρ+1}, and suppose all requirements hold at T. Take an anchor (O,P) with labels x̄_i for Pair at T. Let Q be the witness at position r for (O,T): Fix(Q,O_0), Q(O_j)=T_j for j<r, and Q(T_{r−1})≤T_r<s. Put I=Q▷P. Q fixes p_𝔠 and all coordinates of 𝔠 and of cells below 𝔠. So

$$I(\mathfrak c)=I(Q\mathfrak c)=Q(P\mathfrak c)=Q\mathfrak d,\quad \mathrm{Fix}(I,p_{\mathfrak c}),\quad I(T_j)=I(Q(O_j))=Q(P(O_j))\ \ (j<r).$$

In particular I∈𝓜. These levels are visible, since P(O_j)<T_0 and Q(T_0)<s.

*The first sign moves.* Let a≤r−2 be the rank of D^ε_φ. Act by I on the prefix of T through a. So D^ε_φ(Q𝔡,Ix⃗,Iy⃗) holds at Q(P(O)). It passes to Q(T). If a≥1 and D is a witness at position a for (P(O),T), then Q▷D is one for (Q(P(O)),Q(T)), because Q(T_a)≤Q(T_{r−1})<s. And Q(P(O_a))<Q(T_0). If a=0 no witness is needed.

*Comparison of x⃗.* All this is at time Q(T_0). From x_i⪯x̄_i|_{T_0} we get

$$Ix_i\preceq I(\bar x_i|_{T_0})=I(Q\bar x_i)=(\bar x_i)_{I(T_0),IQ}=(\bar x_i)_{I(T_0),QP}.$$

Here x̄_i|_{T_0}=Qx̄_i because Q fixes every level below O_0 and Q(O_0)=T_0, and IQ=QP by U 1.2. The extension of the right side to Q(T_0) is (x̄_i)_{Q(T_0),QP}. This is Q((Px̄_i)|_{T_0})=Qx'_i. So Ix_i⪯Qx'_i at time Q(T_0). Both lie in the cell Q𝔡.

*Comparison of y⃗.* I and Q fix all coordinates of the cells in y⃗ and of the cells of the labels in y⃗, since these lie below p_𝔠<O_0. By U 6.1, Iy⃗⪯y⃗ and Qy⃗⪯y⃗ at time Q(T_0).

*Qualification.* y⃗ itself is fully qualified at Q(T): let Q'=Q▷Q. Then Fix(Q',Q(O_0)), that is Fix(Q',T_0), and Q'(T_j)=Q'(Q(O_j))=Q(Q(O_j))=Q(T_j) for j<r. So Q'∈𝓜, and covariance gives G for y⃗|_{Q(T_0)} at Q(T).

By U 7.1, D^ε_φ(Q𝔡,Qx⃗',y⃗) holds at Q(T). So at Q(T) the tuple v⃗=y⃗ satisfies G_{v⃗}, Qy⃗⪯v⃗ and D^ε_φ(Q𝔡,Qx⃗',v⃗). These are the premises of 𝒞 for the action Q, which is allowed as Q(T_{r−1})<s. This contradicts 𝒞 at T. ∎

For q=0 this is U 9.5, with one comparison less. For the tuple x⃗,x⃗' let

$$\mathrm{Agr}_\varphi:\quad \forall\vec y\,\bigl(\vec y\text{ below }\mathfrak c\ \to\ (\varphi(\mathfrak c,\vec x,\vec y)\leftrightarrow\varphi(\mathfrak d,\vec x',\vec y))\bigr).$$

By the rules and 2.1, {Pair(x⃗;x⃗'), G_{x⃗}, G_{x⃗'}, D^−_{Agr_φ}} closes at cost at most ρ+1+|Agr_φ|.

**Corollary 2.2 (reasoning in 𝒜 with copies).** Let Σ be a finite set of 𝓛-formulas with free variables among u⃗, where the list u⃗ contains x⃗ and x⃗'. Suppose 𝒜 together with finitely many sentences Agr_φ for x⃗,x⃗' refutes Σ. Then there is a fixed number c such that every condition closes at cost c if it contains G_{u⃗}, Pair(x⃗;x⃗') and D^+_σ for all σ∈Σ, provided e bounds the depths of the formulas in one chosen refutation.

*Proof.* Write the refutation in the calculus of U §9. Every used axiom and every Agr_φ enters by a leaf and a cut. The leaves are U 9.3 to 9.6 and the last remark. Every rule costs at most ρ+1. ∎

The number c depends on e and on the refutation. It depends neither on H≥2e+12, nor on the table, nor on the values of the names.

## 3. Induction on numbers for tests

The following is the last part of the proof of U 9.4, for a test that need not come from a formula.

**Lemma 3.1.** Let α(i;q⃗) be a test of rank R with a parameter i for a number, and R+2≤H−1. Put

$$C=[i,j;\ \mathrm{Suc}(i,j),\ \alpha(i;\vec q),\ K\alpha(j;\vec q)] .$$

Let T be an available column, and let n be a number that is present at T_0. Then α(0), Kα(n) and C do not all hold at T.

*Proof.* Suppose they do. By U 3.1 there is a chain T^−=Z^0→Z^1→⋯→Z^n of height H−1 with witnesses in 𝓜. The parameters are extended along it. C has rank R+2≤H−1, so by U 4.1 it holds at every Z^k, and so does α(0). I claim that Kα(n−k) holds at Z^k for k=0,…,n.

For k=0 this is given. Let it hold for k<n and put i=n−k−1. Look at Kα(i), which has rank R+1, on the list (Z^k_0,…,Z^k_R,Z^k_{R+2}). It holds there. Otherwise there is J∈𝓜 with J(Z^k_{R+2})<s and α(i) at J(Z^k). By covariance Kα(i+1) also holds at J(Z^k). The numbers i and i+1 are at most n, so they are present. Since J(Z^k_{R+2})<s, J is one of the actions in C. So i,i+1 violate C at Z^k. Now Z^k_{R+1}<Z^k_{R+2}<Z^{k+1}_0, so U 4.1 passes Kα(i) to Z^{k+1}.

At Z^n both Kα(0) and α(0) hold. Contradiction. ∎

The columns Z^k have height H−1, and no property of labels at such columns is used. In particular two signs of a formula are never compared there. The number n may be much larger than H and than the chain of the frame.

## 4. The set calculation in 𝒜

### 4.1 The two cutoffs

Work in 𝒜, with the interpretation of U §10.1. Let V be the universe of well-founded labels with ~ and ∈*. It satisfies Zermelo set theory Z, with Separation for every 𝓛-formula that is invariant under ~. For a cell t let N_t be the class of sets that are represented by a well-founded label ◁t. I use these facts for t=𝔠 and t=𝔡.

1. *Absoluteness.* For labels ◁t, the relativized notions WF^{(t)}, ~^{(t)}, ∈*^{(t)} agree with WF, ~, ∈*. By U 10.2 every finite list of labels ◁𝔠 lies below some cell c'<𝔠 that is not bottom. The same holds for 𝔡, by (A5) for the formula ∀c₁,c₂<t ∃d<t (c₁<d∧c₂<d): it does not contain 𝔠,𝔡, and U 10.2 proves it for t=𝔠. Here d is not bottom, as it lies above another cell. If x◁t is a member of a bad row s, then {v◁c': v ε s}, with x◁c'<t, contains x and is bad, because members of a label lie in lower cells or are numbers. If Z codes a bisimilarity of x,y◁t, so does its restriction to labels ◁c', with x,y◁c'<t. Every match of members of labels ◁c' is again ◁c'.
2. *N_t is transitive, closed under subsets in V, and a set of V.* Members of x◁t are ◁t. If z⊆x in V and x◁c'<t, then z~{u◁c': u ε x, u∈*z}. The row {u◁t: WF(u)} in the cell t represents N_t. So N_𝔠∈N_𝔡.
3. *Both satisfy ZF.* For N_𝔠 this is U 10.2 and 10.3, with (τ*)^{(𝔠)} for each axiom τ. This sentence has the form θ(𝔠) with θ free of 𝔠,𝔡. So (A5) gives (τ*)^{(𝔡)}.
4. *Codes.* Every subset X of N_t in V is represented by a label in the cell t itself, namely by the row {u◁t: WF(u), u∈*X}. This is (A3) at the cell t.

Let ρ_t be the set of ordinals in N_t. It exists by Separation, and it is an ordinal. It is a limit ordinal above ω, as N_t satisfies ZF. By Foundation ρ_t∉N_t. Put κ=ρ_𝔠 and λ=ρ_𝔡. Since κ⊆N_𝔠∈N_𝔡, we have κ<λ. Every finite subset of ρ_t lies in N_t: it is a subset of β+1, β being its maximum.

### 4.2 Lists and states

For an ordinal ρ and a number m, [ρ]^m is the set of m-element subsets of ρ. An *m-list* on ρ is a function f on [ρ]^m with f(s)⊆b_ρ(s), where b_ρ(s)=min s for s≠∅ and b_ρ(∅)=ρ. A set A⊆ρ is *homogeneous* for f if f(s)∩min(s∪t)=f(t)∩min(s∪t) for all s,t∈[A]^m. For m=0 every set is homogeneous. A set is *stationary* in ρ if it meets every closed unbounded subset ("club") of ρ that exists in V.

A *state* of arity m at t is a pair of a set Y⊆ρ_t, its *reservoir*, and an m-list f on ρ_t. It is coded by the set of all ⟨0,β⟩ with β∈Y and all ⟨1,⟨s,ξ⟩⟩ with s∈[ρ_t]^m and ξ∈f(s). This is a subset of N_t, so it has a code in the cell t. The following are fixed 𝓛-formulas in which 𝔠,𝔡 occur only as shown:

* Mem(x,y): y is well-founded, and y∈*x;
* Valid(t,x,m): x is well-founded and codes a state of arity m at t;
* Full(t,x): every ordinal below ρ_t is in the reservoir of x;
* Bad(t,x,m): Valid(t,x,m), and no subset of the reservoir that is stationary in ρ_t is homogeneous for the list;
* Hit(𝔠,x'): κ is in the reservoir coded by x', that is ⟨0,κ⟩∈*x';
* Section(𝔠,x',z,ℓ): z is valid at 𝔠 with arity ℓ, and its list g satisfies g(s)=f'(s∪{κ}) for all s∈[κ]^ℓ, f'(u) being {ξ: ⟨1,⟨u,ξ⟩⟩∈*x'};
* Update(t,x,z,ℓ): x is valid of arity ℓ+1 with (Y,f), z is valid of arity ℓ with (Z,g), and with ρ=ρ_t
$$Z=\{\beta\in Y:\ \forall s\in[\beta]^\ell\ \ f(s\cup\{\beta\})=g(s)\cap b_\rho(s\cup\{\beta\})\};$$
* Avoid(t,x,w): w codes a club of ρ_t that is disjoint from the reservoir of x.

**The sentence Θ.**

$$\Theta:\quad \neg\exists m\,\exists x\ \bigl(m\text{ is a number},\ m\text{ is not zero},\ \mathrm{cell}(x)=\mathfrak c,\ \mathrm{Full}(\mathfrak c,x),\ \mathrm{Bad}(\mathfrak c,x,m)\bigr).$$

By item 4 of 4.1, every m-list on κ in V has a code with full reservoir in the cell 𝔠. So 𝒜 proves that Θ is equivalent to: *for every positive m∈ω, every m-list on κ has a homogeneous set that is stationary in κ.* This is the sentence described in U §12.

### 4.3 Four facts

In each fact x is paired with x', and so on. The agreement sentences are used for Mem (with y for a label ◁𝔠) and for Valid, Full, Update, Avoid (with y for the arity, if there is one; numbers are ◁𝔠). Write (Y,f) and (Y',f') for the states of x and x'. If x is valid at 𝔠 with arity m, then x' is valid at 𝔡 with arity m. By Mem, the sets X,X' coded by x,x' satisfy X'∩N_𝔠=X. So Y'∩κ=Y, and f'(s)∩κ=f(s) for s∈[κ]^m.

**(4.a) Start.** *𝒜 + Agr for (x;x') proves: if cell(x)=𝔠, Bad(𝔠,x,m) and Full(𝔠,x), then Hit(𝔠,x').* By agreement Full(𝔡,x'), and κ<λ.

**(4.b) Reduction.** *𝒜 + Agr for (x;x') proves: if Suc(ℓ,m), cell(x)=𝔠, Bad(𝔠,x,m) and Hit(𝔠,x'), then there is z with cell(z)=𝔠, Bad(𝔠,z,ℓ), Section(𝔠,x',z,ℓ) and Update(𝔠,x,z,ℓ).*

Put g(s)=f'(s∪{κ}) for s∈[κ]^ℓ. Since x' is valid at 𝔡, g(s)⊆min(s∪{κ})=b_κ(s). So g is an ℓ-list on κ. Define Z by Update and let z be a code of (Z,g) in the cell 𝔠. Only badness is left. Let A⊆Z be stationary in κ and homogeneous for g. I show that A is homogeneous for f, against the badness of x. Let s=s₀∪{β} and t=t₀∪{γ} be in [A]^m, β and γ being their maxima. As β,γ∈Z,
$$f(s)=g(s_0)\cap\min s,\qquad f(t)=g(t_0)\cap\min t .$$
If ℓ>0, then min(s∪t)=min(s₀∪t₀), and below this number g(s₀) and g(t₀) agree. If ℓ=0, both values are restrictions of the single set g(∅), to β and to γ, and they agree below min(β,γ).

**(4.c) The hit is kept.** *𝒜 + Agr for (x,z;x',z') proves: if x,x',z,ℓ,m are as in (4.b), including its conclusions, then Hit(𝔠,z').*

Let (Z',g') be the state of z'. By agreement for Update with the pair (x,z;x',z') and the number ℓ as old parameter, Update(𝔡,x',z',ℓ) holds. Since κ∈Y', it is enough that for every s∈[κ]^ℓ
$$f'(s\cup\{\kappa\})=g'(s)\cap b_\lambda(s\cup\{\kappa\}).$$
The left side is g(s), by Section. If ℓ>0, the bound on the right is min s<κ, and g'(s)⊆min s, so the right side is g'(s)∩κ=g(s). If ℓ=0, the bound is κ, and g'(∅)∩κ=g(∅).

**(4.d) End.** *𝒜 proves: if cell(x)=𝔠 and Bad(𝔠,x,0), then there is w with cell(w)=𝔠 and Avoid(𝔠,x,w). And 𝒜 + Agr for (x,w;x',w') refutes: Avoid(𝔠,x,w) and Hit(𝔠,x').*

For m=0 every subset is homogeneous, so Y is not stationary. A club C of κ that misses Y has a code w in the cell 𝔠. By agreement w' codes a club C' of λ that misses Y', and C'∩κ=C. So C' is unbounded in κ, and κ<λ. Hence κ∈C'. But κ∈Y'.

Only Update crosses between the cutoffs. Section mentions κ and is never copied. In (4.d), Bad(𝔠,x,0) means Bad(𝔠,x,ℓ) for a number ℓ with Zero(ℓ), since 𝓛 has no constant for 0. All four facts are theorems of first-order logic from 𝒜 and finitely many agreement sentences. The arity is a variable in them.

## 5. The lemma

**Choice of constants.** Fix one refutation in the calculus for each of the finitely many uses of 2.2 below. Let e₀ bound the depths of all formulas in them and in Θ. Take e=e₀, r=2e₀+8 and H≥2e₀+12. There is no circle: the refutations mention neither r nor H.

**Theorem 5.1.** There is a fixed number c₀ such that for every table and every H≥2e₀+12, D^−_Θ closes at cost c₀ at height H. PA proves this as one sentence about all tables.

*Proof.* For a number i let Γ_i(x,x') be the list of tests

$$G_x,\ G_{x'},\ \mathrm{cell}(x)=\mathfrak c,\ D^+_{\mathrm{Bad}(\mathfrak c,x,i)},\ D^+_{\mathrm{Hit}(\mathfrak c,x')},\ \mathrm{Pair}(x;x'),$$

of ranks at most r, and let

$$\alpha(i)=[x,x';\ \Gamma_i(x,x')] .$$

This is a test of rank R=r+1. It says that no permitted action leads to a bad state of arity i with a copy that hits. C is as in 3.1. Its rank is r+3≤H−1. "Fixed cost" means a cost that depends on the chosen refutations only.

**(1) α(0) is given by every condition at a fixed cost.** Here α(0) is α(i) for a new number name i with the value 0. The true test Zero(i) is added to the condition, as in U 9.4. The number 0 is present and fully qualified at every time, so this costs nothing. Γ_0(x,x') is Γ_i(x,x') together with Zero(i). By U 5.2 it is enough that Γ_0(x,x') closes at a fixed cost. By (4.d) and 2.2, with D^−_{∃w(cell(w)=𝔠∧Avoid(𝔠,x,w))} it closes at a fixed cost. By (cut) and (∃+) it remains to close Γ_0(x,x') together with a new name w, G_w and D^+ of the matrix. So cell(w)=𝔠 holds. By 1.2 we may add a name w' with G_{w'} and Pair(x,w;x',w'), at the cost of one edge. By (4.d) and 2.2 the result closes at a fixed cost.

**(2) C is given by every condition at a fixed cost.** By U 5.2 it is enough to close {Suc(i,j), α(i), Kα(j)}. For this it is enough that

$$\Gamma'=\{\mathrm{Suc}(i,j),\ \alpha(i)\}\cup\Gamma_j(x,x')$$

closes at a fixed cost c. Then U 5.2 gives α(j) at cost c+1, which Kα(j) excludes. So the three tests close at cost c+1, and C holds at cost c+2 by a second use of U 5.2.

Let Ψ(z) be the conjunction of cell(z)=𝔠, Bad(𝔠,z,i), Section(𝔠,x',z,i) and Update(𝔠,x,z,i). By (4.b) and 2.2, Γ' with D^−_{∃zΨ} closes at a fixed cost. By (cut), (∃+) and (∧+) it remains to close Γ' together with a new name z, G_z and D^+ of the four parts of Ψ. By 1.2 we may add a name z' with G_{z'} and Pair(x,z;x',z'). By (4.c) and 2.2, this with D^−_{Hit(𝔠,z')} closes at a fixed cost. By (cut) it remains to close it with D^+_{Hit(𝔠,z')}. By 1.1(c) we have Pair(z;z'). So all tests of Γ_i(z,z') hold, and α(i) fails. This closes at cost 0.

**(3) D^−_Θ closes at a fixed cost.** By (∃+) and (∧+) we have fully qualified names m,x, where m is a number, with cell(x)=𝔠, D^+_{Full(𝔠,x)} and D^+_{Bad(𝔠,x,m)}. By 1.1(b), Pair(;) holds in every frame at the start, so it may be added to the condition. By 1.2 we may add x' with G_{x'} and Pair(x;x'). By (4.a), 2.2 and (cut) we may add D^+_{Hit(𝔠,x')}. Now Γ_m(x,x') holds. It excludes α(m), so U 5.2 gives Kα(m) at cost 1. By (1) and (2), α(0) and C hold after a fixed number of edges. So there is a column T of the chain, at a fixed place, where α(0), Kα(m) and C hold. The value of m is a number present at T_0. This contradicts 3.1.

*In PA.* The refutations are finitely many fixed objects. The statement of the theorem is a Π⁰₁ sentence: for all tables, base columns, frames of height H≥2e₀+12 and length c₀, and values, D^−_Θ fails. The clause "there is an anchor" in Pair is a search through a finite set that is computed from the table. The only induction on an unbounded number is the one on k in 3.1. It is an induction about one finite table. ∎

**Which numbers are fixed, and which are not.** e₀ and c₀ are fixed by finitely many formal proofs that I have described and not written out. I give no value for them. The arity m is not fixed: it is any number present in the table, and it costs nothing. This is the point of the lemma.

**Why no second height is needed.** S runs the steps of the descent on the chain of columns of height H−1, so it has to compare two signs of a formula there. Here the steps (1), (2), (3) use full columns. On the columns of height H−1 only the three commands α(0), C and Kα are read, by their definition.

## 6. What section 12 of U may claim

**Theorem 6.1 (𝒜+Θ is sound with costs).** Let π be a refutation in the calculus of U §9 that uses axioms of 𝒜, the sentence Θ, and possibly one N_θ with θ∈𝔅. Let n be its size, as in U 9.7. Put

$$\rho=3n+4,\quad H=2\max(n,e_0)+12,\quad m=(n+4)(\rho+3)+c_0,\quad k=H+1+(m+3)(2H+4).$$

If w passes Check_F(k,·), then N_θ occurs in π, and θ(y) holds for some y below the number of levels of w. PA proves this.

*Proof.* As U 9.7 with e=n, which is allowed as H≥2n+12. A leaf D^−_Θ costs at most c₀ by 5.1, as H≥2e₀+12. The labels and the meaning of signs do not depend on the bound e, so the two bounds n and e₀ do not disturb each other. If no y works, the set at each node closes at cost at most n'(ρ+1)+4ρ+10+2n+c₀. For the end this is at most m, since n(ρ+1)+4ρ+10+2n≤(n+4)(ρ+3). By U 2.3 the table carries a frame of height H and length m. ∎

Let **T_∞** be ZFC with the single sentence

$$S:\quad \forall\alpha\ \exists\delta>\alpha\ \ \delta\text{ is }m\text{-subtle for every positive }m\in\omega .$$

A regular uncountable δ is *m-subtle* if for every m-list f on δ and every club C of δ some A⊆C with m+1 elements is homogeneous for f ([definition](../../../definitions/n-ineffable-and-n-subtle.md)).

**Lemma 6.2.** 𝒜+Θ proves that (S^L)^{N_𝔠} holds: the constructible sets in the sense of N_𝔠 satisfy S.

*Proof.* Let M=L^{N_𝔡}. By 4.1, N_𝔡 satisfies ZF, so M is a class of N_𝔡 that satisfies ZFC. κ∈N_𝔡 is an ordinal, so κ∈M. The sets N_𝔠, N_𝔡, M and V have the same natural numbers.

*The list property.* Let m≥1, and let f,C∈M be an m-list on κ and a club of κ in the sense of M. Every finite subset u of κ in V lies in N_𝔡 with an enumeration, by closure under subsets. ZF proves that finite sets of ordinals are constructible, so u∈M. Hence f is an m-list on κ also in V. C is a club of κ in V, as this is a bounded property. By Θ there is in V a homogeneous A⊆κ that is stationary in κ. For β<κ the set C∖(β+1) is a club, so A∩C has elements above β. So A∩C is unbounded in κ. By induction on j≤m+1, A∩C has a subset u with j elements. For j=m+1, u is a finite subset of κ, so u∈M. It is homogeneous for f in V, hence in M. The stationary set A itself need not be in M.

*Regularity.* Argue in M, with m=1. κ>ω is a limit ordinal. Suppose its cofinality μ is less than κ. Take h:μ→κ increasing, continuous and cofinal with h(0)>μ. Its range is a club. Put f({h(ξ)})={ξ}, and f({β})=∅ for other β. This is a list, as ξ<μ<h(ξ). A homogeneous pair h(ξ)<h(η) gives {ξ}={η}∩h(ξ)={η}, so ξ=η. Contradiction. So κ is regular and uncountable in M.

So M satisfies "κ is m-subtle for every positive m". Let α∈N_𝔠 be an ordinal. Then α<κ. So the formula

$$\theta(t;\alpha):\ \text{in }L^{N_t}\text{ there is }\delta>\alpha\text{ that is }m\text{-subtle for every positive }m$$

holds at t=𝔡. It does not contain 𝔠,𝔡, and α has a label ◁𝔠. By (A5) it holds at t=𝔠. ∎

**Corollary 6.3.** There is a primitive recursive function g_∞ such that PA proves: if p codes a proof in T_∞ of a Σ⁰₁ sentence s, and Check_F(g_∞(p),w), then s is true. In particular PA proves that F implies uniform Σ⁰₁ reflection for T_∞.

*Proof, from the standard translation.* A primitive recursive function turns a ZFC proof of a sentence τ into a ZF proof of τ^L, and PA proves that it works. So a T_∞ proof of s gives a ZF proof of S^L→s^L, and s^L↔s is provable in ZF as s is arithmetical. Relativize to N_𝔠, as in U 10.4, and add the one fixed proof of 6.2. This gives a refutation of 𝒜+Θ+N_θ, for s in the form ∃yθ(y). Use 6.1. ∎

**Corollary 6.4.** The same holds for ZFC, with a function g_C. This needs only U 9.7 and the same standard translation. It does not use Θ.

**Corollary 6.5.** The same holds for ZFC with a proper class of Mahlo cardinals.

*Proof.* T_∞ proves this theory. It is enough to show in ZFC: *if κ>ω is 1-subtle and α<κ, there is a Mahlo cardinal β with α<β<κ.*

κ is regular. It is a strong limit: otherwise there are μ<κ and distinct sets A_β⊆μ for μ<β<κ. Put f({β})=A_β for these β, and ∅ for β≤μ. A homogeneous pair β<γ above μ gives A_β=A_γ∩β=A_γ, a contradiction. So κ is inaccessible. The set C of uncountable strong limit cardinals β with α<β<κ is a club of κ. Suppose no β∈C is Mahlo. Let ⟨·,·⟩ be Gödel's pairing of ordinals. Every infinite cardinal is closed under it. For β∈C define f({β})⊆β as follows, and let f({β})=∅ for other β.

* If β is singular, choose h_β:μ_β→β cofinal, with μ_β<β the cofinality of β. Let f({β}) be the set of all ⟨0,⟨μ_β,⟨ξ,h_β(ξ)⟩⟩⟩ with ξ<μ_β.
* If β is regular, it is inaccessible. As it is not Mahlo, choose a club D_β of β that contains no inaccessible cardinal. Let f({β}) be the set of all ⟨1,δ⟩ with δ∈D_β.

Take β<γ in C with f({β})=f({γ})∩β. The set f({β}) is not empty, so β and γ are in the same case. In the first case μ_β=μ_γ, and h_γ(ξ)=h_β(ξ)<β for all ξ<μ_γ. So h_γ is not cofinal in γ. In the second case D_γ∩β=D_β is unbounded in β. So β∈D_γ, and β is not inaccessible. Both are contradictions. ∎

So U §12 may be read as follows. All three claims are of the form "there is g, and PA proves the sentence of the main theorem of U with this theory in place of ZF".

| claim of U §12 | what it rests on now | status, for the proof given here |
|---|---|---|
| ZFC | U 11.1, and the standard translation of ZFC proofs to ZF proofs, cited and not proved here | checked by a second reader, assuming that translation |
| ZFC with a proper class of Mahlo cardinals | 5.1, 6.2, 6.5 and the same translation. Section 7 of the two-copies draft is no longer needed | checked by a second reader, assuming that translation |
| ZFC with a proper class of δ, each subtle in every positive finite degree | 5.1, 6.2 and the same translation | checked by a second reader, assuming that translation |
| the lemma on D^−_Θ | 5.1 | checked by a second reader |

The sentence of U §12 that filter (L3) is needed for columns of height H−1 is true of the argument in S. It is not needed for the lemma.

## 7. What is not shown

* No claim is made that F is true, and no upper bound is given.
* The numbers e₀ and c₀ are not computed. They come from finitely many formal proofs of the facts in 4.3, which are given here as ordinary proofs in Zermelo set theory with two cutoffs, not as refutations in the calculus.
* The primitive recursive translation of ZFC proofs to ZF proofs of the relativized sentences is used as a standard fact. [The audit](reports/F-lower-bound-audit.md), "L3 continued", item 5, sketches it. So 6.3 to 6.5 rest on it. Theorem 5.1, Theorem 6.1 and Lemma 6.2 do not.
* U is used as it stands. Its second readers are the same model as its writer and as the writer of this note. If U §§1 to 10 has an error, this note may fail with it.
* The second run in S §8, with a reservoir of ordinals that themselves satisfy the list property, was not redone in this form. Nor was the draft on iterated ineffability, which restarts the descent at a second height. I do not claim that it can be rewritten with the test Pair.
* Nothing is shown about one set that is homogeneous for all arities at once.
* No Lean file was written or compared, and no computation was made for this note. I know of no table small enough to test 1.2 or 2.1 on a frame.

**Steps to read most carefully.** (1) Lemma 1.1(a), clause 3: the anchor is hidden behind "there is", and its image under J must be the image of the copies. (2) Lemma 1.2: the anchor has height r, the chain has height H, and Q(O) meets the last column in positions 0 to 6 only. This is enough because G has rank 6. (3) Lemma 2.1: the direction of Ix⪯Qx', and that only positions below r of Q(T) are used. (4) Lemma 3.1: the last entry is raised by one position, and no comparison of signs takes place at height H−1. (5) The order of choices at the start of §5. (6) Fact (4.c): Section is used for κ itself and is not copied.

## 8. Changes after review

Two readers read this note, [report a](../../../reviews/f-finite-subtleties-lemma/review-a.md) and [report b](../../../reviews/f-finite-subtleties-lemma/review-b.md). Both are the same model as the writer. Both say "holds as written" and make four remarks on wording. All are met. No theorem, lemma, formula, rank or cost in the argument has changed. In brackets is the number of the remark in its report.

1. **𝓛 has no name for 0** (a2, b1). §4.3 and step (1) of §5 now use a number name with the test Zero.
2. **The second use of U 5.2 in step (2) of §5** (b2). It was only announced. It is now written out, with the cost c+2.
3. **Elements above β in Lemma 6.2** (a3, b3). C∖β can contain β. The text now takes C∖(β+1).
4. **The transfer to 𝔡 in 4.1, item 1** (a4, b4). The formula for (A5) is now named, and it is said why the cell is not bottom.
5. **The names in Corollary 2.2** (a1). The corollary now says that u⃗ contains x⃗ and x⃗'. All uses in §5 have these names fully qualified.

The status lines and the table in §6 were brought up to date. What no reader checked stays as §7 says: the formal refutations behind e₀ and c₀, the translation of ZFC proofs, and any example of a frame.
