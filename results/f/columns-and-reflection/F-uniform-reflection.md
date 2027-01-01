> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-uniform-reflection.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 10 links remapped; working-process wording restated. Not peer reviewed.

# F and the recursive union of the exact reflection bounds

27 December 2026 · Theoretical continuation of [the fixed-pair draft][ESR]

## Results and limits

Write $R(T)$ for uniform arithmetic $\Sigma^0_1$ reflection in the project's proof coding. Let $T_{<\omega}$ be the recursive union of the previous $T_m$, **sharing the three constants**. My proposed improvement is one implication

$$
             \mathrm{PA}+F\ \vdash\ R(T_{<\omega}).                 \tag{1}
$$

This answers the uniformity question in the [earlier summary][old]. It is strictly stronger over PA than each previous $R(T_m)$ if the union is consistent. It does not assert that F proves the existence of a set model in the external universe.

There is also a reason to change the next line of attack. Write $G$ for the precise two-pair set-theoretic input isolated in §2, and $E_{\rm sch}$ for the very simple rank-embedding scheme below. I get

$$
 \mathrm{PA}\ \vdash
 R(G)\ \longleftrightarrow\ R(E_{\rm sch})
       \longleftrightarrow\ R(T_{<\omega}).                         \tag{2}
$$

The proof that $R(E_{\rm sch})$ implies $R(G)$ reconstructs every finite fragment of $G$ inside ranks with Choice. This direction is independent of the forcing argument. It limits arguments using only that input and places **no upper bound on F**. A proof that retains more from the table or its interpretation can be stronger.

Sections 6–7 give two further results. There are strict intermediate benchmarks between (1) and unrestricted exact structural reflection. A single extra definability property of the ambient interpretation would reach the higher of the two. I have not derived that property from F.

**Status.** This is a paper proof conditional on the earlier finite interpretation and collapse-iteration lemmas listed in §§2 and 4. The proof of (1) uses a different order of reflection and forcing from [the previous draft][ESR]. It avoids simultaneous agreement with a prescribed part of a lifted graph. There is no Lean verification or independent referee report for this note.

## 1. The table and the theories

For every $k$ ask for a finite nonempty table with a distinguished $e$ satisfying

$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$

Require $x\le y$ iff $L_x^3(y)=e$ to define a total preorder, where $L_x(y)=x*y$. Write $\delta(x)$ for the level in the quotient order and $x(i)$ for the induced action of $L_x$ on levels. Mark $k$ different levels below $\delta(e)$.

* For every marked $a<b<c$ there is a row $x$ with $\delta(x)=a,\ x(a)=b,\ x(b)=c$.
* For each marked $a<b<c<d$ some such row also satisfies $x(i)<d$ for every level $i<c$. Unmarked levels count. The row can depend on $d$.

This is the original F. In the classical residue table of size 32 delete 1 and mark valuation levels $0,1,2,4$. The four triples in lexicographic order have witnesses $17,13,3,2$. Row 17 also works for the quadruple. This small example illustrates the syntax. Its interval requirement happens to be automatic. In general the interval implies $x^2(i)<d$ for **all** $i<b$, the estimate that lets the proof transport earlier data twice. The [triple-only problem][triple] has a direct construction. The [literature review][lit] compares Van Name's permutative LD-systems, Dougherty's critical subsequences, finite cuts of Laver tables and Hu's interpretation. No new condition on a finite witness is used here.

### Rank notation

Let $D(p,q,t,i)$ mean that $p<q<t$, $p,q$ are inaccessible, and

$$
 V_p\prec V_q\prec V_t,\qquad
 i:V_q\longrightarrow V_t\text{ is elementary},\quad
 \operatorname{crit}(i)=p,\quad i(p)=q,\quad
 \sup i\,''q=t.                                                    \tag{3}
$$

In ZF use the rank sense of strong inaccessibility from [B §5][B], in particular no map from a lower rank is cofinal. All uses of elementarity between sets use satisfaction on all codes. For a list $\Gamma$, agreement on $\Gamma$ always allows all parameter tuples from the smaller rank.

Let $E_n$ be ZFC plus the assertion that there are (3) and an inaccessible $d>t$ with $V_t\prec_{\Sigma_n}V_d$. Let $E_{\rm sch}$ be ZFC plus one such existential axiom for each positive numeral $n$. There are no shared witness constants here. There is a **single formula** $e(n)$ expressing the set test, since both ranks are sets. We will distinguish the scheme from adjoining $\forall n\ge1\,e(n)$.

For clarity, [the definition of $T_m$][ESR] is ZFC with inaccessibles $\kappa<\lambda$ and a normal nonprincipal measure $U$ on $\kappa$ as named constants, with the following requirements.

1. For each $A\subseteq V_\kappa$, for $U$-almost every $p$ there are unboundedly many $s<\lambda$ and maps $i$ witnessing $D(p,\kappa,s,i)$ with $V_s\prec_{\Sigma_m}V_\lambda$ and $i(A\cap V_p)=A$.
2. For each pure class formula $\varphi(B,w)$, consider a rank-$\lambda$ structure $B$ in the class, in a countable language coded on $\omega$. Suppose its domain and full elementary diagram on finite assignments are defined over $V_\lambda$ by a $\Sigma_m$ formula $\psi(x,\kappa,A,z)$ with $w,z\in V_\kappa$. For $U$-almost all $p$ as in 1 with the small parameters and language in $V_p$, the same definition over $V_\kappa$ at $p,A\cap V_p,z$ gives the diagram of a rank-$\kappa$ structure in the class. Each corresponding $i$ restricts to an elementary map of that structure into $B$.

Use the coding in §1 of that draft, including the domain tag and the truth tags for all formula codes. The scheme concerns the outer class formula. Target rank is the rank of the domain.

### A convention about proof transformations

For recursive theories $P,Q$, to prove $R(P)\to R(Q)$ over PA it suffices to give a PA-verifiable procedure sending a $Q$-proof of a halting assertion to a $P$-proof of that same assertion. If one obtains in $P$ a set model of the fragment used, apply proof-line soundness to that fragment and arithmetic absoluteness. For a forced set model, use the forcing theorem and arithmetic absoluteness for set forcing. A nonzero condition suffices. These are transformations of proof codes. No appeal to the soundness of PA is involved.

## 2. What the finite argument supplies

Here is a precise theory $G$ in the language of sets with finitely many constants. Its ambient universe $W$ satisfies Zermelo set theory with full Separation, without Choice. It contains a transitive set $N$ satisfying ZF, with every $W$-subset of any member of $N$ in $N$. The ZF axioms in $N$ can be taken one relativized instance at a time. For the scheme axioms of $W$ and $N$ take the pure languages, allowing ordinary parameters. In $N$ require two instances of (3),

$$
 D(\kappa,\lambda,\theta,j),\qquad
 D(\kappa',\lambda',\theta',j'),\qquad \theta<\kappa'.
$$

Use the following scheme for each pair, displayed for the first. Write $A=V_\kappa,\ B=V_\lambda,\ C=V_\theta$ as computed in $N$. For every pure set formula with any finite tuple $a$ from $A$ require

$$
 \begin{aligned}
 W\models\psi(\kappa,a)&\ \longleftrightarrow\ W\models\psi(\lambda,a),\\
 W\models\chi(x,a)&\ \longleftrightarrow\ W\models\chi(j(x),a)
                                  &&(x\in B).
 \end{aligned}                                                     \tag{4}
$$

Allow coded tuples in the moving argument. The constants for the graphs, the surrounding set $N$, and the heights are **not** extra fixed parameters in the matrices. For ranks in $N$ the hierarchy agrees with $W$ by the subset axiom. Bounded graph, cofinality and set-satisfaction calculations used below agree there too. One can explicitly require the elementary ranks in (3) to satisfy ZF by set satisfaction, since this follows in $N$ from rank-inaccessibility and elementarity.

The import from [B §§2–6,10][B], [the lower audit, L3][audit] and [D §1][D] is

$$
                 \mathrm{PA}+F\vdash R(G).                         \tag{5}
$$

The graph record, the two pairs and the final envelope are fixed in number. The only uniformity in (5) beyond the ordinary translated axioms is applying (4) to a list of matrices from a supplied proof. The paired-input calculation in B §3 compares the two signs for an arbitrary auxiliary formula. Its compression rank is computed from the two signed tests and the prohibition built from them. Translation to labels, variable renaming, formation of the prohibition and taking this maximum are recursions on finite codes. The same comparison used for one matrix works by induction on the input code, and PA takes the maximum over any supplied list. The separate record for bisimilarity remains fixed. The selected arithmetic satisfaction predicate and proof induction are those in the audit. This use of a scheme does not require a truth predicate for $W$ in $W$.

Only the first pair's comparisons and the existence of an inaccessible above its target are needed for the forward proof. I include the second pair's comparisons to make the converse more informative.

## 3. Obtain the smaller map in the ground universe first

**Finite-list lemma.** There is a PA-verifiable procedure that takes a finite list $\Gamma$ of pure formulas and produces a $G$-proof that in $N$ there are $p,r,h$ with

$$
           D(p,\kappa,r,h),\qquad r<\lambda,\qquad
                           V_r\prec_\Gamma B.                     \tag{6}
$$

Here $\Gamma$ can be inserted as a list of relativizations or as a numeral for a finite list tested by set satisfaction.

**Minimum argument.** I give the details underlying the procedure. Let $Y$ be given by a pure formula evaluated in $A,B,C$ with old parameters from $A$. Let $P(y,t)$ be a fixed test in $W$ with old parameters, with $t$ an ordinal. If any $y\in Y^C$ passes anywhere, the smallest passing ordinal is attained by some $y_0\in Y^A$.

In fact, for $\kappa<\xi<\lambda$, $S_\xi=Y^B\cap V_\xi$ lies in $B$, and $j(S_\xi)=Y^C\cap V_{j(\xi)}$. The latter sections cover $Y^C$. Transfer existence of a passing member of a section by the second comparison of (4), then transfer existence on $Y^B$ by the first. Minimize on $Y^A$ by Separation below a given success. With an attainer $y_0$ fixed, the statement that every success on $Y^{V_u}$ is at least the first success for $y_0$ transfers from $\kappa$ to $\lambda$. Apply this dominance statement to each $S_\xi$ and transfer to $j(S_\xi)$ by (4). This proves the claim.

That minimum cannot be $\theta$. Indeed $\operatorname{cf}^W(\theta)=\lambda$ by (3) and subset agreement. If the minimum were $\theta$, the formula saying that the first success for $y_0$ has cofinality $u$ would distinguish $\lambda$ from $\kappa$. Consequently, if there is no success before $\theta$ on $Y^C$, there is none at $\theta$ either. Moreover there is an initial interval containing $\theta$ with no success on $Y^C$, defined from old parameters alone. Use all ordinals if there is no success, or stop strictly before the first success for $y_0$.

**Generate representatives.** For each $\gamma\in\Gamma$ generate a pure ambient formula $\gamma^*(x,a)$ with new old-parameter slots. Prove that some values of the slots make it agree with $\gamma$ in $C$ on every input there. At atoms and Boolean operations use the corresponding formula and concatenate any parameter lists. At $\gamma(y)=\exists x\,\tau(x,y)$, given a representative for $\tau$, take

$$
 Y^C=\{y\in C:C\models\neg\gamma(y)\},\qquad
 P(y,t)\equiv \exists x\in V_t\ \tau^*(x,y,a).
$$

Require an actual rank hierarchy in the definition of the test. There is no success before $\theta$. Use the interval just proved and let $\gamma^*$ ask for a success in it. The interval is written with a flag and a possible old attainer as variables. This produces one formula independently of which case occurs. A positive tuple has a witness below $\theta$ and a negative tuple has no witness in the interval. At every use the previous parameters are bound existentially in the **proof** and then held fixed while choosing new ones. There is no need to compute their values.

**First reflection.** In the evaluating universe consider the class $Y$ of pairs $(u,v)$ with no $D(u,v,s,k)$ having $V_s$ agree on $\Gamma$ with that universe. This is a finite conjunction of ordinary relativizations inside the existential test. In the ambient success test at height $s$ require (3) and agreement of $V_s$ with the generated representatives on every tuple in $V_s$. For $s<\theta$ this is impossible on $Y^C$, since the witnesses and their bounded tests are available in $C$. At $\theta$ the original $j$ passes for $(\kappa,\lambda)$. The minimum argument excludes membership of that pair in $Y^C$. Thus $C$ contains a map with domain $B$, critical point $\kappa$, image $\lambda$ and target agreeing with $C$ on $\Gamma$.

**Second reflection.** In $C$ the preceding existence assertion with the critical point existentially quantified and the domain height $\lambda$ free is a pure formula. Apply $j:B\to C$ backwards, using $j(\kappa)=\lambda$. The result is exactly (6). All its data are in $B$, including the graph. This step puts the smaller master entirely below the regular stage $\lambda$.

**Uniformity.** The minimum proof is a fixed derivation template with two formula inputs $Y,P$. It writes the needed instances of (4), all without extra constants in their matrices. To generate the proof for $\Gamma$, traverse subformulas in postorder, append the Boolean or existential derivation at each step, then use the template once more on the missing-pair formula. Set-satisfaction equivalences with a supplied relativization are generated by the same syntax recursion. Fresh variable indices, flags, argument lists and formula codes are obtained by primitive recursion. PA proves by induction on the traversal that the generated lines have the indicated conclusions and valid justifications. In particular the interval construction increases formula size and proof length, without requiring a PA definition of truth for those formulas.

## 4. From (6) to reflection for the embedding scheme

Fix a positive input numeral $n$. The following produces a $G$-derivation of the required arithmetic soundness for $E_n$. I spell out which forcing arguments are used because the cofinal target $r$ is singular.

**Inputs from the earlier forcing proofs.** Work in $N$. Use $X=V_{g(\theta)}$, where $g(u)$ is the first rank-inaccessible above $u+\omega$, as in [D §10.3][D]. There is one above $\theta+\omega$ by the second pair. There are unboundedly many below $\theta$ by the lower elementary inclusions and the two inaccessibles. Use the parameter-free iteration of [B §8.1][B] and [Hu §§15–16][Hu]. I import the following assertions.

* [D §§2–3][D] give the successor dependent choice bounds and agreement of the iteration of $C$ with that in $X$ below $\theta$, and the tail bounds through $\theta$. The minimum argument uses a fixed ambient failure test for dependent choice on ground ranks. Its hypotheses are (3)–(4) and the stated bounds on $g$. The full graph of $j$ lies in $X$.
* [D §§4–4.1][D] give the master for $j$ with empty prefix through $\lambda$, the lift and stabilization. With $M_a=V_a^{X[G_\theta]}$, below this master $M_\theta$ satisfies ZFC, $\kappa,\lambda$ remain inaccessible and $M_\kappa\prec M_\lambda\prec M_\theta$. Each condition of the prefix at $\lambda$ can be spliced in before the master.
* [D §8.1][D] and [the previous referee report §2][ref] give weak homogeneity fixing a prescribed prefix, with automorphisms commuting with restrictions. At a singular endpoint, for sentences on bounded names about the resulting rank, a decision projects to any prefix containing those names. The collection of bounded-name values is invariant under these automorphisms, because translation and inverse translation preserve the stages and the bounded ground ranks of names.

**Choose the list before applying (6).** Let $\sigma_n$ be a universal partial truth formula for $\Sigma_n$ formulas with formula code and assignment as inputs. Use the forcing translations of $\sigma_n$ and $\neg\sigma_n$ on bounded conditions and bounded names, together with the fixed formulas defining the iteration and its stage data, for $\Gamma$. Include the formula specifying the unique initial recursion through a given stage. The elementary inclusions give agreement below $\lambda$ between $B$ and $C$. Since $V_r$ models ZF and agrees with $B$ on the chosen stage formulas, its computation below $r$ agrees with the actual iteration. Existence of the recursion at each lower stage also follows by elementarity of $h$ from $V_\kappa$. The increasing stage heights are cofinal in $r$ and stay below it. The cofinal image of $\kappa$ witnesses singularity of $r$ in $X$, so $Q_r$ is an inverse limit.

**Splice the two master conditions.** Apply the same master lemma to $h:V_\kappa\to V_r$ inside $X$. For the direct limits $\kappa<\rho<r$, the support bounds on the images of conditions in $Q_\kappa\subseteq V_\kappa$ are jointly bounded below $\rho$ by its rank-inaccessibility. At $\kappa\le\tau<r$ choose $\xi<\kappa$ with $\tau<h(\xi)$. The image coordinate depends on the restriction to $Q_\xi$, which has size below $\kappa$ after the collapse before $\kappa$. The prefix at $\kappa$ of $h(q)$ is $h(q\upharpoonright p)=q\upharpoonright p$ for $q$ in the source generic, since the direct limit at $p$ puts that restriction in $V_p$. These are the two size tests and the prefix check of D §4. They give a master at $r$ for $h$, with no support restriction at the top inverse limit.

Pad this condition to $\lambda$ and splice it before the master for $j$. Since $r<\lambda$ this is a bounded support at the direct limit. Both lifts now hold in a single extension. At $r$ the stabilization proof of D §4.1 gives size below $r$ for each lower rank, and a cofinal elementary lift $H:M_\kappa\to M_r$ with critical point $p$ and $H(p)=\kappa$. These ranks are unchanged by the later tail. The induction uses the size bound on each lower rank and the absence of new sequences shorter than the tail closure bound. The graph of $H$ has rank below $\lambda$. In particular it belongs to $M_\theta$. The two masters occupy consecutive parts of the iteration, with the first one ending at $r$ strictly before the second starts at $\lambda$.

**Transfer the list.** Here are the required details of [the singular forcing translation][ESR]. At $h_0=r,\lambda$, a bounded name comes from a stage below $h_0$ and belongs to the ground $V_{h_0}$. Bounded conditions come from such stages by padding. Every member of the extension rank has a bounded name value. At $r$ this holds below the smaller master by cofinal stabilization, and hence at the top by the invariance and homogeneity just stated. At $\lambda$ use regular direct-limit stabilization. On bounded parameters the syntactic translation uses common-stage atomic forcing, conjunction componentwise, no stronger bounded condition forcing the subformula for negation, and density among bounded conditions of subformula instances on bounded names for the existential clause.

To verify the last two clauses, a full decision of a subformula projects to a stage above the original bounded condition and the parameter stages. For an existential choose a witness name locally below a further condition by coverage and the forcing theorem, then project above its stage too. In the reverse direction project a full decision of failure of the existential. These give the two density implications. This argument never assumes that bounded conditions are dense in $Q_r$.

Take a tuple from $M_r$. In the projected generic a full decision about that tuple projects to a bounded decision. Agreement (6) on the corresponding translation gives the same decision at $\lambda$. Including both signs gives
$$
                            M_r\prec_{\Sigma_n} M_\lambda .
$$
We have obtained $E_n$ in $M_\theta$ with the four ordinals $p,\kappa,r,\lambda$. The elementary inclusions in (3) follow also by restriction and transfer through the lift. The argument used no outer class scheme or prescribed graph restriction.

**Why the proof is uniform in $n$.** Fix the proof system once. Form partial truth by a bounded truth base followed by the finite recursion on alternating quantifier blocks. Equivalently one uses the ordinary syntactic normalization with the associated ZF proofs. At the successor step an existential block quantifies over an assignment for that block, and complementation handles the other polarity. The recursion produces a proof of agreement with set satisfaction on codes of the indicated complexity when the evaluating universe is a set rank satisfying ZF. This proof uses the satisfaction clauses and induction on the bounded syntax and the blocks, including the assignment and substitution operations. Thus PA can verify the output proof checker by induction on $n$. It need never verify the *truth* of a variable-complexity assertion about the universe.

The forcing translation is a second recursion on syntax with the four clauses above. At each node append the corresponding forcing proof with the child proofs as premises. All tests for iteration, stabilization, projection and name coverage are fixed. One may equivalently prove the induction on codes for the two **set** ranks and their set forcings inside $N$. Apply the generator of §3 to the resulting ground formulas. The remaining master and proof-soundness derivations are fixed templates. In particular the finite list in §3 is produced before the choice of $r$.

Given an $E_{\rm sch}$-proof, take the greatest degree it uses, or 1 for an empty list. The one witness to $E_n$ verifies all lower degrees by inclusion of the formula classes, with proofs obtained by syntax induction. Apply soundness to that finite proof in the forced rank and return the same arithmetic conclusion to $N$ and $W$. The bottom arithmetic is common to the transitive ranks, and its agreement for the input code can equally be checked by the usual induction on bounded formulas. This proves

$$
                   \mathrm{PA}\vdash R(G)\to R(E_{\rm sch}).       \tag{7}
$$

This use of the maximum degree has content because we have supplied the uniform proof construction. Taking a maximum in an externally indexed family of informal theorems alone would not establish (7).

## 5. Equivalence and the limitation of the two-pair argument

### The embedding scheme covers the recursive union

For use with variable proof codes it helps to isolate a uniform version of [the adjacent-level proof][ESR]. There is a computable bound $b(m)$ with a PA-verifiable proof generator such that $E_{b(m)}$ gives a rank model of $T_m$ and all the smaller degrees with the same constants. For the sharper bound $m+1$ see [the previous argument §6.1][ESR], using the $\Pi_m$ definition of $C^{(m)}$ in [Bagaria][Bag]. No sharp complexity estimate is needed here.

In detail, write a formula asking for a cofinal elementary map as in (3) with specified critical point and first image, extending a supplied bounded graph, with height above a bound and with its target correct at degree $m$ relative to the evaluating universe. Use $\sigma_m$ for the last test. Choose $b(m)$ above the syntactic complexity of this formula and its negation, for instance by counting all quantifiers after ordinary prenex conversion and adding two. Verification of the conversion and of the partial truth test uses the recursions in §4.

Take $D(p,q,t,i)$ with $V_t\prec_{\Sigma_{b(m)}}V_d$ as in $E_{b(m)}$. Each $i|V_a$ for $a<q$ belongs to $V_t$ by bounded image rank. In $V_d$ the original $i$ answers each request with bound below $t$. Reflect to $V_t$. This gives arbitrarily high internal maps with the desired bounded agreement and degree $m$ relative to $V_t$.

For completeness, in $V_t$ take the constants $p,q$ and $U=\{Z\subseteq p:p\in i(Z)\}$. For $A\subseteq V_p$, form the set of acceptable smaller critical points in $V_q$ by using partial truth for correctness relative to $V_q$. The image test at $p$ in $V_t$ holds because $i(A)\cap V_p=A$ and an internal map agreeing on $A$ sends it to $i(A)$. This gives clause 1 of $T_m$. For clause 2, in $V_q$ decode the source diagram at each index, returning an invalidity flag if necessary. At $p$ in its image one obtains the actual target. The sets testing validity and the class formula therefore have measure one, and $V_q\prec V_t$ transfers class membership. The internal maps of clause 1 preserve the diagram by correctness on the one defining formula. Domain and assignment tags then give the elementary embedding. For a supplied scheme code, class membership is tested by satisfaction on ranks. Thus the argument covers every class code, and also every smaller degree, by one set-satisfaction computation. This is the calculation of [§2 of the previous draft][ESR].

Taking the greatest degree of a supplied $T_{<\omega}$-proof proves $R(E_{\rm sch})\to R(T_{<\omega})$ over PA. Conversely $T_n$ immediately implies $E_n$ by the empty predicate. This also gives an elementary proof translation in the opposite direction.

### Reconstructing the ambient input

Here is the important converse. Let $\Delta$ be the finite list of pure comparison matrices occurring in a given $G$-proof, for either pair. Let $L_\Delta$ be the pure sentence saying there is a configuration (3) whose target agrees with the evaluating universe on $\Delta$. Write this as a finite conjunction of relativizations on all tuples. Choose $m$ covering both $\Delta$ and $L_\Delta$ with their negations, by the same crude syntactic bound as before. Work in $E_m$ with $D(p,q,t,i)$ and $V_t\prec_{\Sigma_m}V_d$.

1. Set $W=V_t$. It satisfies ZFC. The sentence $L_\Delta$ is true in $V_d$, witnessed by $i$. It transfers to $W$. In fact, keeping $p,q$ as parameters, reflect the existential statement with these fixed, having included its matrix in the complexity bound. We obtain in $W$ an **upper** configuration with critical point $p$, first image $q$ and target height $u<t$ agreeing with $W$ on $\Delta$.
2. Since $V_p\prec W$, the parameter-free $L_\Delta$ holds in $V_p$. This yields a **lower** configuration with target height below $p$ agreeing on $\Delta$ with $V_p$ and hence with $W$. All lower set tests are absolute.
3. There are unboundedly many inaccessibles in $W$. For each bound below $p$, use $p$ in $V_q$ to reflect the existence of a higher inaccessible to $V_p$. Transfer the resulting unboundedness sentence to $W$. Take $N=V_\eta$ for an inaccessible $\eta$ in $W$ above $u+\omega$. Both graphs belong to $N$, and every subset in $W$ of a member of $N$ lies in $N$.
4. For either configuration write $l:V_v\to V_w$ for its map. For $\chi\in\Delta$ and a tuple in $V_v$, truth in $W$ agrees with $V_w$ by construction, then with $V_v$ by the elementary inclusion. Transfer by $l$ to $V_w$ on the image tuple and back to $W$ by agreement. This gives (4) on exactly the needed formulas, including the ordinal comparison since $l(\operatorname{crit}(l))=v$.

Selecting formulas from a proof, generating $L_\Delta$ with and without the first two parameters fixed, choosing the bound and verifying the relativizations are primitive recursive operations with PA proofs of correctness. The rank $W$ therefore supplies a proof of the same arithmetic conclusion in $E_{\rm sch}$. This gives $R(E_{\rm sch})\to R(G)$. Together with (5), (7) and the previous subsection it proves (1)–(2).

The reconstruction also covers any fixed finite number of separated pairs. Iterate step 2 inside the lowest critical rank, using elementarity each time, and keep the outer $N$.

### What is ruled out

For each $m$, $T_{<\omega}$ proves $R(T_m)$ by a sufficiently high degree. If PA proved $R(T_m)\to R(T_{<\omega})$, the union would prove its own consistency. Thus (1) strictly improves each old fixed-degree bound assuming consistency of the union.

More generally, if a recursive extension $S$ of ordinary set theory proves $R(T_{<\omega})$, then $S$ proves $R(G)$ by (2). If $S$ is consistent, PA cannot prove $R(G)\to R(S)$. In particular, a proof through (5) that uses **only** $R(G)$ over PA cannot reach the next benchmarks below. Nor can $G$ prove those reflection conclusions, since a fixed proof of such a conclusion in $G$ would give the implication by translating individual halting proofs.

This limitation is about a specified input. It does not cover the full auxiliary language, the numerical realization of selected requirements, new interactions of the rows, or any other information from F that has been discarded in passing to $R(G)$.

## 6. Locating the next gap below unrestricted ESR

Use three theories over ZFC.

* $D_\omega$ adds the **one sentence** $\forall n\ge1\,e(n)$ of §1. The ranks and maps may vary with $n$.
* $E_{\rm full}$ adds the existence of inaccessibles $q<d$ and an elementary $u:V_q\to V_d$ with $u(\operatorname{crit}(u))=q$.
* $T_{\rm ESR}$ adds the existence of some pair satisfying unrestricted $\Pi_1$-ESR in the sense of [Bagaria and Lücke][BL]. The class formula has the prescribed complexity, with no extra restriction on the target's diagram.

I get the following comparisons. The theory on the left of each turnstile proves arithmetic reflection for the theory to its right.

$$
 \begin{aligned}
 T_{\rm ESR}&\vdash R(E_{\rm full}),\\
 E_{\rm full}&\vdash R(D_\omega),\\
 D_\omega&\vdash R(T_{<\omega}).
 \end{aligned}                                                     \tag{8}
$$

Each gives a strict comparison of reflection principles over PA if the stronger theory is consistent.

**Last line.** Given an arbitrary proof code inside $D_\omega$, take its greatest degree $m$ and apply $e(b(m))$. Use §5 on set ranks. The recursion for the formula code asking for correctness at degree $m$ and the satisfaction check of that code can be carried out inside ZFC for all $m$, since both ranks are sets. Thus we get a rank satisfying the fragment used by the proof. This use of a variable $m$ is precisely what the scheme does not directly permit.

**Middle line.** Put $p=\operatorname{crit}(u)$ and $t=\sup u\,''q$. Regularity gives $q<t<d$. Inaccessibility of $p$ follows from the measure derived at $p$, using the subsets and sequences in $V_q$. To see $V_t\prec V_d$, for every formula and $\alpha<q$ bound in $V_q$ the least witness ranks on all inputs from $V_\alpha$ by one $\beta<q$. Transfer the resulting witness-bounding formula by $u$. Any parameter tuple in $V_{u(\alpha)}$ with a witness in $V_d$ has one in $V_{u(\beta)}$. The operation on formula codes is recursive and the ranks are sets. Tarski–Vaught applies to their union. Restricting the codomain gives (3), including $V_p\prec V_q$ by restriction to the critical rank and $V_q\prec V_t$ by transfer.

The rank-model construction of §5 now works for every internal degree with the same final rank $V_t$. Full elementarity transfers each coded request from $V_d$ to $V_t$. It follows that $V_t$ satisfies $e(n)$ for every $n$ of its own $\omega$, with top rank $q$, by taking the empty predicate in clause 1. Thus $V_t\models D_\omega$. Equivalently, reflect a request for a degree-$n$ map in $V_t$ once more by the cofinal map $V_q\to V_t$ to get the witness below $q$. All the truth recursions here are on sets.

**First line.** By [corrected Theorem 1.7(ii),(v) and Definition 1.6][BL], take the least lower cardinal for unrestricted $\Pi_1$-ESR and pass to a weakly parametrically 1-exact cardinal $q$ for some $d$. We need no preservation of the original pair. Both are inaccessible. Take one resulting map

$$
 j:M\to H_\tau,\qquad V_q\cup\{q\}\subseteq M,\quad
 M\ {\rm transitive},\quad \tau>\beth_d,\quad
 j(q)=d,\quad j(p)=q,\quad p=\operatorname{crit}(j).
$$

The hierarchy and satisfaction data through $d$ are in $H_\tau$ by size. Reflect their existence to $M$. All powers at stages below $q$ are correct by transitivity and $V_q\subseteq M$, and the last union yields the actual $V_q$ **as a member** of $M$. Finite assignments and satisfaction tables are correct by recursion. Thus $u=j|V_q:V_q\to V_d$ is elementary.

One extra reflection is useful. The graph of $u$ itself is in $H_\tau$ by size and bounded image rank. In $H_\tau$ the assertion “there exists an elementary map from the rank at $q$ to the rank at $d$ sending its critical point to $q$” is true. Transfer this assertion with the two parameters $j(p),j(q)$ back into $M$. Its witness is an actual elementary map $v:V_p\to V_q$ sending its critical point to $p$, by the correctness of the two set ranks just checked. The critical point $p$ of $j$ is inaccessible by the measure derived from $u$. All the data of $v$ are in $V_d$. Therefore $V_d\models E_{\rm full}$, giving the first line. This step needs no inaccessible above $d$.

For orientation, [Bagaria–Lücke, Corollary 8.5][BL] puts reflection for the unrestricted benchmark below a huge cardinal. Their Lemma 8.1 uses the same shape of rank map as $E_{\rm full}$ to obtain almost hugeness. The additional comparison here uses the height of its cofinal restriction and the extra reflection in $H_\tau$.

The nearest new target is therefore $R(D_\omega)$. It would already suffice to obtain, in the forced rank model, embeddings of arbitrarily high **internal** finite correctness, allowing different maps at different degrees. Requiring one fully elementary map between the inaccessible ranks costs another step by (8).

## 7. A sufficient condition for reaching the full rank map

This section is **conditional**. It identifies a way of retaining more than (5). It is also a check on what is missing in the finite-list proof.

Suppose, in addition to $G$, there is a **fixed pure $W$-formula**, with parameters in $A$, uniquely defining an ordinal $\rho$ with
$$
                     \theta<\rho,\qquad V_{\rho+\omega}\in N.       \tag{9}
$$
The choice of formula is external and fixed in this implication. In particular the mere existence of $\kappa'>\theta$ does not establish (9). The theory obtained by adding (9) for a given definition to $G$ proves $R(E_{\rm full})$ by the argument below. Section 7.2 gives a weaker sufficient condition on ordinals below $\kappa$. This condition concerns the infinite interpretation only.

### 7.1. Representing the whole truth predicate on $C$

The purpose of (9) is to put one **set** around the recursive calculation from §3. Let $L=V_\rho$. Every candidate truth predicate we construct will be a subset of the set of syntax and finite-assignment pairs on $L$. Formula codes and assignments can be tagged and handled on products separately. At arguments in $C$ we require the answer for $C$.

Start with atomic truth. At stage $n+1$ extend the previous table through the next syntactic depth, keeping earlier answers. Negation and conjunction use the previous table. For all existential codes of the new depth at once, call $y$ the code and the assignment of its remaining variables. Let $P_n(y,t)$ say that for some witness in $V_t$ the previous table accepts the immediate subformula, restricting $t<\rho$. It is enough to choose a cutoff for the accepting witnesses so that no false tuple of $C$ is newly accepted. A flag will mean use all $t<\rho$. Otherwise store a nonempty set of old false tuples with the same first success, and stop strictly before it.

Here is why the construction works for **internal** depths. For each $n$ the class of false tuples of the designated depth in a rank $V_u$ is given by **set satisfaction in $V_u$** in the surrounding model. In $B$ take the section below $\xi<\lambda$ as a set, computed in $N$ using satisfaction for $B$. The section has bounded rank so belongs to $B$. Its image must be the corresponding section for $C$. This last assertion requires care. One cannot apply $j$ to the whole satisfaction predicate of $B$.

Instead fix the single depth $n+1$ during the argument. There is a recursive function of $n$ producing a pure formula evaluating all codes up to that depth over the evaluating universe. It is obtained by the atomic base and one more layer of compositional clauses at each stage, with finite assignments as inputs. In $N$, by induction on $n$ and set satisfaction for $A,B,C$, its code evaluated in each rank is correct for that depth. Apply the **full set elementarity** of $j$ to the code defining the section in $B$, with $\xi$ as parameter. The formula code is allowed to vary internally. This proves the image claim. It uses no variable-code instance of (4).

Now the minimum argument of §3 applies uniformly. The **ambient** formulas in (4) are fixed. They use the code $n$, the sequence of earlier choices and the parameters defining $L$ as old inputs. To pass from $B$ to $A$ or compare dominance, the ambient formula uses set satisfaction for the supplied $V_u$. To pass from a section to its image, it uses the supplied section as a set. The earlier table is reconstructed by the same bounded recursion on $L$ from the supplied sequence. If any false tuple of $C$ succeeds below $\rho$, the least success is attained on an old tuple, and cannot be $\theta$. Induction on the previous table gives no success below $\theta$. Thus the new cutoff is strictly above $\theta$ or the flag works.

For precision about conducting induction in ZF, define the sequence in $N$ with the **set** $L$ as parameter. At a step with successes on false tuples of $C$, use the first success and take all old attainers of the least possible rank. This set belongs to $A$ by bounded rank. Use a flag when there are none, with a default value for any failed step. The test that the default is never needed is a set assertion in $N$. The minimum argument, with its fixed comparison instances, proves its inductive step for any valid prefix, since reconstruction from an old prefix agrees in $W$ and $N$ by the bounded recursion. Thus one can apply induction in $N$ without using any $W$-predicate in its induction scheme. No sequence of arbitrary choices is needed.

The entire $\omega$-sequence of flags and attainer sets belongs to $A$, by rank-inaccessibility of $\kappa$ in $N$. In $W$ reconstruct the tables using only this old sequence and the fixed definition of $L$. The tables and sequence of tables exist in $N$ and their bounded recursion is absolute. The resulting single old-parameter predicate $P$ agrees with $\mathrm{Sat}_C$ on all codes and assignments in $C$. Nothing asserts that the answers on arbitrary assignments in $L$ give truth for $L$.

### 7.2. A weaker sufficient test on ordinals below the first critical point

In fact, to continue it suffices to have a fixed pure $W$-formula $Z(\alpha,a)$, with $a\in A$, such that

$$
 \{\alpha<\kappa:W\models Z(\alpha,a)\}
 \quad\text{is unbounded in }\kappa\text{ and consists of }
                         \alpha\text{ with }V_\alpha\prec A.       \tag{10}
$$

Thus the additional data could be a test on **ordinals alone**. It need not mention the second pair or supply new embeddings. Equivalently, it would suffice if for each internal $n$ all sufficiently late members below $\kappa$ were correct through degree $n$. The least thresholds are computed in $N$ from the set cut out below $\kappa$ by Separation and subset agreement. Their countable supremum is below $\kappa$, so one old ordinal parameter discards the initial segment.

To prove sufficiency, define $P$ on a formula code and assignment by looking in $W$ for the **first** ordinal passing $Z$ large enough to contain the assignment and using satisfaction at that rank. On inputs in $A$ the first such ordinal is below $\kappa$, so this gives $\mathrm{Sat}_A$. The first comparison of (4) transfers the assertion of agreement with set satisfaction at the moving rank to $B$. In particular $P$ is used as a fixed ambient formula, never with $\kappa$ held fixed as an extra parameter.

For $\xi<\lambda$ the table on codes and tuples in $V_\xi$ obtained by restricting $\mathrm{Sat}_B$ belongs to $B$. Its $j$-image is the corresponding restriction of $\mathrm{Sat}_C$. To see this, fix an arbitrary internal formula code and take the slice for that code. Its definition in $B$ is obtained by relativizing the input tuples to $V_\xi$ and using the formula itself with a coded assignment. The syntactic operation and its correctness for the two set structures are uniform. Transfer by $j$, which fixes all the codes. As taking a slice commutes with $j$, this gives the entire image table. On the other hand (4) for the **fixed** definition of $P$ identifies this image with $P$ restricted at $j(\xi)$. The image ranks are cofinal, so $P$ represents $\mathrm{Sat}_C$.

The same proof works if the predicate in (10) is supplied by a richer interpretation, provided the comparisons (4) hold for the expanded formulas used here and the required subsets of sets can be formed and restricted to $N$. For a test on auxiliary labels one would have to verify independence of the chosen representatives as well. This formulation lets one look for information discarded in the passage to pure sets.

Conversely a single such $P$ gives (10) by asking whether the set satisfaction table of $V_\alpha$ agrees with $P$ on all its inputs. The reflecting ranks are unbounded by closing under witness-rank bounds for all formula codes below the inaccessible $\kappa$. In particular §7.1 implies (10). This equivalence explains the strength of choosing the class by an old-parameter formula. The unbounded set itself already exists in $N$, with $\kappa$ as a parameter.

### 7.3. Full agreement inside the target

Starting from either (9) or (10), we now have one ambient definition of $P$ with old parameters. By $A\prec B\prec C$, the restriction of $P$ to each smaller rank gives its own satisfaction predicate. We need $j$ to preserve formulas **about** this predicate, including quantification. For each $\alpha<\lambda$, apply (4) to the assertion that a supplied set is the restriction of $P$ to codes and assignments in $V_\alpha$. The set has bounded rank in $B$. Its image is the actual restriction at $j(\alpha)$. Thus the expanded rank structures on $V_\alpha$ and $V_{j(\alpha)}$ are linked by the restriction of $j$ elementarily, using set satisfaction for the expanded structures in higher ranks.

In $N$ bound the least witness ranks for each expanded formula on each input rank below $\lambda$, using rank-inaccessibility of $\lambda$ and the set $\mathrm{Sat}_B$. Iterating the bounds through $\omega$ and taking a supremum gives cofinally many reflecting ranks for any fixed finite list closed under subformulas. Agreement of two such ranks transfers to the corresponding image ranks by the preceding bounded restrictions. Their union is $C$ with the predicate $\mathrm{Sat}_C$. Induction on the list gives
$$
           j:(B,\mathrm{Sat}_B)\longrightarrow(C,\mathrm{Sat}_C)
                   \quad\text{elementary}.
$$
Alternatively, for the first inclusion of the expanded ranks one can use (4) directly with $P$ relativized to the rank at the moving ordinal. All restrictions here use ordinary finite-tuple coding.

Run §3's first reflection with the expanded formula for a pair admitting no map whose target agrees with the whole truth predicate of the evaluating rank. Its sections transfer by the expanded elementarity just proved. The ambient test compares a candidate rank's satisfaction with $P$ on all its tuples. At $\theta$ the test passes, and at a lower height it gives exactly full agreement with $C$. In applying the minimum argument, form the sections using expanded satisfaction in $N$. Expanded elementarity gives their images. In the ambient comparisons relativize the lower expanded ranks using $P$ as the predicate on their domains. Thus the minimum argument applies with fixed formulas. Reflect the resulting existence assertion back by the expanded $j$ as in (6). This yields
$$
                  D(p,\kappa,r,h),\qquad V_r\prec V_\lambda .
$$
Finally splice the two masters as in §4. The forcing translation now works on **all** formula codes by recursion on set satisfaction inside the surrounding ZF rank. It gives $M_r\prec M_\lambda$. Consequently $H$ viewed as a map $M_\kappa\to M_\lambda$ is elementary with $H(p)=\kappa$ and the two endpoints inaccessible. The rank $M_\theta$ satisfies $E_{\rm full}$.

There is an obstruction to deriving (9) just by cleverer use of (4). For any proposed fixed definition and fixed complexity, take the reconstruction of §5 with enough formulas to reflect “there is a unique ordinal satisfying this definition with these parameters” and the defining formula itself. The lower critical rank is elementary for those formulas in $W$, since it is elementary in its own target and that target has the listed agreement with $W$. Any such uniquely defined ordinal with old parameters is then already below the lower critical point. Thus the extra information would have to come from outside the isolated input, for instance from a comparison that works in a richer language. Likewise include $Z$ itself in the list for (10). Its trace would be definable over $A$ with an old parameter. Then the first-passing-rank procedure inside $A$ would define its own truth with parameters, contradicting the diagonal argument. It is not legitimate just to name an upper rank in (4).

## 8. Checks and next decision

* **One nonstandard proof.** The maximum degree is read from the proof code in the arithmetic doing the translation. A purported proof may use degrees larger than any standard numeral. The recursive derivations in §§3–5 address that problem. They say nothing about an arbitrary extra integer in the bottom sort of the selected structure.
* **Where the two quantifiers separate.** A proof may choose its map after reading the greatest degree. $D_\omega$ requires that every degree in the resulting model have a witness in that model. A full rank map has to handle all formulas with a single graph. The comparisons (8) separate these demands in reflection strength.
* **What could fail.** The main inherited points to audit are the uniform signed comparison with the retained graph, the dependent choice and stabilization argument through the singular limit, and the prefix symmetries on names. The new points to audit are the generated old-parameter formulas, the splicing at the regular stage, and the parameter restrictions in the converse. The conditional argument of §7 is independent of (1)–(2).
* **What the converse does not address.** A choice of failures of ESR that uses only $G$ and works by a PA-verifiable reduction from $R(G)$ to unrestricted reflection would contradict (8) under consistency. A selection that uses the extra label or row relations could evade that conclusion. The original equation (10) in [the fixed-pair draft][ESR] remains a sufficient target.

**Decision — continue with F, redirect the proof search to the finite interpretation.** The first open implication here is $\mathrm{PA}+F\vdash R(D_\omega)$. Look for a uniform comparison on data already available in the table that does not follow from (4). In particular, an ambient test selecting cofinally many elementary subranks below the first critical point as in (10) would suffice for more. Adding a truth requirement to the finite witnesses would violate the point of the problem. The existing [upper proof from a rank hypothesis below almost 2-huge][upper] and the one-generator check in [the literature review][lit] remain relevant. No strict comparison of F itself with LT or with unrestricted ESR is claimed.

## References and dependencies

* [Project criteria][criteria] and [the earlier summary][old].
* [B. Bounded embedding][B], [D. Super $A_2$ and the singular iteration][D], [the finite interpretation audit][audit], [the fixed-pair argument][ESR] and [its review][ref].
* [Boyang Hu, *Classical Laver tables and the Wholeness Axiom*][Hu], especially §§5–9 and 15–16. The project adaptations in B and D are essential.
* [Joan Bagaria, *$C^{(n)}$-Cardinals*][Bag] for the correctness hierarchy. [Joan Bagaria and Philipp Lücke, *Huge Reflection*, corrected version][BL], Definition 1.6, Theorem 1.7 and §8. This uses the corrected upward-correctness definition.

[criteria]: ../../../method/criteria.md
[old]: ../exact-structural-reflection/README.md
[B]: ../exact-structural-reflection/F-bounded-embedding.md
[D]: ../exact-structural-reflection/F-super-A2.md
[ESR]: ../exact-structural-reflection/F-exact-structural-reflection.md
[ref]: ../exact-structural-reflection/F-ESR-referee.md
[upper]: ../exact-structural-reflection/F-almost-2-huge-upper.md
[audit]: ../full-domain-triples/reports/F-lower-bound-audit.md
[lit]: ../../../literature/f-hugeness/F-hugeness-literature-review.md
[triple]: ../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
[Bag]: https://arxiv.org/abs/1908.09664
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
