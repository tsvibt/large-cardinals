> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-answer-set/hulls.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Uniform omission in smaller generic extensions

A failure of generic capture has a local consequence at many smaller inaccessible heights. At each such height a **single** small ground model works for every choice of generic and every name. There is a sharper bound on the exceptional heights when we specify a family of answer sets in advance. Section 4 recovers the same admissible trace locally.

Use [Transfer §1][T] at $(a,b)$, where $b$ is measurable. Write $N=N_b$, $P=P_b$ and fix an external bijection $e:b\to N$. Thus $N$ is a transitive ZF model closed under sequences of length less than $b$, containing $V_b$, $b$, $B_b$ and $P$. The forcing consists of sequences from $B_b$ of length below $b$, ordered by end extension. In every ambient $N$-generic extension $N[G]$, every member which is externally weakly stationary on $\mathcal P_a(b)$ reflects weakly at a point of order type $a$. Weak stationarity uses single-valued tests on finite sets throughout.

## 1. One family of hulls

For inaccessible $a<\gamma<b$ on a club of cuts put
$$
 E_\gamma=e\,''\gamma,\qquad
 c_\gamma:E_\gamma\cong N_\gamma^*,\qquad P_\gamma^*=c_\gamma(P),
$$
where $c_\gamma$ is the transitive collapse. We use a club on which
$$
 E_\gamma\prec N,\quad E_\gamma\cap b=\gamma,\quad
 V_\gamma\subseteq E_\gamma,\quad {}^{<\gamma}E_\gamma\subseteq E_\gamma,
 \quad a,b,B_b,P\in E_\gamma                                         \tag{1}
$$
at inaccessible cuts. For the elementary hull condition close under external Skolem functions. For sequence closure, at each $\xi<b$ bound the indices of all sequences of length at most $\xi$ from $e\,''\xi$. There are fewer than $b$ of these, and they belong to $N$. Take closure points of these bounds, also including bounds for the indices of $V_\xi$ and for the ordinals below $b$ occurring in $e\,''\xi$. Regularity at the cut gives (1).

The collapse fixes $V_\gamma$ pointwise and takes $b$ to $\gamma$. The smaller forcing uses $c_\gamma(B_b)$ as alphabet. Its conditions really are all sequences of length less than $\gamma$ from that alphabet, by (1). Generics exist by the same descending construction as for $N$. No identification of $N_\gamma^*$ with a model constructed independently at $\gamma$ is intended.

**Theorem.** The inaccessible cuts satisfying (1) for which
$$
 \exists g\text{ generic over }N_\gamma^*\quad
 \exists A\in N_\gamma^*[g]\quad
 A\text{ is an actual counterexample at }(a,\gamma)                 \tag{2}
$$
form a set in the ineffability ideal of $b$. In particular, for every normal measure on $b$, almost every cut rules out (2) simultaneously for all these generics and names. Section 3 gives an indescribability bound.

## 2. Gluing the generics

Call the set in (2) $S$. For each $\gamma\in S$ choose witnesses $g_\gamma,A_\gamma$ and a name $c_\gamma(e(\eta_\gamma))$ evaluating to $A_\gamma$, with $\eta_\gamma<\gamma$. For the list entry at $\gamma$ take
$$
           L_\gamma=\{\xi<\gamma:e(\xi)\in P,\quad c_\gamma(e(\xi))\in g_\gamma\}.
$$
We view a generic as its filter of conditions. Suppose a stationary $T\subseteq S$ has $L_\delta=L_\gamma\cap\delta$ for all $\delta<\gamma$ in $T$. Thin by pressing down so that $\eta_\gamma$ is a single $\eta$. Write $L=\bigcup_{\gamma\in T}L_\gamma$.

Then $G=e\,''L$ is an $N$-generic filter. Any finite test for directedness or upward closure can be made inside a sufficiently large $E_\gamma$ from $T$. There the filter is exactly the inverse image of $g_\gamma$ under $c_\gamma$ on the conditions in the hull. Likewise any dense set from $N$ belongs to some such hull and its collapse is met by $g_\gamma$.

Put $A=e(\eta)_G$, where the subscript denotes name evaluation. For every $\gamma\in T$ we have
$$
                  A\subseteq\mathcal P_a(b),\qquad
                  A\cap\mathcal P_a(\gamma)=A_\gamma.              \tag{3}
$$
Indeed the inverse collapse lifts from $N_\gamma^*[g_\gamma]$ to $N[G]$ since the inverse images of the generic conditions belong to $G$. Equivalently, move a condition in $g_\gamma$ deciding the type of the name or a membership test. Every $u\in\mathcal P_a(\gamma)$ lies in $V_\gamma$ and is fixed.

Any external test on $b$ restricts to a test on a club of cuts. By (3) a cut in $T$ on that club supplies a closed point of $A$. Also any supposed reflecting point of $A$ of order type $a$ is bounded in $b$ and contained in some cut in $T$, violating nonreflection of the corresponding $A_\gamma$. This contradicts [Transfer][T]. Hence the list $\langle L_\gamma:\gamma\in S\rangle$ has no stationary coherent subset, proving the assertion about the ineffability ideal.

For the normal measure conclusion, if $S$ were positive, decide membership of each fixed $\xi<b$ in $L_\gamma$ by that measure. Normality gives a measure-one set of cuts agreeing simultaneously on all $\xi<\gamma$, hence a stationary coherent subset.

## 3. Indescribability and prescribed answers

Say that a set of cuts is in the $\Pi^1_n$-indescribability ideal if some true $\Pi^1_n$ sentence over $V_b$ with a predicate on $V_b$ fails at every cut in the set, with the predicate restricted to the smaller rank. We can use finitely many such predicates by tagging.

**All names.** The set $S$ in (2) is in the $\Pi^1_2$-indescribability ideal. Code $N$ by its membership relation on indices via $e$, marking the parameters and the pairs $(u,e^{-1}(u))$ for $u\in V_b$. At the cuts in (1) these predicates code exactly the hull and its fixed copy of $V_\gamma$. Genericity is a first-order test with the filter as an additional predicate, by quantifying over indices for all dense sets. Given a name index and filter, its type and membership at each $u$ are read by the forcing relation in the coded ground model. One can include the relations for these fixed forcing formulas in the code since they restrict correctly by elementarity of the hulls.

The assertion that a filter and a name give a counterexample requires only one further universal second-order quantifier, for the global closure test. Failure of reflection at every individual point is first order over the open rank, since each point and its excluding test have bounded rank. Thus nonexistence of such a filter and name is $\Pi^1_2$. It holds at $b$ by Transfer.

**Prescribed answers.** Fix at most $b$ external sets $C_i\subseteq\mathcal P_a(b)$, $i<b$, for which no $N[G]$ contains a nonreflecting superset of $C_i$. For example, under $\neg W(a,b)$ take all answers of [Answers][A] for a fixed admissible trace and all choices of the lower counterexamples. There are at most $2^a<b$ such choices. Use repetitions if needed. Outside a set in the $\Pi^1_1$-indescribability ideal, simultaneously for every $i<\gamma$ and every $g$ generic over $N_\gamma^*$,
$$
  A\in N_\gamma^*[g],\qquad
  C_i\cap\mathcal P_a(\gamma)\subseteq A\subseteq\mathcal P_a(\gamma)
     \quad\Longrightarrow\quad
  A\text{ reflects weakly at some point of order type }a.           \tag{4}
$$
Here and below we restrict to the inaccessible cuts in (1). Include the tagged family of $C_i$ in the predicate. The hypothesis of containment is now first order once a generic filter is supplied, as is the conclusion about a bounded reflecting point. Only the universal filter quantifier is second order. If the family has size less than $b$, place it at the beginning of the indexing and take cuts above its length.

For the trace of [Seed §3][S], still under failure, we may require simultaneously that **every** restricted answer in this last example be externally weakly stationary and nonreflecting. These assertions together are $\Pi^1_1$ and true at $b$ by that result. Nonreflection alone also follows directly by restriction. Thus at each of these cuts we have actual counterexamples, all omitted even as subsets of nonreflecting members of the smaller generic extensions. This gives a restriction on obtaining an answer by local generic approximations. It does not supply a generic capturing the answer.

## 4. The restricted trace is itself admissible

Fix the admissible trace $D^0$ of [Transfer][T] on the old subsets of $J=[b]^{\operatorname{otp}=a}$. At the cuts (1) put
$$
       B_\gamma^*=c_\gamma(B_b),\qquad
       D_\gamma^*=c_\gamma\,''(E_\gamma\cap D^0),\qquad
       J_\gamma=[\gamma]^{\operatorname{otp}=a}.
$$
Here $D^0$ is external and is used as a predicate on the hull. Each old predicate on $J$ in the hull collapses to its restriction to $J_\gamma$, since $E_\gamma\cap J=J_\gamma$ by (1) and elementarity.

**Proposition.** Outside a set in the $\Pi^1_2$-indescribability ideal, $D_\gamma^*$ is admissible over $N_\gamma^*$. For every $g$ generic there, some full fine $a$-complete measure on $J_\gamma$ has this exact trace on $B_\gamma^*$ and handles every selector of $N_\gamma^*[g]$.

To see the complexity bound, first use the following equivalent condition at $b$. For every generic $G$ choose one ordinal $\alpha_\tau<b$ for each name $\tau$ evaluating to a selector on $J$. Require the following family to have nonempty intersections of fewer than $a$ members.

* Include the cones at every $\xi<b$.
* For each old subset of $J$ include the side selected by $D^0$.
* For every selector name include the fiber of $\tau_G$ at $\alpha_\tau$.

A full measure as in Transfer supplies the choices. Conversely, given the choices, take a normal fine $a$-complete measure on the subsets of this family of size less than $a$, using supercompactness of $a$. For each such subfamily choose a point of its intersection. The pushforward by this choice function is the required measure. This proof works unchanged at $\gamma$ with the collapsed parameters, since supercompactness is used in the ambient universe.

Include in the coding of §3 the old positive decisions on name-independent predicates, by indices in $e$. For the selector requirement, the test that a name is a selector and its value at any individual point can again be read by fixed forcing formulas. The assignment of ordinals to names is one second-order predicate. Each short list of indices to check and each possible witnessing point of $J$ belongs to $V_b$. Hence the formulation is $\Pi^1_2$, with the same interpretation at the cuts. This proves the proposition.

In particular it holds almost everywhere for **each** normal measure $\pi$ on $b$. Directly, at the cut $b$ in $\operatorname{Ult}(V,\pi)$ the hull is $j_\pi\,''N$ and the collapse restores $N$ and $D^0$. For every generic there the assignment at $b$ exists there by closure under $b$-sequences, and the ultrapower still regards $a$ as supercompact. Apply Łoś. This argument avoids assuming that the original full measures on $J$ belong to the ultrapower.

Finally the restricted trace gives the **actual restrictions** of the answers. For $u\in\mathcal P_a(\gamma)$, the old test $A_u$ of [Answers][A] belongs to $E_\gamma$ by its definition from $a,b,u$ and the lower list, which lies in $V_\gamma$. Its collapse is precisely the same test on $J_\gamma$. Thus the answer computed from $D_\gamma^*$ and the lower list is $C\cap\mathcal P_a(\gamma)$. This works simultaneously for every lower list. Finding another generic over one of these same collapsed grounds therefore faces the full local admissibility condition.

## 5. The internal answer is constant at every hull

There is a separate dichotomy about the **internal** reflection statement, requiring neither a normal measure nor an indescribability argument. Every $N[G]$ gives the same truth value to $W(a,b)$, and this is also the truth value of $W(a,\gamma)$ in every $N_\gamma^*[g]$ satisfying (1).

Indeed $P$ is weakly homogeneous in $N$. For any two conditions, at each index in their common domain swap their two alphabet values by a transposition, using the identity elsewhere. Applying this sequence of permutations coordinate by coordinate gives an automorphism sending the first condition to one compatible with the second. The statement uses only check parameters, so opposite decisions are impossible. This gives constancy at $b$.

For any one cut and any one $g$, the inverse images of its conditions under the collapse form a chain of length at most $\gamma$ in $P$. Its union belongs to $N$ by ambient short sequence closure and is a condition, since the lengths of the images are below $\gamma<b$. Choose an $N$-generic $G$ through it. The inverse collapse lifts to an elementary map
$$
                 N_\gamma^*[g]\longrightarrow N[G]
$$
taking $(a,\gamma)$ to $(a,b)$. This proves the claim.

Consequently, if even one upper extension internally satisfies reflection, **no** cut in (1) admits (2). An actual counterexample in a smaller extension would be internally weakly stationary, with nonreflection computed correctly because the bounded tests are present. In the other case, every smaller extension has an internally weakly stationary nonreflecting family. Outside the exceptional set of §3, every such family misses an external closure test. That test must be absent from the extension. The argument does not decide which internal truth value occurs.

[T]: ../normal-cut/transfer.md
[A]: ../normal-cut/answers.md
[S]: seed.md
