> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-bounded-reflection/lift.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# Bounded reflecting traces from lifted predicates

This is a partial result for the test in [reflection §1](../selector-lists/reflection.md). The source need not be correct about external weak stationarity. The argument gives bounded reflecting points for certain external sets and a limitation of one way of approximating arbitrary ones.

## 1. Pullback at a bounded point

Let $j:X\to Y$ be an elementary map between transitive ZFC models containing $V_a\cup\{a\}$ and $V_b\cup\{b\}$ respectively, where $a<b$ are inaccessible. Suppose $j(r)=a$, $j(a)=b$, $r=\operatorname{crit}(j)$. This includes every lifted map of [splitting §3](../selector-lists/splitting.md). Put
$$
 I=\{x\subseteq a:\operatorname{otp}(x)=r\},\quad S=j\,''a,\quad
 U_0=\{A\subseteq I:A\in X,\ S\in j(A)\}.
$$
As usual $S$ is bounded in $b$, so belongs to $V_b$.

For $C\subseteq\mathcal P_r(a)$ let $R_C$ be the set of $x\in I$ for which $C\cap\mathcal P_r(x)$ meets every closure test $d:[x]^{<\omega}\to x$. Weak stationarity uses single-valued finitary functions as in [reflection](../selector-lists/reflection.md). For $C\in X$ the set $R_C$ is computed correctly in $X$. For each individual $x$ all test functions and all candidates have rank below $a$.

**Proposition.** If $C\in X$ is externally weakly stationary on $\mathcal P_r(a)$, then $R_C\in U_0$.

Indeed, given any test on $S$, pull it back along $j|a$. This is an ambient function on finite subsets of $a$. Choose $y\in C$ closed under the pullback. Since $|y|<r$, $j(y)=j\,''y\in j(C)$, a closed witness inside $S$. All these target objects belong to $Y$. Thus $S\in j(R_C)$.

For any $F:[a]^{<\omega}\to\mathcal P_r(a)$ in $X$, put $K_F=\{x\in I:\forall t\in[x]^{<\omega}\ F(t)\subseteq x\}$. We also have $K_F\in U_0$ since $j(F)(j(t))=j\,''F(t)$ for finite $t$. Consequently the bounded reflection above can require closure under any such map. In fact if the two inputs are in one of the small generic extensions in [splitting](../selector-lists/splitting.md), the common full measure for the selected side contains both sets. This works simultaneously as separate measure-one assertions for all the externally weakly stationary sets and all the set-valued functions in those small extensions.

There is a stronger implication using the higher truth hypothesis in [T, §4][T]. Suppose $C\in B_a$ is weakly stationary externally, the map on $B_a$ preserves truth over $V_{s(a)}$ with the indicated parameters, and $D$ is any normal measure on $a$ in the ambient universe. If
$$
                    \{\xi<a:j\,''\xi\in j(C)\}\in D,
$$
then some $x\in I$ has increasing enumeration $e:r\to x$ with $\{\eta<r:e\,''\eta\in C\}$ in a normal measure on $r$. Indeed the existential assertion holds for $S$ and $D$ in $V_{s(b)}$. Its parameters are $a,b,j(C)$, so it transfers using $r,a,C$. Every witness on $r$ there is correct externally. For $C$ belonging to all normal fine measures on $\mathcal P_r(a)$ the displayed premise follows from [reflection §3](../selector-lists/reflection.md). To check this last application, let $i$ be the open-rank extender factor there. For each $\xi<a$, the point $j\,''\xi$ is bounded below $j(\xi+1)$ and is in $V_\sigma$, where $\sigma=\sup j\,''a$. Membership in $j(C)$ there agrees with membership in $i(C)$, by intersecting $C$ first with a sufficiently high rank below $a$, on which $i$ and $j$ agree. This argument can even require the trace to belong to every normal measure on $r$, provided $a$ is measurable, by transferring existence of a measure and the universal assertion together.

## 2. Allowing errors in the approximation

Fix an external $B\subseteq\mathcal P_r(a)$. Suppose $C\in X$ is externally weakly stationary, and $d:[a]^{<\omega}\to a$ witnesses that $C\setminus B$ is weakly nonstationary. A sufficient condition for $R_B\ne\varnothing$ is
$$
  d(t)\in F(t)\qquad(t\in[a]^{<\omega})                             \tag{1}
$$
for some $F:[a]^{<\omega}\to\mathcal P_r(a)$ in $X$. In fact $R_C\cap K_F\subseteq R_B$. On any $x$ in the intersection, close a witness from $C\cap\mathcal P_r(x)$ under both the supplied local test and $d|[x]^{<\omega}$. The latter maps into $x$ by (1), and that witness must be in $B$.

Here and below weak stationarity handles any fixed finite list of functions together. To see this for the unordered finite-set convention, choose distinct markers $m_n$ for $n<\omega$ in the infinite domain. Use the empty set to produce $m_0$, and singletons of markers to generate the rest. Code each desired test and its finite argument by the nonmarker part of the argument together with a fresh finite marker pattern of size at least two. The pattern codes both the test index and the original finite marker part. Use the desired output on this input and arbitrary defaults elsewhere.

**A weakening that only tests the errors.** Suppose there is an old $Q:C\to\mathcal P_r(a)$ such that
$$
      \forall y\in C\setminus B\quad\exists t\in[y]^{<\omega}
                      \quad d(t)\in Q(y)\setminus y.               \tag{2}
$$
This permits $Q(y)$ to depend on the whole $y$. It suffices to catch one escaping value per error. Condition (1) implies (2) by taking the union of the $F(t)$ for $t\subseteq y$ finite.

Define $R_{C,Q}$ by requiring weak stationarity on $x$ of
$$
                  \{y\in C:y\subseteq x,\ Q(y)\subseteq x\}.
$$
Then $R_{C,Q}\in U_0$ by the proof of §1. The extra condition is automatic on the chosen image witness since $j(Q)(j(y))=j\,''Q(y)\subseteq S$. For $x\in R_{C,Q}$ take a local test agreeing with $d$ wherever the value is in $x$, using defaults elsewhere. Any witness $y$ from that trace closed under this test and the given local test must be in $B$. Indeed a violation as in (2) would be a retained value of the local test outside $y$. This proves $R_{C,Q}\subseteq R_B$. No membership of $B$ or $d$ in $X$ is needed. In particular every nonreflecting $B$ must have an error defeating (2) for every choice of $C,Q,d$ as above.

Assume now the higher truth hypothesis of §1, that $a$ is measurable, $C$ belongs to every normal fine measure on $\mathcal P_r(a)$, and $C$ and a tagged code of $Q$ belong to $B_a$. To obtain the stronger conclusion for (2), additionally assume that
$$
    \{\xi<a:j\,''\xi\in j(C),\ j(Q)(j\,''\xi)\subseteq S\}
$$
belongs to every normal measure on $a$. This holds for the guard induced by (1) when $F$ has its code in $B_a$, since the relevant finite arguments in $S$ are pointwise images. With this extra hypothesis transfer the guarded trace as in §1. For each resulting $x$ and its increasing enumeration $e$, club many $\eta<r$ give prefixes $e\,''\eta$ closed under the local restriction of $d$ with defaults. Hence the corresponding trace for $B$ belongs to every normal measure on $r$. The extra hypothesis on $Q$ matters here since $j\,''\xi$ need not itself be the image of a small set.

## 3. A limit on using generic changes

One external $d$ simultaneously defeats (1) in **every** generic extension of the fixed $X$ by a forcing of size at most $a$ in $X$. This applies to all the small products of [splitting](../selector-lists/splitting.md). Enumerate the functions $a\to a$ of $X$ externally as $\langle f_i:i<a\rangle$, allowing repeats. Choose $d(\{\xi\})$ strictly above $f_i(\xi)$ for every $i\le\xi$, possible by regularity. Use default values on the remaining finite sets.

No such extension contains a function eventually dominating every old $f_i$. Work in $X$ below a condition forcing that a name is a function $a\to a$. Assign distinct indices $\xi<a$ to all pairs of a stronger condition and an ordinal $\gamma<a$, requiring $\xi>\gamma$. This uses regularity and the size bound. For each pair strengthen its condition to decide the value of the name at its index and define an old function there to be strictly larger. Fill all other indices arbitrarily. The dense requirements just arranged show that this one old function exceeds the named function unboundedly often. Thus (1) is impossible, since $\xi\mapsto\sup F(\{\xi\})$ would eventually dominate every old function. The same argument works for eventual coverage of the singleton values.

This does not produce a nonreflecting set. In particular it leaves open finding a different witness to nonstationarity or the error-by-error condition (2).

[T]: ../columns-and-reflection/F-truth-above-the-image.md

## 4. A diagonal obstruction even with errors

For every family of at most $a$ weakly stationary sets $C_i\subseteq\mathcal P_r(a)$ there is **one** $B$ belonging to all normal fine $r$-complete measures there such that every $C_i\setminus B$ remains weakly stationary. In particular even the error allowance of §2 cannot work for every such $B$ using a fixed $X$ of size $a$. This obstruction does not depend on weak amenability.

Index the family by a subset of $a$. For each $i$ put
$$
 T_i=\{y\in C_i:C_i\cap\mathcal P_{|y|}(y)
                         \text{ is not weakly stationary on }y\}.
$$
For any closure test choose a $y\in C_i$ closed under it of least possible cardinality. Restricting the test to $y$ shows $y\in T_i$. This proves weak stationarity of $T_i$. Requiring $i\in y$ at the same time works by combining the test with the constant function as in §2, and taking a minimum size for the combined test.

On the other hand let $v$ be the ultrapower by any of the stated measures. Its identity seed is $s=v\,''a$ by normality and fineness. The target sees $s$ of size $a$, by its actual order type and transitivity. For any internal closure test on $s$ pull it back externally to $a$. Choose $y\in C_i$ closed under that test. Then $v(y)=v\,''y$ since $|y|<r$, so $v(y)$ lies in $v(C_i)\cap\mathcal P_a(s)$ in the target and is closed under the original test. Thus $s\notin v(T_i)$. This proves nullity for every such measure.

Take $B$ to be the complement of $\bigcup_i\{y\in T_i:i\in y\}$. This union is null under every indicated measure by normality, since on the union one could select an offending index from $y$. Each $C_i\setminus B$ contains the weakly stationary part of $T_i$ requiring $i\in y$, proving the assertion.

This defeats a proposed sufficient condition. It does not show that the constructed $B$ has no bounded reflecting point. The family can include the externally weakly stationary sets from any preselected $a$ small generic models, while the full collection of possible generic changes may be larger.

In particular if a nonreflecting $B_0$ belonging to every normal fine measure exists, one can replace it by $B_0\cap B$ for the diagonal $B$ above. This is still nonreflecting and belongs to every such measure. It defeats all approximations from the preselected family even modulo weakly nonstationary errors. A strategy targeting a special witness of failure would have to use more than those two properties.
