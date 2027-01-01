> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-selector-lists/global.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Normality on separate lists and simultaneous normality

Work in ZFC with $a$ supercompact. In particular this applies at the endpoints with unbounded $\Phi$ supply in [the earlier argument](../normality/README.md). Assume the proposed list-normality hypothesis only where indicated. The results below do not prove it from F.

## 1. Varying the witnesses

For each candidate uncountable cardinal $r<a$, put $I_r=\{x\subseteq a:\operatorname{otp}(x)=r\}$ and let $F_r$ be its selectors, the functions $f$ with $f(x)\in x$ for each $x\in I_r$. Let $C_r$ be any set of fine $r$-complete ultrafilters on $I_r$. One can use all of them, or take all the extensions obtained as the covering map varies. Say $U$ handles a list if each selector on it is constant modulo $U$.

Suppose that for every array of lists $L_r\subseteq F_r$ of sizes at most $a$, some $r$ admits a member of $C_r$ handling $L_r$. Then one fixed $r$ works for every such list. Otherwise choose a failed list at each $r$. If the success set for each array is stationary, then stationarily many $r$ work for every list, by the same argument on any club. This diagonalization does not fix the covering map.

Fix $r$, abbreviate $I,F,C$ accordingly, and assume $C$ is nonempty. For $U\in C$ and $f$ handled by $U$, let $c(U,f)<a$ be the unique chosen value.

## 2. An exact bounded-choice test

For $L\subseteq F$ say $L$ is solvable if for some $g:L\to a$, every $L_0\in\mathcal P_a(L)$ admits $U\in C$ handling $L_0$ with
$$
                    c(U,f)<g(f)\qquad(f\in L_0).                  \tag{1}
$$
The single bound function can be replaced by a single assignment of exact values, as follows.

Let $K=a\cup F$, and let $D$ be any normal fine $a$-complete ultrafilter on $\mathcal P_a(K)$. Write $\delta_z=z\cap a$, restricting to the large set on which this is an ordinal. Say $z$ passes for $L$ if some $U_z\in C$ handles $z\cap L$ with all selected values strictly below $\delta_z$.

**Lemma.** The following are equivalent.

1. $L$ is solvable.
2. There is $d:L\to a$ such that every restriction to fewer than $a$ selectors is realized exactly by a member of $C$.
3. Almost every $z$ passes for $L$ under some such $D$.
4. Almost every $z$ passes for $L$ under every such $D$.

Indeed, normality and fineness give closure of almost every $z$ under $g$ on $z\cap L$. An offending selector could otherwise be chosen regressively, contradicting fineness at its bound. Thus item 1 implies item 4. Given item 3 choose witnesses $U_z$ with arbitrary defaults. For each $f\in L$ the selected value belongs to $z$ almost everywhere, so normality gives a fixed $d(f)$. Completeness handles fewer than $a$ such equalities at once, proving item 2. The other implications follow immediately.

If $F$ is solvable, the average
$$
                U=\{A\subseteq I:\{z:A\in U_z\}\in D\}
$$
is a normal fine $r$-complete ultrafilter. The Boolean operations, fineness and completeness follow from the same properties of the component measures and $D$. Each $f$ is constantly $d(f)$ modulo the average. This witnesses hugeness. Membership of $U$ in $C$ need not follow. For $C$ consisting of all fine $r$-complete ultrafilters the converse is immediate.

In particular it would suffice to keep the set of possible answers at each individual selector of cardinality less than $a$ on a cofinal collection of lists. Indeed the supremum of the successors of these possible answers supplies (1) by regularity. This condition allows the measures and covering maps to vary.

## 3. Size of the exact obstruction

Assume every list of size at most $a$ is handled by some $U\in C$, but $F$ is not solvable. Let $\lambda$ be the least size of a nonsolvable $L\subseteq F$. Thus $a<\lambda\le 2^a$. For each $z$ call $A\subseteq z\cap F$ bad if no $U\in C$ handles $A$ with all its values strictly below $\delta_z$. Let $m(z)$ be the least size of a bad $A$, using zero if none exists or if $\delta_z$ is not an ordinal.

**Proposition.** For every normal fine $D$ as above,
$$
                   [m]_D=\lambda
$$
in the transitive ultrapower. In particular almost every $z$ has bad $z\cap F$, while every subfamily of size at most $\delta_z$ admits a common bounded response. If $2^a=a^+$, then $m(z)=\delta_z^+$ almost everywhere.

**Proof.** Let $v:V\to N$ be the ultrapower and $s=v\,''K=[\mathrm{id}]_D$. Thus $s\cap v(a)=a$ and $s\cap v(F)=v\,''F$. As usual $N$ is closed under sequences of length $|K|$. To see this, enumerate $K$ by a cardinal $\theta$. The image enumeration restricted to the indices hitting $s$ recovers $v\,''\theta$ and its increasing order. For any list of $\theta$ representatives, evaluate its image at these indices and then at $s$. Consequently every subset of $v\,''F$ is present with its correct size. Each has the form $v\,''L$ for an actual $L\subseteq F$. The test in $N$ that $v\,''L$ is not bad is precisely that $s$ passes for $v(L)$, equivalently that $D$ concentrates on the sets passing for $L$. By §2 this is equivalent to solvability of $L$. Taking the least size proves the equation. Finally $[z\mapsto\delta_z]_D=a$, and $N$ computes $a^+$ correctly since $|K|\ge a^+$. $\square$

No stationary reflection of the bad challenges to an $a$-sized $Y\subseteq K$ containing $a$ can occur. A solution on $Y\cap F$ gives one selected value per selector there, and closure under this function gives a club of passing $z\in\mathcal P_a(Y)$. A general reflection argument would face an independent difficulty. Every $D$ above concentrates on $|z|>\delta_z$ by the seed calculation, whereas club many $z\in\mathcal P_a(Y)$ have $|z|=\delta_z$ by closure under an enumeration and its inverse. A proof from lists must use additional structure to obtain compatible bounds or to rule out these larger minimal failures.
