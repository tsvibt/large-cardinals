> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normality/prediction.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Arbitrary answers on one fixed list of measure queries

29 December 2026 · ZFC argument from [predicate coverage][T] and the [fixed-model lift](lifting.md)

## 1. Result

Let $a<b$ satisfy $P_*(a,b)$ and fix the two models $X=X_a$, $Y=X_b$ from [lifting §1](lifting.md). They are transitive ZFC models of sizes $a,b$, contain $V_a,V_b$ respectively as well as the endpoints, and are closed under shorter ambient sequences. Write $j:X\to Y$ for the indicated elementary maps and $h=j|V_a$. Thus $r=\operatorname{crit}(j)$ satisfies $j(r)=a$ and $j(a)=b$. Every element of $V_b$ is in the range of some $h$.

**Theorem.** For stationarily many $r<a$, there is a single list
$$
     \vec A=\langle A_\xi:\xi<a\rangle\in X,
     \qquad A_\xi\subseteq I=\{x\subseteq a:\operatorname{otp}(x)=r\},
$$
such that for every $D\subseteq a$ and every $w\in H_{a^+}$ there is one of the maps with this critical point whose seed ultrafilter
$$
 U=\{A\in X:A\subseteq I,\ j\,''a\in j(A)\}
$$
satisfies
$$
      \{\xi<a:A_\xi\in U\}=D,\qquad
      w\in N_U=\operatorname{Ult}(X,U).
      \tag{1}
$$
We use the transitive collapse of each well-founded ultrapower. We can require $X\in N_U$ and $N_U\models |X|=a$, and that $U$ fail weak amenability to $X$, even if $D$ is constructible. The tagged code for $\vec A$ belongs to the original predicate family $B_a$.

For each **fixed** pattern $D$ one can choose such $U_\eta$ for $\eta<a^+$ so that
$$
 \langle U_\xi:\xi<\eta\rangle\in N_{U_\eta},\qquad
 \xi<\eta\implies (a^+)^{N_{U_\xi}}<(a^+)^{N_{U_\eta}}.              \tag{2}
$$
One can equally prescribe a different pattern at every stage. These are external ultrafilters on the subsets in a fixed model. The relation in (2) concerns membership in ultrapowers. It does not say the ultrafilters extend each other.

If $a$ has the unbounded supply of $\Phi$ witnesses in [the predicate-family theorem][T], each $U$ here extends to a fine $r$-complete ultrafilter on the ambient $I$ with the same answers on all queries in $X$. We do not know how to make such an extension normal on the new selectors.

## 2. A diagonal prediction argument

Fix any $q\in V_b$ to be hit along with the predictions. For stationarily many $r<a$ there is $g:r\to\mathcal P(r)$ such that for every $C\subseteq a$ some covering $h$ has
$$
      \operatorname{crit}(h)=r,\quad q\in\operatorname{ran}(h),\qquad
      h(g)(r)=C.                                                   \tag{3}
$$
Only open-rank coverage is needed. Evaluating one fixed function at the first new index can give every ambient subset of $a$.

Suppose a club $E\subseteq a$ misses all such $r$. For each inaccessible $p\in E$ and each $Z\subseteq V_p$ form
$$
 g_{p,Z}(\alpha)=\{\xi<p:\langle\alpha,Z\cap V_\alpha,\xi\rangle\in Z\}
     \qquad (\alpha<p).
$$
Choose a subset $C_{p,Z}\subseteq a$ missed by (3) for this function, and put
$$
 T=\{\langle p,Z,\xi\rangle:p\in E\text{ inaccessible},\
        Z\subseteq V_p,\ \xi\in C_{p,Z}\}.
$$
Each triple has rank below $a$, so $T\subseteq V_a$ belongs to $V_b$. Hit $(T,E,q)$ by a single $h$. Its critical point $r$ is inaccessible by the critical point argument and $h(r)=a$. The preimage of $E$ is a club in $r$ contained in $E$, so $r\in E$. Write $T=h(Z)$, where $Z\subseteq V_r$ by elementarity. Because $V_r$ is fixed pointwise, $T\cap V_r=Z$. Thus for $g=g_{r,Z}$ we have
$$
 h(g)(r)=\{\xi<a:\langle r,T\cap V_r,\xi\rangle\in T\}=C_{r,Z},
$$
a contradiction. The index of the desired slice in the diagonal table is recovered from the table itself.

The same proof gives an unbounded version when there are arbitrarily large $b$ with $P_*(a,b)$. Fix $q$ in advance. Then for stationarily many $r$ one $g$ works for each $C$ at arbitrarily large $b$, even requiring $\sup h\,''a$ arbitrarily high. Otherwise choose one missed set and a bound per $(p,Z)$, take a common strict bound, and hit that bound too at a sufficiently high available $b$. This version need not keep the same families or lifted models as $b$ varies.

## 3. Turning a prediction into a measure pattern

Fix $q=X$ in (3), which is legitimate by transitivity, size and $a<b$. Take any $r,g$ given by that lemma. Split $g$ into two functions $g_0,g_1$ by reading the bits of each output at indices $2\cdot\xi$ and $2\cdot\xi+1$ respectively, using ordinal multiplication. Both at $r$ and at $a$ these indices are distinct and stay in the indicated cardinal. We can prescribe $j(g_0)(r),j(g_1)(r)$ independently by interleaving the two requested subsets of $a$. Use a lift for the resulting $h$.

For $k=0,1$ set
$$
 A^k_\xi=\{x\in I:x\cap r\text{ is an ordinal }<r,\quad
        \operatorname{otp}(x\cap\xi)\in g_k(x\cap r)\}.
$$
These lists are in $X$. Their tagged codes belong to $B_a$ by definable closure from $r,g_k\in V_a$. Write $S=j\,''a$. Then $S\cap a=r$ and $\operatorname{otp}(S\cap j(\xi))=\xi$. Consequently
$$
           A^k_\xi\in U\quad\Longleftrightarrow\quad \xi\in j(g_k)(r).   \tag{4}
$$
The first list realizes the prescribed pattern $D$.

For the second, the ultrapower by $U$ is elementary by Choice in $X$ and the ordinary proof of Łoś with functions belonging to $X$. The map $[f]\mapsto j(f)(S)$ into $Y$ is elementary by the definition of $U$, so the ultrapower is well-founded. With $i_U$ its ultrapower map, normality and fineness on $X$ identify the identity seed with $i_U\,''a$. Its order type is both $a$ and $i_U(r)$, so $i_U(r)=a$. Thus $N_U$ can form the actual second pattern. In the image list $i_U(\vec A^1)$ take the entries indexed by the increasing enumeration of the identity seed, testing membership of that seed in each entry. The resulting subset of $a$ is exactly the one in (4).

Prescribe the second pattern to code $w$, $X$, and an enumeration of $X$ by $a$. For instance code the membership relation on an enumeration without repeats of the transitive closure of a tuple containing these objects and $a$, marking the root. The closure has size $a$ and the code fits in a subset of $a$ by ordinal pairing. Transitivity and well-founded collapse in $N_U$ recover the actual objects there. One can use the ordering of pairs of ordinals first by maximum and then lexicographically, whose ranks on $a\times a$ are below $a$. This order and the tags are absolute. This proves (1) and the size assertion. The code for a transitive closure containing $X$ cannot be in $X$ by Foundation, so the second list directly witnesses failure of weak amenability.

## 4. The sequence of length $a^+$

At stage $\eta<a^+$ use $w=\langle U_\xi:\xi<\eta\rangle$. This has hereditary size at most $a$ since each ultrafilter is a subset of $X$ and $X$ is transitive of size $a$. Choose a witness as above, using the prescribed pattern. This recursion only uses choices from sets.

To check strictness in (2), work in $N_{U_\eta}$ with $\xi<\eta$. This model contains the actual $X$ of size $a$ and $U_\xi$. It can form the ultrapower using exactly the functions in $X$. Membership and equality are absolute, and actual well-foundedness gives internal well-foundedness. Its collapse is exactly $N_{U_\xi}$, and has size at most $a$ in $N_{U_\eta}$. In particular the ordinal $(a^+)^{N_{U_\xi}}$ is there of size at most $a$, giving the strict inequality. Each $N_{U_\eta}$ itself has ambient size at most $a$, so the displayed successor cardinals are cofinal in the ambient $a^+$. We have used only attainment at separate stages. Closure of these models under unions of their predecessors is not asserted.

## 5. Extending all the decisions to the ambient power set

Assume the supply of $\Phi$ maps, so $a$ is supercompact as in [factorization §5][F]. Here is a version of that argument which takes all of $X$ into account. Factor $h$ as in [F §2][F] by $i:V\to M$, with $i|V_a=h$, $i(r)=a$, $i(a)=\sigma=\sup h\,''a$, $V_\sigma\subseteq M$ and closure of $M$ under sequences of length less than $a$. There is a factor
$$
 k:i(X)\to Y,\qquad k(i(x))=j(x)\ (x\in X),\qquad
 k|V_\sigma=\mathrm{id},\qquad k(\sigma)=b .
$$
Indeed each member of $i(X)$ can be written $i(f)(u)$ with $f:V_\alpha\to X$ for $\alpha<a$ and $u\in V_{h(\alpha)}$, by modifying a representative off a large set. Such $f$ belongs to $X$ by its closure. Define the value to be $j(f)(u)$. For a formula on a finite tuple of representatives take the set of arguments where it holds in $X$. This set belongs to $V_a$ by rank, and Separation in $X$ gives the same set for that formula. Thus $j$ carries it to the corresponding truth set in $Y$ and $i$ carries it to the same set using satisfaction in $i(X)$, since $j$ and $i$ agree on $V_a$. Testing the seed tuple proves elementarity and well-definition. Constant and identity representatives give the displayed equalities.

Put $J=i(I)$ and $W_0=\{A\in i(X):A\subseteq J,\ S\in k(A)\}$. The model $i(X)$ is closed under ambient sequences shorter than $a$, since $M$ is and $M$ sees closure below $\sigma$. Therefore $W_0$ is closed under intersections of fewer than $a$ members, with $k$ fixing the indices. Extend it to an $a$-complete ultrafilter $W$ on $J$ as in [F §5][F], by pushing a fine measure on $\mathcal P_a(W_0)$ forward under choices of intersection points. Then
$$
       U^*=\{A\subseteq I:i(A)\in W\}
$$
extends $U$ by the factor calculation and is a fine $r$-complete ultrafilter. For normality the [one-point test](normal.md) applies unchanged with this enlarged $W_0$. In particular every cylinder specifying $S\cap\gamma$ for $\gamma<\sigma$ is in this $W_0$ since its parameter is in $V_\sigma$.

Thus one fixed list realizes every pattern even with full fine ultrafilter extensions and normality on every selector in $X$. This leaves the bound on the indices of arbitrary selectors open. The sequence in (2) does not supply that bound. In particular hitting a code for a missing selector puts the selector in the **ultrapower**. The measure still uses the original domain of queries.

[T]: ../columns-and-reflection/F-truth-above-the-image.md
[F]: ../rank-and-extensions/factor.md

