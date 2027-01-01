> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/exactness.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped; one phrase reworded neutrally. Not peer reviewed.

# Weak stationarity and weak parametric 1-exactness

This gives a structural interpretation of the [agreement question][A]. It is a ZFC argument at one fixed pair, without minimizing either endpoint. It does not assume $V=\mathrm{HOD}$.

## 1. Statement

Suppose $r<a$ are inaccessible and $r$ is supercompact up to $a$. The latter means that there is a normal fine $r$-complete ultrafilter on $\mathcal P_r(a)$. Write $\mathcal P_p(t)=\{y\subseteq t:|y|<p\}$. Weak stationarity on $\mathcal P_p(t)$ means meeting every test $d:[t]^{<\omega}\to t$ by a $y$ closed under $d$. For $x\subseteq a$ of order type $r$, reflection at $x$ means that $B\cap\mathcal P_r(x)$ is weakly stationary on $x$.

**Theorem.** The following are equivalent.

1. $W(r,a)$ holds. Every weakly stationary $B\subseteq\mathcal P_r(a)$ reflects at some $x\subseteq a$ of order type $r$.
2. $r$ is weakly parametrically $1$-exact for $a$ in [Bagaria–Lücke, corrected Definition 1.6][BL].
3. For every regular cardinal $\theta>2^a$ and every $p\in H_\theta$ there is a transitive set $K$ of size $r$, containing $V_r\cup\{r\}$ as a subset, and an elementary embedding
$$
 j:K\longrightarrow H_\theta,\qquad
 j(\operatorname{crit}(j))=r,\qquad j(r)=a,\qquad p\in\operatorname{ran}(j),
$$
such that $K$ is $\Pi_1(V_{r+1})$-upwards correct. This means that every $\Pi_1$ statement with parameters from $K\cap V_{r+1}$ true in $K$ holds in $V$.

In (2) the input ranges over $V_{a+1}$, the target is $H_{\lambda'}$ for some cardinal $\lambda'\in C^{(0)}$ above $\beth_a$, and the size of $K$ is unspecified. We have $\beth_a=a$. Thus (3) implies (2). The proof below uses supercompactness up to $a$ only for (1) implies (3). In fact only one particular normal fine measure is needed to see that the test family there is weakly stationary.

By [the selector equivalence][R] these conditions also characterize the ability to handle any list of $a$ selectors by one fine $r$-complete measure allowed to depend on the list. The old-seed hypotheses are unnecessary for that equivalence. At the pairs arising from [the fixed map][F], supercompactness of $r$ up to $a$ follows from the trace lemma when $a$ is supercompact. There, with the default rule of [A], the particular inclusion in question is equivalent to all three conditions.

## 2. Exactness gives weak reflection

Suppose (2) and let $B\subseteq\mathcal P_r(a)$ be weakly stationary. It is a subset of $V_a$ by regularity. Apply (2) to $B$, writing $j(\bar B)=B$ and $q=\operatorname{crit}(j)$. The target $H_{\lambda'}$ computes the weak stationarity assertion correctly since all individual tests, their domains, and the tested families have hereditary size at most $a$. Thus $K$ regards $\bar B$ as weakly stationary on $\mathcal P_q(r)$.

This is true externally. Every $y\in\bar B$ has actual size less than $q$ by an enumeration in $K$, and $q$ is a cardinal by correctness below $r$. The assertion that there exists an excluding test on $r$ is $\Sigma_1$ in $\bar B,r,[r]^{<\omega}$. One existentially supplies its graph and checks totality and failure of closure for each $y\in\bar B$ by bounded quantification. These parameters are in $K\cap V_{r+1}$, with the correct finite subsets by elementarity and transitivity. An external excluding test would therefore give one in $K$.

Now pull back any test on $x=j\,''r$ along $j|r$. Take a closed $y\in\bar B$. The short enumeration gives $j(y)=j\,''y\in B$, yielding a closed witness on $x$. This proves (1).

## 3. A family of elementary submodels of size below $r$

For (1) implies (3), fix $\theta,p$ as in (3). Choose
$$
 T\prec H_\theta,\qquad |T|=a,\qquad
 V_a\cup\{V_a,r,a,p\}\subseteq T,
$$
and choose a bijection $c:a\to T$. For $z\subseteq a$ write $T_z=c\,''z$. For elementary $T_z$ let $K_z$ be its transitive collapse. Define $B\subseteq\mathcal P_r(a)$ by requiring all of the following.

* $T_z\prec H_\theta$ and $V_a,r,a,p\in T_z$.
* $T_z\cap a=z$. Also $T_z\cap r$ is an ordinal below $r$. The ordinal $\delta_z=\operatorname{otp}(T_z\cap a)$ is inaccessible.
* $K_z$ is $\Pi_1(V_{\delta_z+1})$-upwards correct.

All these tests are first order using satisfaction for sets and the uniform partial truth definition for $\Pi_1$ formulas.

**Claim.** This $B$ belongs to every normal fine $r$-complete measure on $\mathcal P_r(a)$.

Let $i:V\to M$ be the associated transitive ultrapower. The identity seed is $i\,''a$ by fineness and normality, $i(r)>a$, and $M$ is closed under $a$-sequences. For the latter, collect a list of representatives, use the enumeration of the seed to recover the corresponding image indices, and evaluate at the seed. In particular $M$ contains $V_a$ and computes inaccessibility of $a$ correctly.

At the seed we have $i(c)\,''(i\,''a)=i\,''T$. This is elementary in $i(H_\theta)$ by the original elementarity and preservation of set satisfaction. Its intersection with $i(r)$ is $r$, and its intersection with $i(a)$ is exactly the seed $i\,''a$, of order type $a$. Its collapse is precisely the collapse $K_T$ of $T$, by the isomorphism $i|T$.

To verify the last condition, $K_T$ contains $V_a$ pointwise and the inverse collapse fixes every member of $K_T\cap V_{a+1}$. Indeed the preimages are subsets of $V_a$ by the rank test and $V_a\in T$, and every element of $V_a$ is in $T$. Thus any $\Pi_1$ assertion on these parameters true in $K_T$ holds in $H_\theta$, hence in $V$ by $\Sigma_1$-absoluteness of $H_\theta$. This last fact follows by taking a small elementary submodel containing the transitive closures of the parameters pointwise and collapsing a putative witness. Downward absoluteness of $\Pi_1$ to $M$ gives the required correctness in $M$. This proves the claim.

## 4. Transferring correctness through a weakly reflecting point

By (1) fix $x\subseteq a$ of order type $r$ reflecting $B$. Put $N=T_x$. We first check the basic properties of $N$.

Whenever a finite tuple from $x$ is prescribed, we may require a closed witness to contain it. More generally we can impose countably many finitary functions at once, including constants and ordered arguments, by the [marker coding][L]. Thus the elementary submodels $T_z$ for $z\in B$ contained in $x$ cover every finite tuple from $N$. The witness criterion gives $N\prec H_\theta$, and the named parameters belong to $N$. Similarly $N\cap r=q$ is an initial segment of $r$ by the corresponding property for each $T_z$.

The requirement $T_z\cap a=z$ gives $N\cap a=x$ by taking the union over these $z$. In particular $r\in x$, which entails $q<r$ because $x$ has order type $r$.

Let $\pi:N\to K$ be the transitive collapse. It sends $a$ to $r$ and $r$ to $q$, and fixes every ordinal below $q$. Its inverse $j$ has the required critical data and hits $p$.

**Main step.** $K$ is $\Pi_1(V_{r+1})$-upwards correct. Suppose instead
$$
            K\models\forall u\ \varphi(u,P),\qquad
            V\models\neg\varphi(w,P)
$$
for $\varphi$ bounded and $P\in K\cap V_{r+1}$. Finite tuples may be treated componentwise. Choose a sufficiently large regular $\chi$ and put $N,K,\pi,c,x,a,r,P,w$ among the constants of a Skolemized $H_\chi$. There is a single closure test on $x$ forcing
$$
            Y=\operatorname{Hull}^{H_\chi}(z)\quad\text{to satisfy}\quad
                            Y\cap x=z .
$$
Indeed restrict every Skolem term with finite arguments from $x$ to outputs in $x$, with a fixed default in $x$, and combine the resulting countably many tests. Here the hull includes the constants. Use reflection to choose a closed $z\in B$ contained in $x$.

Then $Y\cap N=c\,''z=T_z$ by the bijection $c|x$, and $Y\cap K=\pi\,''T_z$. If $\rho$ collapses $Y$, then
$$
             \rho(K)=K_z,\qquad \rho(r)=\delta_z .
$$
The first equality holds because $\rho(K)$ is the transitive collapse of $Y\cap K$, isomorphic via $\pi$ to $T_z$. For the second, $r=\pi(a)$ and the restriction of $\pi$ maps $T_z\cap a$ onto $Y\cap r$. In particular $\rho(P)\in V_{\delta_z+1}$ by preservation of the rank bound in the collapse of $Y$, followed by absoluteness of rank.

The collapse satisfies that $K_z\models\forall u\,\varphi(u,\rho(P))$, and also satisfies $\neg\varphi(\rho(w),\rho(P))$. The former is absolute by set satisfaction and the latter by bounded absoluteness. This contradicts the defining upwards correctness of $K_z$.

Finally $K$ contains its version $U=\pi(V_a)$ of $V_r$, an actual subset of $V_r$ by rank. The assertion that $U$ contains every subset of each of its elements is $\Pi_1$ with parameter $U\in K\cap V_{r+1}$, and holds in $K$. It holds externally by the main step. By induction the internal levels $V_\alpha^K$ for $\alpha<r$ equal $V_\alpha$, using this subset closure at successors and transitivity at limits. Hence $U=V_r$. This completes (3). $\square$

[A]: ../bounded-reflection/agreement.md
[F]: ../agreement/fixed.md
[R]: ../selector-lists/reflection.md
[L]: ../bounded-reflection/lift.md
[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
