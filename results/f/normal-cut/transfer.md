> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/transfer.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# Normality on every lifted upper model, with prescribed bounded decisions

Use [the original hypotheses][O], $a$ supercompact and one covering $H:B_a\to B_b$ with open map $h$, critical point $r$ and $h(r)=a$. Write
$$
 I=[a]^{\operatorname{otp}=r},\qquad J=[b]^{\operatorname{otp}=a},
 \qquad S=h\,''a,\qquad \sigma=\sup S.
$$
Use the transitive ZF models $N_t$ of [Lifting §§2–3][L] with $\mathcal P(V_t)\cap N_t=B_t$ at $t=a,b$. These are uniformly defined from $t,B_t$ in $V_{s(t)}$, have size $t$ externally, and are closed under sequences of length less than $t$. Forcing with the end-extension order $P_t$ of sequences from $B_t$ of length less than $t$ gives the transitive ZFC models $N_t[G]$. All generics considered are in the ambient universe.

We get simultaneous constancy for **all** selectors of a fixed lifted upper model, even its unbounded selectors. The key is to apply higher truth to the assertion that extensions exist for every generic. We can keep any bounded part of the data from [Profiles][P]. We do not obtain simultaneous constancy for all external selectors.

## 1. Uniformity over the generics

For a pair $(p,t)$ and its family $B_t$, put $K=[t]^{\operatorname{otp}=p}$. Call a collection $D$ of old subsets of $K$ admissible here if for every $N_t$-generic $G$ on $P_t$ there is a fine $p$-complete ultrafilter $W_G$ on **all** subsets of $K$ with
$$
        W_G\cap B_t=D,\qquad
        \text{every selector on }K\text{ in }N_t[G]
               \text{ has a constant fiber in }W_G.                 \tag{1}
$$
Codes for selectors and tagged lists use finite tags. Generics exist since the poset is externally closed under descending sequences of length less than $t$ and there are at most $t$ dense sets to meet. Thus each admissible $D$ is a normal ultrafilter on the old algebra. All quantifiers in the definition can be taken in $V_{s(t)}$. Indeed the models and posets have size $t$ and the models are transitive, so they and all tests have rank below $s(t)$. Genericity and evaluation are set calculations. No assumption that $D\in N_t$ is made.

**Lemma.** The old seed $U=\{A\in B_a:A\subseteq I,\ S\in H(A)\}$ is admissible at $(r,a)$.

**Proof.** Fix any $N_a$-generic $g$. The uniform lift $j_0:N_a\to N_b$ of [Lifting §2][L] extends $H$. There is a target generic $G$ containing $j_0\,''g$. In fact the union of the image conditions is a condition of length at most $\sigma<b$ by coherence and short sequence closure. Meet the dense sets below it. Lift to $l:N_a[g]\to N_b[G]$. The point $S$ belongs to $l(I)=J$ and is in $V_b$. On the source algebra of subsets of $I$ in $N_a[g]$ use the seed test $S\in l(A)$. This agrees with $U$ and is fine. For any selector $f$ there, $l(f)(S)=h(\xi)$ for some $\xi<a$, so the corresponding fiber passes. Fewer than $r$ passing predicates have nonempty intersection, since the short list belongs to $N_a[g]$ by ambient closure and its indices are fixed. The closure follows by choosing names for all entries and using closure of $N_a$ before evaluation.

These decisions extend to a full $r$-complete ultrafilter. For instance average chosen witnesses to the short intersections using a normal fine measure on the sets of fewer than $r$ decisions. Supercompactness of $r$ follows from [the trace argument][R]. Only a measure at a set of size $a$ is needed. This works for every $g$, with the same old trace. $\square$

**Consequence.** By higher truth, there is an admissible $D$ at $(a,b)$. Thus for *every* target generic $G$, one full fine $a$-complete ultrafilter on $J$ handles **all** selectors of $Y=N_b[G]$ at once. Its entire old trace can be fixed before $G$. This includes the particular $Y$ used in [Cut][C]. Neither a covering at a still higher pair nor $W(a,b)$ was used.

In particular every externally weakly stationary $A\subseteq\mathcal P_a(b)$ in any such $Y$ reflects at points of order type $a$. Its reflecting points belong to every measure as in (1) for this $Y$. Otherwise choose in $Y$, at each nonreflecting $t\in J$, one excluding test $d_t:[t]^{<\omega}\to t$. Fill in other cases by defaults. The local reflection computation is correct because the points are bounded and $V_b\subset Y$. For each finite $u\subseteq b$, the selector $t\mapsto d_t(u)$, with default $\min t$ when $u\not\subseteq t$, is in $Y$. Let $d(u)$ be its constant value modulo the measure. Pick $y\in A$ closed under $d$ externally. By fineness and $a$-completeness almost every $t$ contains $y$ and agrees on every finite subset of $y$. This contradicts exclusion on a large set.

## 2. A single trace for a bounded list of profiles

For an old function $f:I\to V_\eta$ with $\eta<a$, write $D_f=f_*U$ with the indicated range. This is an actual ultrafilter in $V_a$ by [Profiles §1][P].

**Theorem.** Given any fewer than $a$ such functions, there is one admissible $D$ at $(a,b)$ such that for every $G$ and every witness $W_G$ to (1) with this trace,
$$
                            H(f)_*W_G=h(D_f)                       \tag{2}
$$
for all the specified functions. We may include the entire projection to any given $\theta<\sigma$, with the values on smaller projections fixed automatically.

**Proof.** Combine the functions into one old bounded tuple function $f_*$ and use one common rank bound, as in Profiles. At $(r,a)$, there exists an admissible trace with distribution $D_{f_*}$ on $f_*$ by §1. This assertion has the old function and one parameter in $V_a$. Transfer it by higher truth. The result is existence of an admissible trace at $(a,b)$ with the indicated full moved distribution. The old trace determines this distribution completely because every individual range subset on the upper side has rank less than $b$, so its preimage is old. Project at the moved coordinates of the tuple to get (2). To include $\theta$, add the old function $x\mapsto x\cap\alpha$ with the size default of Profiles §3 for $r\le\alpha<a$ and $h(\alpha)>\theta$. $\square$

In particular put $U_\alpha=\{A\subseteq\mathcal P_r(\alpha): h\,''\alpha\in h(A)\}$ for $r\le\alpha<a$. Then (2) extends $h(U_\alpha)$ to order-type-$a$ points, with (1) simultaneously. For the fixed normal $M$ of [Measures §1](measures.md), **each** $M|\theta$ for $a\le\theta<b$ has such an extension as well. Indeed choose a covering hitting $\theta$ with this moved projection, as proved there. Equivalently, in $N=\operatorname{Ult}(V,\pi)$ choose a fixed-output covering hitting $b$ and $\theta$, whose projection at $\theta$ is $M|\theta$. The latter object is in $V_b$ and fixed by $j_\pi$. Łoś gives an original covering realizing it in $V$.

## 3. The obstruction to taking the whole list

Under failure of $W(a,b)$ no admissible upper trace matches all the projections $h(U_\alpha)$ for a single original $H$. In fact no full fine $a$-complete measure on $J$ matching them can have even the one extra old selector of [Profiles §4][P] constant. For clarity, all the bounded positive tests used there are determined by these projections. For fixed $y\in\mathcal P_r(a)$, bound $y$ and $r$ strictly below $\alpha<a$. The test on $t$ uses only $t\cap a$ and the order types of $t\cap h(\xi)$ for $\xi\in y$. Its answer is given by $h(U_\alpha)$, by [Profiles §§1–3][P]. The base distribution is obtained at $a$. Thus the first-miss proof works for this smaller set of requirements.

There is a precise compactness failure here. For fixed $Y=N_b[G]$, ask for a fine $a$-complete measure on $J$ normal for every selector in $Y$. Impose in addition the list of $a$ equations for the whole moved tower. Every sublist of size less than $a$ has a solution by §2, with the full relative normality intact. The entire list has no solution under failure of reflection. The argument does not give the converse for admissibility.

The [coherent choice](coherence.md) constructs a particular old trace with additional properties. Its projections at **all** proper heights are compatible with one normal measure on $\mathcal P_a(b)$. Each proper height can be realized by a covering of our two fixed models. This permits the covering to change with the height.

[O]: ../rank-and-extensions/factor.md
[L]: ../normality/lifting.md
[P]: ../upper-seeds/profiles.md
[C]: ../upper-seeds/cut.md
[R]: ../selector-lists/reflection.md
