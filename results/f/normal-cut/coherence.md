> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/coherence.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A fixed upper trace with coherent bounded projections

Use [Transfer](transfer.md), including $N_t,P_t$ and the meaning of admissible. Assume $P_*(a,b)$ and $a$ supercompact. There are transitive ZFC models
$$
              X=N_a[g],\qquad Y=N_b[G]
$$
of the kind in [Lifting][L], and a full fine $a$-complete ultrafilter $W$ on $J=[b]^{\operatorname{otp}=a}$ normal for **every selector in $Y$**, with the following extra properties. Put $D=W\cap Y$ and write $W|\theta$ for projection by intersection, with a default if the intersection has size $a$. The projections at $\theta<b$ depend only on $D$, because all tests on bounded intersections are in $Y$.

For each $a\le\theta<b$, each $A\in D$ and each $z\in Y$, there is an elementary $l:X\to Y$ with open restriction $h$ and
$$
 \begin{gathered}
   \operatorname{crit}(l)=r,\quad l(r)=a,\quad l(a)=b,\qquad
   l(B_a)=B_b,\qquad W(r,a)\ \longleftrightarrow\ W(a,b),\\
   z\in\operatorname{ran}(l),\quad h\,''a\in A,\quad h(\alpha)=\theta
                   \text{ for some }\alpha<a,\qquad
   h(U^h_\alpha)=W|\theta,                                         \tag{1}\\
   U^h_\alpha=\{R\subseteq\mathcal P_r(\alpha):
                                h\,''\alpha\in h(R)\}.
 \end{gathered}
$$
Here $W(p,t)$ with arguments denotes weak reflection, independent of the ultrafilter letter. The critical point $r$ may vary. One can require the restrictions to the old families to preserve any **fixed finite** list of higher-truth comparisons by including these comparisons in the construction. The original maps preserve all comparisons. We have not established the full scheme for the selected maps in (1).

The same $D$ works for all $\theta,A,z$. In particular we may require the seed to lie in any chosen $D$-large predicate while still covering every target. Under failure of reflection, §5 realizes this very trace by the cut construction. The projection to small subsets can be chosen to extend an almost huge tower whether or not reflection holds.

## 1. A local witness is an open requirement

Use $t=a,b$, $p<t$ inaccessible and a transitive ZFC model $Z\in V_t$ of size $p$ containing $V_p\cup\{p\}$, with a distinguished family $B^0$ in $Z$. Require $Z$ closed under ambient sequences of length less than $p$. Take names in $N_t$ for a predicate $A$ on $K=[t]^{\operatorname{otp}=p}$ and an arbitrary target $z$, and parameters $p\le\theta<t$ and $m\in V_t$. On the space of $N_t$-generics $G$ for $P_t$, consider the requirement

* there exists $v:Z\to N_t[G]$ satisfying (1) with $(p,t)$ in place of $(a,b)$, $B^0$ in place of $B_a$, the interpretations $A,z$, and prescribed answer $m$ at $\theta$.

Here the condition involving the ultrafilter in (1) is just $v(U^{v|V_p}_\alpha)=m$. The reflection equivalence is an ambient test. No trace is supplied in this requirement. Include the assertion that the interpreted $A$ is a subset of $K$.

The requirement is **open relative to the generics**, where basic open sets are given by individual conditions. Suppose it holds, witnessed by $v$. Choose a name for each value of $v$. There are fewer than $t$ conditions from $G$ needed to secure the following facts.

* Preserve the elementary diagram on all finite tuples from $Z$ in the evaluated names, including equality, the target equality and the specified images of $p$ and $B^0$. Use the truth lemma for each formula in the diagram.
* Preserve each value on $V_p$ by equality to its check name. These values lie in $V_t$. In particular this fixes the open map, its critical point and its bounded seed measures. It also fixes the point used to test membership in $A$. Use the truth lemma for that membership and for the predicate type.
* For the optional finite comparisons preserve each value on $B^0$ as well. These values have check names since $v(B^0)=B_t$ and $B_t\subseteq N_t$.

There are at most $p$ many assertions. Their conditions have a common extension in $G$ since the generic is a cofinal branch and $t$ is regular. Any generic containing this condition admits the map obtained by interpreting the chosen names. Hence the requirement is open.

For a fixed such test let $E$ be the set of conditions all of whose generic extensions satisfy it. Conditions in $E$ or having no extension in $E$ are dense. These sets are defined externally. They need not be dense sets of the small model itself. Their definitions, including quantification over all generics and existence of a graph between the set models, can be evaluated over $V_{s(t)}$. This uses no truth predicate for that whole rank. Each optional higher-truth formula is written out individually with a fixed finite list chosen at the start.

## 2. Choosing the source before choosing the original map

At $t=a$ choose a generic $g$ meeting the additional dense decision sets of §1 for **every** choice of the displayed parameters and names. There are just $a$ many tests since $Z,B^0,p,\theta,m\in V_a$ and $|N_a|=a$. The same construction of length $a$ used for an ordinary $N_a$-generic works, using ambient closure. Set $X=N_a[g]$.

Now choose an original $H$ hitting the tuple $(X,B_a)$, which belongs to $V_b$ by transitivity, cardinality and regularity. Write $h_0=H|V_a$, $p=\operatorname{crit}(h_0)$ and
$$
              h_0(Z)=X,\qquad h_0(B^0)=B_a .
$$
These source parameters have all the properties used in §1 by elementarity. In particular $Z$ has size $p$. Lift the ground map $j_0:N_a\to N_b$ as in [Transfer §1](transfer.md) using $g$ and a target generic $G_0$ containing $j_0\,''g$. Write
$$
            l_0:X\to N_b[G_0],\qquad S_0=h_0\,''a,
      \qquad D_0=\{A\in X:A\subseteq [a]^{\operatorname{otp}=p},
                                          \ S_0\in l_0(A)\}.
$$
As in Transfer this is the trace on $X$ of a full fine $p$-complete ultrafilter normal for all selectors in $X$, and its restriction to $B_a$ is admissible.

**Claim.** For every $A\in D_0$, $z\in X$ and $p\le\theta<a$, the test of §1 holds at $g$ with the parameter
$$
                          m=U^{h_0}_\theta.
$$
This parameter belongs to $V_a$ and is the projection of $D_0$ to $\theta$ by evaluation at $S_0$.

Choose names for $A,z$ and use this particular test in §1. If it fails, some condition $c\in g$ has no stronger condition in $E$, by the choice of $g$. By openness, **no** $N_a$-generic through $c$ can have a witness. This latter assertion transfers to the upper rank. In detail, every condition and name in $N_a$ is given by a code from $B_a$ using the uniform decoder of [Lifting §2][L]. Applying higher truth to the formula with the codes gives the statement for $j_0(c)$ and the moved names. The bounded parameters $Z,B^0,p,\theta,m$ move by $h_0$.

But $G_0$ contains $j_0(c)$. The witness in the upper test is $l_0$ itself. Its domain is $h_0(Z)=X$. It hits $l_0(z)$, its seed belongs to $l_0(A)$, and at $h_0(\theta)$ its answer is precisely $h_0(U^{h_0}_\theta)=h_0(m)$. The reflection equivalence and any specified finite comparisons hold by higher truth for $H$. This proves the claim.

## 3. Transfer of the whole assertion

The conclusion just proved can be stated with parameters $p,a,B_a,Z,B^0$ in the higher rank at $a$. Namely there exist a generic, its extension, a full fine complete ultrafilter normal for all selectors of that extension with admissible old trace, and the property (1) at all bounded heights and for all positives and targets of that extension. All bounded projections are read off from the full measure. The existence of the generic and the ultrafilter is quantified **inside** this assertion. Higher truth thus does not require either of them as an old parameter.

Transfer along the very same $H$. The source model in the resulting upper statement is exactly $X$ because $h_0(Z)=X$. We obtain $Y=N_b[G]$ and $W$ as stated, with $D=W\cap Y$ and $W\cap B_b$ admissible. This $G$ need not be the auxiliary $G_0$ of §2. This completes the proof of (1).

## 4. A compatible almost huge tower

For $a\le\theta<b$, $W|\theta$ is a full normal fine $a$-complete measure on $\mathcal P_a(\theta)$. Every selector of a nonempty small subset of $\theta$ is in $V_b$, hence can be applied to $t\cap\theta$ inside $Y$. Use fineness at $\theta$ to ignore the size default. This proves normality using just (1) of [Transfer](transfer.md). These projections are coherent.

Fix any normal measure $\pi$ on $b$ and let $j=j_\pi:V\to N$, $d=j(b)$. In $N$ take
$$
                     M=j(W)|b=[i\mapsto W|i]_\pi .
$$
As an ultrafilter in $V$ this is the normal sum of the projections to $i$ on small points. Indeed represent $A\subseteq\mathcal P_a(b)$ by $i\mapsto A\cap\mathcal P_a(i)$. All these sets $A$ are in $N$ by closure under $b$-sequences. Normality follows also by taking a constant below $i$ in each component and applying normality of $\pi$. For every $\theta<b$, $M|\theta=W|\theta$.

This **specific** $M$ satisfies [the stabilization criterion](stabilization.md). Fix $a\le\theta<b$ and an arbitrary $f:\mathcal P_a(\theta)\to a$. In $Y$ define a selector on $J$ by taking the entry of $t$ in position $f(t\cap\theta)$, counting from zero and using a default when necessary. This is possible since $f\in V_b$. Let its $W$-constant be $\xi<b$. Choose $\beta$ above both $\theta$ and $\xi$, below $b$. Then
$$
             f(t\cap\theta)<\operatorname{otp}(t\cap\beta)
                                \quad\bmod W.
$$
The test depends only on $t\cap\beta$. It therefore holds for $M$ as well, giving $f(s\cap\theta)<\operatorname{otp}(s)$ for $M$-almost all $s$. This works for every $f$. The direct limit of the bounded projections witnesses almost hugeness with first image $b$, by Stabilization §1.

In $N$, apply $j$ to (1), using $b$ as the requested height, the entire point space as the positive set and any $z\in j(Y)$ as target. Since $j(X)=X$, the maps $l:X\to j(Y)$ with $h(U^h_\gamma)=M$ at $h(\gamma)=b$ still cover $j(Y)$. Thus this is a choice of fixed output as in [Measures §1](measures.md), for the class of maps specified by (1). The proof of directed predecessors there uses just this coverage, the open rank and the seed identity. It applies to this choice too. In particular there is a Mitchell chain of length $b^+$ below $M$ preserving this same almost huge tower. The one $W$ and the whole bounded tower were fixed **before** choosing $\pi$. Nothing asserts the sums $M$ themselves coincide for different $\pi$.

## 5. Recovering the same trace from the cut

Assume now $\neg W(a,b)$. We can arrange the entire [Cut construction][C] with the following simultaneous equalities, where $q$ recovers the component:
$$
             W_\infty\cap Y=D,\qquad
             q_*W_\infty=\pi,\qquad
             (t\mapsto t\cap q(t))_*W_\infty=M .                    \tag{2}
$$
In particular $W_\infty$ handles **all** selectors in $Y$. This decides the first alternative in [Position §2](position.md) for this choice of the lifts. It still has an external nonconstant selector below $t\cap a$ almost everywhere.

Enumerate $Y$ externally by $e:b\to Y$. At inaccessible $i\in(a,b)$ take the list of length $i$ whose entry $A_\xi$ is $e(\xi)$ when it is a $W$-positive subset of $J$, its complement in $J$ when it is a negative subset, and $J$ for other entries. Both lists $e|i$ and $\vec A$ belong to $Y$ by short sequence closure. The set
$$
                   A^*=\{t\in J:\forall \xi\in t\cap i\
                                                (t\in A_\xi)\}
$$
lies in $D$. Otherwise the least offending index is a selector in $Y$ on the complement. Extend by a default and take its constant value, contradicting positivity of the corresponding entry.

Invoke (1) with $\theta=i$, $A=A^*$, and a target coding both lists and $i$. Additional targets such as $X'\cap V_i$ for any external $X'\subseteq V_b$ may be included in the same tuple. Write $l_i:X\to Y$, $h_i=l_i|V_a$, $h_i(\gamma_i)=i$, $S_i=h_i\,''a$. Choose the full measure $W_i$ of [Profiles §§1–3][P] in the lifted version using all source graphs in $X$. The only requirements for that construction are elementarity, the correct open ranks, short sequence closure, and supercompactness of $a$. Then
$$
                         W_i|i=W|i,\qquad
                         A_\xi\in W_i\quad(\xi<i).                 \tag{3}
$$
For the first identity use the moved distribution of intersection with $\gamma_i$. For the second let $\vec A=l_i(\vec B)$, with length $\gamma_i$ downstairs. At each $v<\gamma_i$, $h_i(v)\in S_i\cap i$. Thus $S_i\in A_{h_i(v)}=l_i(B_v)$ by the choice of $A^*$. Every $B_v$ is positive for the source seed. The incidence calculation of Profiles (3), or the bounded function $x\mapsto\{v<\gamma_i:x\in B_v\}$, now gives positivity for **every** $\xi<i$, including indices outside $h_i\,''\gamma_i$.

As in Cut, keep a $\pi$-large set of spaced indices with constant lower data and homogeneous off-diagonal answers. For clarity, the comparison proof needs the common reflection failure and the moves of the choices at $r_i$ to their correct values at $a$. The latter follows from elementarity of the true open ranks. The former follows from (1). Old lower choices for different $r_i$ are fixed in advance and use only sets in $V_a$. The comparisons and their bounded projection tests therefore apply without assuming an additional higher-truth scheme on $l_i$. Cut §§1–2 now gives the selector $q$. Averaging and (3) give (2). In particular we now have $W_i|i=M|i$ at the index itself, as well as agreement at each smaller height. This also works with any **single** prescribed predicate $X'$ as in Cut, retaining the same $D$ and $M$.

In particular the cut index has **no representative in $Y$** for this average, since its distribution is nonprincipal. And the selector $t\mapsto p_{h_{q(t)}}(t)$ of [Measures §3](measures.md) is unbounded below $t\cap a$ modulo $W_\infty$, in the sense of exceeding each fixed $\xi<a$ separately. Thus even complete agreement on the lifted model and an almost huge tower on all bounded projections leave a specific external failure under the hypothesis $\neg W(a,b)$. This is a conditional separation. It gives no example establishing that the failure hypothesis is consistent with $P_*$.

[L]: ../normality/lifting.md
[P]: ../upper-seeds/profiles.md
[C]: ../upper-seeds/cut.md
