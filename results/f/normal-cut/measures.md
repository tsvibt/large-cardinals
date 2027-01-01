> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/measures.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped. Not peer reviewed.

# A fixed normal cut, its predecessors and the factor that moves the base

Use [Cut][C] and [the original hypotheses][O] with $a$ supercompact. Fix **any** normal nonprincipal measure $\pi$ on $b$. Write
$$
 j=j_\pi:V\to N,\qquad d=j(b),\qquad L=\mathcal P_a(b).
$$
The following strengthens Cut in three ways.

* The fully normal measure $M$ on $L$ can be fixed **before** prescribing $X\subseteq V_b$. We get many successor-rank maps hitting $X$ with this same output. The component measures on small subsets of $i$ are fixed modulo $\pi$.
* $M\in N$. The normal fine $a$-complete measures on $L$ in $\operatorname{Ult}(V,M)$ have strict common upper bounds there for lists of length at most $b$, under the Mitchell order. One can keep all the bounded projections of $M$ and any $b$ more decisions. In particular there is a chain of length $b^+$ with the same bounded projections, strictly below $M$.
* Under failure of $W(a,b)$ the cut has an exact iterated ultrapower description. An explicit external selector below $t\cap a$ shows that the factor from the normal cut to the averaged measure has critical point **exactly $a$**. This happens even when every selector in the fixed lifted model below the cut has a constant fiber.

The first two assertions need no failure hypothesis. We treat the actual measures in $V$. We distinguish assertions about higher projections made internally in $N$.

## 1. Fixing the output while retaining coverage

Use the lift $X_a,Y=X_b$ of [Lifting][L]. Thus $|Y|=b$, $Y$ is transitive, contains $V_b$ as a subset, and is closed under sequences of length less than $b$. The available elementary lifts $X_a\to Y$ cover $Y$ and restrict to original coverings on $B_a$. For the version without the lift, one can work just with $B_a,B_b$ and tagged codes throughout.

In $N$ the moved lifts $l:X_a\to j(Y)$ cover $j(Y)$, where $j(X_a)=X_a$ by transitivity and size. Write $h=l|V_a:V_a\to (V_d)^N$, $r=\operatorname{crit}(h)$, $h(r)=a$. Require $b$ in the range, say $h(\gamma)=b$ with $r<\gamma<a$. Here $\gamma$ is inaccessible since $b$ is inaccessible in $N$. Put
$$
 s=h\,''\gamma,\qquad
 U_h=\{A\subseteq\mathcal P_r(\gamma):s\in h(A)\},\qquad M_h=h(U_h).
$$
The seed is in $\mathcal P_a(b)$, $U_h\in V_a$ is normal fine $r$-complete, and $M_h$ is normal fine $a$-complete on $L$ in $N$. These statements use the pointwise seed for $U_h$ and elementarity for $M_h$. Since $N$ is closed under $b$-sequences and $|L|=b$, it contains all subsets of $L$ and all the relevant normality and completeness tests. Thus $M_h$ is an actual full measure.

**Claim.** There is one $M$ in $N$ for which the subclass with $M_h=M$ still covers $j(Y)$.

Work inside $N$. If every possible output $m$ loses some target $z_m\in j(Y)$, form the function $m\mapsto z_m$. The outputs are contained in a fixed rank below $d$ and number less than $d$, since $d$ is inaccessible in $N$. The function belongs to $j(Y)$ by transitivity, closure under sequences of length less than $d$ and the ZFC axioms there. Hit it together with $b$. The output $M_h$ of this lift is itself in the range, so evaluating the function hits $z_{M_h}$, a contradiction. This is the diagonal argument of [Minimal, §6][D] applied to the small-subset measures. For the unlifted version enumerate the possible outputs by a bijection in $(V_d)^N$ and hit that enumeration together with the short tagged list of missed targets and $b$.

For **every** $z\in j(Y)$, $M$-almost every $s\in L$ occurs as $h\,''\gamma$ for such a lift hitting $z$. Indeed, for any $T\in M$ hit $(z,T)$ with this subclass. Since $T\in(V_d)^N$, the preimage of $T$ is in $V_a$ and belongs to $U_h$, giving $s\in T$. This argument is internal to $N$ and all subsets of $L$ are there. In particular $z$ can include any actual $X\subseteq V_b$, since $|V_b|=b$ and $(V_{b+1})^N=V_{b+1}$. Restriction to $V_{\gamma+1}$ hits $X$ in the true $V_{b+1}$.

In $N$, $M$ projects from supercompactness of $a$ at every height $\theta$ with $b\le\theta<s(d)$, including $d$. Indeed even for a single lift, for each $\gamma\le\eta<a$ derive the normal measure at $h\,''\eta$ on $\mathcal P_r(\eta)$. It belongs to $V_a$ and projects to $U_h$. Thus $V_a$ sees the projection property at all heights from $\gamma$ onwards. Transfer by $h$ to $(V_d)^N$, then use $(V_d)^N\prec (V_{s(d)})^N$. We do not infer arbitrary external extensions of $M$ from this argument.

Finally write any of these lifts as $l=[i\mapsto l_i]_\pi$. The lifts $l_i$ can be taken to be original ones at almost all indices. On a $\pi$-large set $h_i(\gamma)=i$ for $h_i=l_i|V_a$ and the lower measure derived at $h_i\,''\gamma$ is $U_h$. This follows by Łoś, since $\gamma$, $r$ and $U_h$ are fixed by $j$. Thus
$$
                     [i\mapsto h_i(U_h)]_\pi=M.                       \tag{1}
$$
All choices for all $z$ have the **same** representing function in (1) modulo $\pi$, by equality in the ultrapower. This is pairwise agreement modulo $\pi$, with no intersection over all parameters asserted. By Łoś these individual measures on $\mathcal P_a(i)$ project from supercompactness in $V$ to every height below $s(b)$, including $b$, for $\pi$-almost every $i$. For an enumeration $p_\xi$ of the selectors in $Y$ include the tuple $\langle j(p_\xi):\xi<b\rangle$ in $z$. It is in $j(Y)$ by closure in $N$, and equals $j(\vec p)|b$. The representatives then hit the first $i$ selectors at almost every $i$, exactly as required by Cut. The same applies to $X$ using $X=j(X)\cap V_b$.

**Every proper projection retains coverage in $V$.** Fix $a\le\theta<b$ and any $y\in Y$. Use §1 in $N$ with the tuple $(j(y),\theta)$, and let $\eta=h^{-1}(\theta)<\gamma$. The normal measure derived at $h\,''\eta$ is the projection of $U_h$ by intersection with $\eta$. Thus its image by $h$ is $M|\theta$, the projection by intersection with $\theta$. Both $\theta$ and $M|\theta$ are fixed by $j$ since they have rank below $b$. By Łoś there is an original lift hitting $y$ and $\theta$ for which the analogous projection is exactly $M|\theta$. This is a separate choice of lift for each pair of parameters. For this one lift it also gives all projections indexed by smaller ordinals in its range.

## 2. Directed predecessors over all small subsets

Write $p\triangleleft q$ for normal fine $a$-complete ultrafilters on $L$ when $p\in\operatorname{Ult}(V,q)$. All ultrapowers here are transitively collapsed. For $s\in L$ let $r_s=s\cap a$, $\gamma_s=\operatorname{otp}(s)$ and $c_s:s\to\gamma_s$ be the increasing collapse. We use $s$ with $r_s$ an ordinal, an inaccessible cardinal, and $r_s<\gamma_s$, a large set for any such $q$. Use defaults elsewhere. Write
$$
       X\downarrow s=\{c_s\,''y:y\in X,\ y\subseteq s,\ |y|<r_s\},
                               \qquad X\subseteq L .
$$
For $F:L\to V_a$ whose values are normal fine $r_s$-complete measures on $\mathcal P_{r_s}(\gamma_s)$ for $q$-almost every $s$, put
$$
 A_F(q)=\{X\subseteq L:\{s:X\downarrow s\in F(s)\}\in q\}.
$$
This is exactly $[F]_q$. Indeed for $n=j_q$ the identity seed is $n\,''b$, and $n(X)\downarrow(n\,''b)=X$. Every subset of the seed of size less than $a$ is $n\,''y=n(y)$ for some $y\in L$. The ultrapower is closed under $b$-sequences, as is seen by applying $n$ to a list of representing functions and reading the indices in $n\,''b$ in order. It thus contains all the required tests. Every $p\triangleleft q$ has such a representative $F$ by Łoś, since the local measures have rank less than $a$.

Two useful size observations follow. First, $j_q(a)>b$ since $n\,''b$ has size $b$ in the ultrapower and belongs to $n(L)$. Second, if $p\triangleleft q$, then $j_p(a)<j_q(a)$. Inside $\operatorname{Ult}(V,q)$ the ultrapower ordinal $j_p(a)$ is computed correctly from the order of functions $L\to a$ modulo $p$, all of which are there. The ordinal is below $j_q(a)$ since that cardinal is inaccessible there and exceeds $b$. This gives strictness and well-foundedness. Also all $F:L\to V_a$ belong to $N$ by closure, and the displayed operation is absolute between $N$ and $V$ for measures in $N$. In particular every predecessor of $M$ is in $N$.

**Theorem.** For any list of at most $b$ representatives $F_\xi$ with $A_{F_\xi}(M)$ defined, and at most $b$ prescribed subsets $X_\xi$ of $L$, there is a measure $M'\triangleleft M$ satisfying
$$
           A_{F_\xi}(M')=A_{F_\xi}(M),\qquad
                     X_\xi\in M'\iff X_\xi\in M .
$$
The equalities include definedness. This is the version of [Chains, §1][A] for measures on $L$.

Pad both lists to length $b$, using only the tests if there are no representatives. In $N$ the lists belong to $(V_d)^N$ by closure. For $M$-almost every $s$ choose a lift as in §1 hitting both lists, with $s=h_s\,''\gamma_s$, $h_s(r_s)=a$, $h_s(\gamma_s)=b$, and $h_s(U_s)=M$, where $U_s$ denotes the seed measure of that lift. Set $M'=[s\mapsto U_s]_M$, using defaults. For $\xi\in s$, $X_\xi$ is hit and its preimage is $X_\xi\downarrow s$. Indeed $h_s$ sends $x\in\mathcal P_{r_s}(\gamma_s)$ to $c_s^{-1}\,''x$. Hence $X_\xi\downarrow s\in U_s$ iff $X_\xi\in M$. Fineness suffices for each $\xi$.

For the representatives, $\xi\in s$ gives the preimage $\bar F_{\xi,s}$ of $F_\xi$. Its domain is $\mathcal P_{r_s}(\gamma_s)$ and its values are in $V_{r_s}$, so
$$
           \bar F_{\xi,s}(x)=F_\xi(c_s^{-1}\,''x).
$$
Consequently $[s\mapsto\bar F_{\xi,s}]_M=F_\xi$, by evaluating this formula at the identity seed of $j_M$. Definedness of $A_{F_\xi}(M)$ transfers to the lower parameters, since this operation uses only the local test of being a measure on the specified domain almost everywhere. For $Z\subseteq\mathcal P_{r_s}(\gamma_s)$ the seed calculation gives
$$
\begin{aligned}
 Z\in A_{\bar F_{\xi,s}}(U_s)
 &\iff h_s(Z)\downarrow s\in F_\xi(s)\\
 &\iff Z\in F_\xi(s).
\end{aligned}
$$
The last identity uses the same pointwise formula for $h_s(x)$. For each fixed $\xi$ these equalities hold almost everywhere. Łoś and the absoluteness of $A_F$ to $\operatorname{Ult}(V,M)$ give the theorem.

In $N$ the new measure $M'$ also projects from supercompactness at every height below $s(d)$ above $b$. To see this first work below $d$, fixing a desired height $\theta$ and taking a supercompactness ultrapower $v$ in $N$ at a height $\rho<d$ large enough to compute the measure and projection tests at $\theta$ correctly, for instance $|V_{\theta+\omega}|^N$ for $\theta\ge b$. Choose it projecting to $M$. For $f(s)=U_s$ as above, $v(f)(v\,''b)=M'$. Indeed testing any $X\subseteq L$ at this seed uses $v(X)\downarrow(v\,''b)=X$, which gives exactly the $M$-decision defining $A_f(M)$. Each successful $U_s$ projects to all relevant heights below $a$ by the bounded tower argument of §1. Transfer to the seed gives the property for $M'$ at $\theta<v(a)$, correctly computed by the chosen closure. Thus $(V_d)^N$ sees all the required projections below $d$, and elementarity again gives the result through all heights below $s(d)$.

For $\theta<b$ there are fewer than $b$ subsets of $\mathcal P_a(\theta)$. Include the pullbacks of all these tests for all $\theta<b$ to keep **every bounded projection** fixed. Iterating the theorem upwards below $M$ for $b^+$ stages gives a chain $(M_\alpha:\alpha<b^+)$ with
$$
       M_\alpha=A_{F_\alpha}(M)=A_{F_\alpha}(M_\beta)
                                             \qquad(\alpha<\beta<b^+).
$$
At each stage there are at most $b$ earlier representatives. The entire construction can be performed in $N$, since $(b^+)^N=b^+$ by closure and the theorem's proof works internally. All members have the same bounded projections as $M$. This does not make each of them a fixed output of the covering subclass in §1.

## 3. Where the external selector occurs

Assume now $\neg W(a,b)$. Take the representatives of §1 hitting the successive selector lists, with any prescribed $X$ included. Use [Profiles][P] and Cut with these representatives. In detail, $W_i$ is the fine $a$-complete ultrafilter on $J=[b]^{\operatorname{otp}=a}$ of Profiles (using the lifted version for the selector lists in $Y$). Its projection to height $i$ is $h_i(U_h)$ by Profiles §3. The thinning and comparison in Cut use only $\pi$-large sets and do not require replacing the given lifts. In particular one has $q(t)=i$ modulo $W_i$ for $i$ in a set $T\in\pi$. With $W_\infty=\sum_\pi W_i$ this gives
$$
           q_*W_\infty=\pi,\qquad (t\mapsto t\cap q(t))_*W_\infty=M
$$
by (1) and Cut §4. Every selector in $Y$ below $q$ modulo $W_\infty$ has a constant fiber, since its component constants are below $i$ for $\pi$-almost every $i$.

Nevertheless there is an **external** selector $p$ such that for every $\beta<a$ separately
$$
              \beta<p(t)<t\cap a<q(t)\qquad\bmod W_\infty.          \tag{2}
$$
Use $p(t)=p_{h_{q(t)}}(t)$ with the individual selectors from Profiles §4, using $\min t$ when the index is outside $T$. At each $i\in T$ this agrees with $p_{h_i}$ modulo $W_i$. Failure of $W(a,b)$ is equivalent to failure at the lower pair for each covering. Thus (2) follows from Profiles (5). No selector in $Y$ dominates $p$ while remaining below $t\cap a$ modulo the average.

Write $m=j_M:V\to P$ and $w=j_{W_\infty}:V\to Q$. The factor
$$
             k:P\to Q,\qquad k([f]_M)=[t\mapsto f(t\cap q(t))]_{W_\infty}
$$
fixes every ordinal below $a$ and satisfies
$$
                k(a)=[t\mapsto t\cap a]_{W_\infty}>[p]_{W_\infty}\ge a.
$$
Indeed $s\mapsto s\cap a$ represents $a$ in the normal ultrapower, and $q(t)>a$ almost everywhere. Thus $\operatorname{crit}(k)=a$. The full normality of the cut and constancy for all bounded selectors in $Y$ coexist with movement of the base by this factor.

## 4. The order of the ultrapowers

Put $F=[i\mapsto W_i]_\pi$ in $N$. This is an ultrafilter there on $j(J)$ with projection at $b$ equal to $M$, by (1). The average satisfies the exact identities
$$
               Q=\operatorname{Ult}(N,F),\qquad w=j_F^N j .
$$
Indeed the iterated ultrapower is given by double functions $(i,t)\mapsto f(i,t)$ with the outer decision by $\pi$ and the inner by $W_i$. Every such function is equivalent to the function of $t$ alone given by $f(q(t),t)$, since $q(t)=i$ modulo the corresponding $W_i$. This identifies the full transitive collapses, not just the images of constants.

The factor $k$ has a more precise decomposition. Write $\ell$ for the factor in $N$ of the projection $F|b=M$, mapping $\operatorname{Ult}(N,M)$ to $\operatorname{Ult}(N,F)$. Then
$$
 \begin{aligned}
    \operatorname{Ult}(N,M)&=\operatorname{Ult}(P,m(\pi)),\\
                        k&=\ell\, j_{m(\pi)}^P.                     \tag{3}
 \end{aligned}
$$
Here is a verification of the intermediate model and maps. Closure of $N$ under $b$-sequences implies $j_M^N=m|N$, since every predecessor of a representative function in $N$ may be represented by an $L$-sequence of members of $N$ and so is in $N$. In particular the transitive collapses agree there. The restriction of $m$ to the class $N$ has values in the class defined in $P$ as the ultrapower by $m(\pi)$, by relativization to the definable ultrapower. Conversely for any $g:L\to N$ in $N$, write $g=j(h)(b)$ by normality of $\pi$. In $P$,
$$
         m(g)=j_{m(\pi)}^P(m(h))(m(b)).
$$
Moreover $m\,''b$ belongs to $\operatorname{Ult}(P,m(\pi))$. It is an element of $P$ of size $b$ there and is a set of ordinals, and this internal ultrapower is closed in $P$ under $m(b)$-sequences. Thus $[g]_M=m(g)(m\,''b)$ belongs to that class. For the opposite inclusion, every member of the latter class is of the form $j_{m(\pi)}^P(y)(m(b))$. Write $y=m(f)(m\,''b)$. Since $b<m(b)$,
$$
 j_{m(\pi)}^P(y)(m(b))
      =m(j(f))\big(j_{m(\pi)}^P(m\,''b)\big)(m(b)).
$$
To see directly that the right side belongs to $\operatorname{Ult}(N,M)$, observe that
$$
 j_{m(\pi)}^P(m\,''b)
    =\{m(j(\xi)):\xi<b\}=m\,''b ,
$$
since $j$ fixes each $\xi<b$ and the set is short. Also $m(j(f))$ and $m(b)$ are in $\operatorname{Ult}(N,M)$ and $m\,''b$ is its identity seed. This proves the equality of models. The same calculation for $y=m(f)(m\,''b)$ gives
$$
                   j_{m(\pi)}^P(y)=[j(f)|L]_M .
$$
Applying $\ell$ evaluates that representative at $t\cap b$ inside $N$. In the double presentation this gives $f(t\cap i)$ at component $i$, hence $f(t\cap q(t))$ modulo the average. This proves (3).

Finally the following ordinal separation holds:
$$
                       b<m(a)<m(b)<j(b)\le w(a).
$$
The first inequality is normal fineness as in §2. The third holds since $N$ computes $m(b)$ correctly and sees $j(b)$ inaccessible above $b$. For the last, in $N$ the identity seed of $F$ has order type $j_F^N(a)$ and contains $j_F^N\,''j(b)$ by fineness. In particular $\pi\notin P$, since otherwise the closure of $P$ under $b$-sequences would let it compute $j(b)$ correctly below its inaccessible $m(a)$. And $\pi\notin Q$, since $Q\subseteq N$ and $\pi\in N$ would similarly give $j(b)<j(b)$.

The first factor on the right in (3) fixes all ordinals below $m(b)$. The second factor is where movement of $a$ occurs. This describes the obstruction in the averaged construction, without showing either that $W(a,b)$ fails under the hypotheses or that every attempted extension must have such an obstruction.

[C]: ../upper-seeds/cut.md
[O]: ../rank-and-extensions/factor.md
[L]: ../normality/lifting.md
[P]: ../upper-seeds/profiles.md
[D]: ../lift-barriers/minimal.md
[A]: ../comparison-codes/chains.md
