> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/tower.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Extending a tower while keeping the base ordinal fixed

Assume $a$ is supercompact and
$$
              h:V_a\longrightarrow V_\sigma,\qquad
              \operatorname{crit}(h)=r,\quad h(r)=a,\quad
              \sup h\,''a=\sigma
$$
is cofinal elementary as in [minimal heights][M]. We use $V_\sigma$ actual, with the tests at $(r,a)$ computed correctly. This holds by [the cofinal factorization][F]. Neither a covering nor old predicates are needed for the main implication.

## 1. The tower and its extensions

For $r\le\lambda<a$ an ordinal put
$$
 \begin{aligned}
 U_\lambda&=\{A\subseteq\mathcal P_r(\lambda):h\,''\lambda\in h(A)\},\\
 \mu_\lambda&=h(U_\lambda).
 \end{aligned}
$$
All the objects to which $h$ is applied belong to $V_a$. Each $U_\lambda$ is normal fine and $r$-complete, by the pointwise seed. For example any selection at the seed has the form $h(\alpha)$ for some $\alpha<\lambda$. The projection to a smaller index is by intersection. Thus the $\mu_\lambda$ are coherent normal fine $a$-complete measures on $\mathcal P_a(h(\lambda))$, cofinally many heights below $\sigma$. The required subsets, functions and measure tests are in $V_\sigma$, using $h(\lambda+\omega)<\sigma$. Their common projection by $z\mapsto z\cap a$ is $\mu=h(\nu)$, where
$$
                  \nu=\{A\subseteq r:r\in h(A)\}.
$$
Indeed $(h\,''\lambda)\cap a=r$. These ordinal projections use an arbitrary default when the intersection is not an ordinal.

There is always a fine $a$-complete ultrafilter $W$ on $\mathcal P_a(\sigma)$ projecting to each $\mu_\lambda$. Average the $\mu_\lambda$, viewed as measures supported on subsets of their respective heights, over any uniform $a$-complete measure on $a$ restricted to the tail $[r,a)$. Every prescribed projection is correct on a tail by coherence.

Write $m:V\to N$ for the ultrapower by such a $W$, $Z=[z\mapsto z]_W$ and
$$
                     d=Z\cap m(a)=[z\mapsto z\cap a]_W.
$$
Here $d$ is an ordinal, $a\le d<m(a)$ by fineness and the size of $Z$, and $\operatorname{crit}(m)=a$. The extra condition to consider is
$$
                                    d=a.                         \tag{1}
$$
Equivalently every function of the **whole** $z$ with value in $z\cap a$ almost everywhere is almost everywhere constant. This is the ultrapower description of the ordinals below $d$. Merely projecting to the normal $\mu$ gives the corresponding property for functions of $z\cap a$ alone. In any local ultrapower $m_\lambda$ by $\mu_\lambda$, the intersection of its identity seed with $m_\lambda(a)$ is $a$ by normality. Hence the factor $\ell_\lambda$ into $N$ sends $a$ to $d$ and fixes every smaller ordinal. Condition (1) says it also fixes $a$.

## 2. A sufficient condition for weak reflection

**Theorem.** If such an extension satisfies (1), then $W(r,a)$ holds.

**Proof.** Suppose it fails. As in [the original inclusion][A], take a sequence $\vec C$ of length $r$ choosing counterexamples at $(q,r)$ for inaccessible $q<r$ whenever possible, with full defaults. Set $D=h(\vec C)$. By elementarity and correctness $D$ makes the analogous choices at $(p,a)$ for $p<a$. In particular
$$
                         B=D(r)
$$
is an actual weakly stationary counterexample at $(r,a)$. We use weak stationarity for closure under single-valued functions on finite subsets.

We need that $m(D)(a)$ is a counterexample in $N$. To check this, let $T$ be the set of $q<r$ where $C_q$ is a counterexample. We have $r\in h(T)$, hence $T\in\nu$ and $h(T)\in\mu$. Since $W$ projects to $\mu$, $d\in m(h(T))$. By (1) this says exactly that $m(D)(a)$ is a counterexample at $(a,m(a))$ in $N$.

For $y\in B$ take $r\le\lambda<a$ with $y\subseteq\lambda$ and put
$$
 A_{\lambda,y}=\{x\in\mathcal P_r(\lambda):x\cap r\text{ is an ordinal and }
          \{\operatorname{otp}(x\cap\xi):\xi\in y\}\in C_{x\cap r}\}.
$$
This set belongs to $U_\lambda$. At the seed $h\,''\lambda$ the index is $r$, the moved $y$ is $h\,''y$ by $|y|<r$, and the indicated order types recover $y$ itself. Consequently $h(A_{\lambda,y})\in\mu_\lambda$.

Define in $N$
$$
                e(\xi)=\operatorname{otp}(Z\cap m(h)(\xi))
                            \qquad (\xi<a).
$$
The whole function belongs to $N$, since $m(h)(\xi)=m(h(\xi))$ for $\xi<a$. It is strictly increasing by fineness, and all its values are below $m(a)$ by the size of $Z$. Applying the last measure decision at $Z\cap m(h(\lambda))$ gives
$$
                         e\,''y\in m(D)(d)=m(D)(a).
$$
Indeed $m(h(y))=m\,''(h\,''y)$ by size, and intersecting $Z$ with $m(h(\lambda))$ preserves all the order types in this test. For any test in $N$ on $e\,''a$, pull it back to $a$ and apply weak stationarity of $B$ in $V$. The resulting $y\in B$ belongs to $V_a\subseteq N$, so $e\,''y$ witnesses closure in $N$. This gives reflection there at a set of order type $a$, a contradiction. $\square$

[A]: ../bounded-reflection/agreement.md
[F]: ../bounded-reflection/rank.md
[M]: ../lift-barriers/minimal.md

In this argument one can omit all projection tests except the positive $h(A_{\lambda,y})$ used above and the test $h(T)\in\mu$ pulled back to the full domain. The proof uses those decisions together with fineness, $a$-completeness and (1).

## 3. Why the extra condition matters

The simple average in §1 always fails (1). For $z\in\mathcal P_a(\sigma)$ put
$$
                  F(z)=\min\{\lambda\in[r,a):z\subseteq h(\lambda)\}.
$$
It exists by $\operatorname{cf}(\sigma)=a$. For each $\lambda$, $\mu_\lambda$ gives measure one to $F(z)\le\lambda<z\cap a$. Thus $F(z)<z\cap a$ almost everywhere for the average. However $F$ cannot be almost everywhere constant for any fine measure, by requiring $h(\alpha)\in z$ for each $\alpha<a$.

In some cases every extension fails (1). Use [M, §6][M] under its unbounded covering hypotheses. For one normal measure $\mu$ on $a$, projecting from supercompactness at every height, there are cofinally high towers as above with this same base projection, arising from maps with $\neg W(r,a)$. For each such tower §2 rules out (1) for every extension. Thus coherence of all bounded projections and even the indicated global extendibility of their common base measure do not suffice.

## 4. A barrier to using an old tower code

Suppose now $h$ comes from an actual covering $H:B_a\to B_b$. If an unbounded subsequence of the **lower** tower $(U_\lambda)$, with its indices, were old, applying $H$ to its code would give a normal fine extension of the upper tower. Indeed choose one moved index $\theta>\sigma$ and project the measure there to $\sigma$. Coherence below $b$ gives all the required projections, first at the moved indices and hence everywhere. Normal fineness gives (1).

But this code cannot be old for any covering whose open map hits $B_a$ as an element. For every $x\subseteq r$, $\alpha<a$ and coded $\lambda>\alpha$,
$$
  \alpha\in h(x)\quad\Longleftrightarrow\quad
       \{z\in\mathcal P_r(\lambda):\operatorname{otp}(z\cap\alpha)\in x\}
                                      \in U_\lambda .
$$
Thus $h(x)$ would be old by definable closure, for every $x\subseteq r$. If $B_a$ is in the range, so is $C=B_a\cap\mathcal P(a)$ since $h(r)=a$. It has size $a$ in the target open rank by the size of $B_a$ and its inclusion of $V_a$. Its preimage is a family of at most $r$ subsets of $r$. Choose $x\subseteq r$ outside that family. Then $h(x)\notin C$, a contradiction. This is the size obstruction from [the weak amenability calculation][L] applied to a tower.

## 5. Bounded selector images

One might try to use the same point $X=e\,''a$ for hugeness. For ordinals $t$ let $I_t$ denote the subsets of $t$ of order type $r$. Fix any selector $f:I_a\to a$, with $f(x)\in x$. Put $F(\lambda)=h(f|I_\lambda)$ for $\lambda<a$. Suppose (1) holds.

For each $r\le\lambda<a$, use a local stage $\rho>\lambda$ sufficiently large that $h(f|I_\lambda)$ belongs to its ultrapower. For example, take $\rho$ larger than the hereditary size of $f|I_\lambda$ and $\lambda$. The ultrapower by $\mu_\rho$ is closed under $h(\rho)$-sequences, which suffices by coding transitive closures. The local images $\ell_\rho(h(f|I_\lambda))$ select from sets of order type $a$, because $\ell_\rho$ fixes $a$. But their arguments must be subsets of $\ell_\rho(h(\lambda))=e(\lambda)$. This equality follows by representing $h(\lambda)$ in the local ultrapower as the order type of the intersection of its identity seed with $m_\rho(h(\lambda))$, then applying the factor. Hence $X$ lies outside every such domain, even after taking the union of the graphs.

On the other hand $m(F)(a)=m(h)(f)$, since $m(f)$ restricted to subsets of $a$ of order type $r$ agrees with $f$. Indeed those subsets are bounded in $a$ and individually fixed, as are the selected values. This last function takes arguments of order type $m(h)(r)=m(a)>a$, again excluding $X$. These checks leave open whether another construction can give simultaneous selector decisions from (1). The next section gives simultaneous decisions for a restricted family.

[L]: ../normality/lifting.md

## 6. The exact normal measure obtained on the lower direct limit

In fact (1) does give a normal measure for **all selectors in one transitive class model**. This measure is never weakly amenable over that model. We give the details since the two successive images of $r$ play different roles.

Let $i:V\to M$ be the cofinal factor of $h$, with $i|V_a=h$, $i(a)=\sigma$, $V_\sigma\subseteq M$. Put $s_\lambda=i\,''\lambda$. In $M$ take the elementary hull consisting of the representatives
$$
                       i(F)(s_\lambda),\qquad
                F:\mathcal P_r(\lambda)\to V,\quad r\le\lambda<a.
$$
Here the hull is formed externally. Smaller seeds are recovered from a common larger one by intersection with the corresponding $i(\lambda)$. For elementarity, at a common support choose witnesses pointwise for each true instance in $V$, then apply $i$ and evaluate at the seed. Collapse the hull, writing $\pi:N_*\to M$ for its inverse collapse and $J:V\to N_*$ for the factor with $\pi J=i$. This is the direct limit by the $U_\lambda$. For set-sized formulations the predecessor classes of a representative can be computed using functions whose values lie in the union of its range, with a default off the relevant large set.

The hull contains $a=i(r)$ and every $\alpha<a$ by $\alpha=\operatorname{otp}(s_\lambda\cap i(\alpha))$ for $\lambda>\alpha$. Thus $\pi$ fixes all ordinals through $a$ and $J(r)=a$. It is useful also that $V_a\subseteq N_*$ and $\pi$ fixes it pointwise. Indeed the hull is closed under sequences of length $\gamma<a$. Move all representatives to a common support $\lambda>\gamma$, apply $i$ to the family of representing functions, read the indices along $s_\lambda\cap i(\gamma)$ in order, and evaluate the corresponding functions at $s_\lambda$. This gives the sequence in the hull. Induct on rank using the fact that every element of $V_a$ has size less than $a$ to obtain the claim about $V_a$.

Given the extension $W$ of §1, put $Z_\lambda=Z\cap m(h(\lambda))$. Write $M'$ for the class inside $N$ obtained by moving the set parameter defining the cofinal factor $M$ (equivalently use the moved extender). For each formula $m|M:M\to M'$ is elementary by relativization, and $V_{m(\sigma)}^N\subseteq M'$. In particular $Z_\lambda$ and $X$ are in $M'$, since they are bounded by $m(h(\lambda))$ and $m(a)$ respectively. Define
$$
       k:N_*\longrightarrow M',\qquad
       k(b)=m(i(F))(Z_\lambda)
          \quad\text{if }\pi(b)=i(F)(s_\lambda).
$$
For any formula at a common support, let $A\subseteq\mathcal P_r(\lambda)$ be the truth set in $V$ on the representing functions. The test in the hull is $A\in U_\lambda$. The test in $M'$ is $Z_\lambda\in m(i(A))$, equivalent to $h(A)\in\mu_\lambda$, exactly the same decision. This proves well-definedness and elementarity. Constants give $kJ=mi$. The order-type representations above give $k(\alpha)=e(\alpha)$ for every $\alpha<a$. Hence, assuming (1),
$$
              \operatorname{crit}(k)=r,\qquad k(r)=a,\qquad
              k(a)=k(J(r))=m(a),\qquad k\,''a=X\in M' .
$$

The domain $I_a$ from §5 is correct in $N_*$ since its elements are bounded subsets of $a$. Thus $X\in k(I_a)$, and
$$
       U^*=\{B\in N_*: B\subseteq I_a,\ X\in k(B)\}
$$
is fine, $r$-complete and normal for the predicates, small lists and selectors in $N_*$. For a selector its moved value at $X$ is some $k(\xi)$, giving a constant fiber. The issue is the model over which the decisions are made.

**Recovery of the lower tower.** For $A\subseteq\mathcal P_r(\lambda)$ let
$$
       B_{\lambda,A}=\{x\in I_a:x\cap\lambda\in A\}.
$$
We claim
$$
                    B_{\lambda,A}\in U^*\iff A\in U_\lambda.       \tag{2}
$$
This needs a calculation of $k(A)$, since the representative for $A$ need not be constant. For a set $x$ of ordinals let $c_x(\xi)=\operatorname{otp}(x\cap\xi)$ on $x$. Use
$$
        F_A(x)=\{c_x\,''y:y\in A,\ y\subseteq x,\ |y|<x\cap r\}
$$
on $\mathcal P_r(\lambda)$, with empty default if $x\cap r$ is not an ordinal. Then $i(F_A)(s_\lambda)=A=\pi(A)$. Indeed $s_\lambda\cap a=r$, and every subset of $s_\lambda$ of size less than $r$ is $i(y)=i\,''y$ for a $y\in\mathcal P_r(\lambda)$. The order collapse sends it back to $y$.

Now $k(A)=m(i(F_A))(Z_\lambda)$. The condition for $B_{\lambda,A}\in U^*$ is $k\,''\lambda\in k(A)$. The unique subset of $Z_\lambda$ which collapses to $k\,''\lambda=e\,''\lambda$ under $c_{Z_\lambda}$ is
$$
                     m\,''s_\lambda=m(s_\lambda).
$$
This follows from fineness and the formula for $e$, and $|s_\lambda|<a$. This subset has size less than $a=Z_\lambda\cap m(a)$ in $N$. Thus the condition is precisely $m(s_\lambda)\in m(i(A))$, equivalent to $A\in U_\lambda$. This proves (2).

**Non-amenability.** The list of all $B_{\lambda,A}$ in (2) can be indexed in length $a$ inside $N_*$, since the pairs $(\lambda,A)$ constitute a definable subset of $V_a$ and $a$ is inaccessible there. If $U^*$ were weakly amenable, meaning that the set of positive indices of every such list belonged to $N_*$, (2) would put the entire tower $\vec U=\langle U_\lambda:r\le\lambda<a\rangle$ in $N_*$.

But $\vec U\notin N_*$. Otherwise $N_*$ could enumerate its own power set of $a$ in length $a$. For any $b\subseteq a$ in $N_*$, represent $\pi(b)=i(F)(s_\lambda)$ with $F:\mathcal P_r(\lambda)\to\mathcal P(r)$, modifying off a large set since $\pi(b)\subseteq a=i(r)$. Such $F$ is in $V_a$. For each $\alpha<a$ choose $\rho< a$ above both $\alpha$ and $\lambda$. Then
$$
 \alpha\in b\quad\Longleftrightarrow\quad
 \{z\in\mathcal P_r(\rho):\operatorname{otp}(z\cap\alpha)\in F(z\cap\lambda)\}
                                                        \in U_\rho .
$$
Indeed evaluate at $s_\rho$ and use $\pi(\alpha)=\alpha$. The right side would give a uniform enumeration inside $N_*$ using the $a$ many possible bounded representatives, contradicting Cantor's theorem there.

Thus this particular seed does not give a huge measure **belonging to $N_*$**. Non-amenability over $N_*$ alone does not rule out an extension acting on all ambient predicates.
