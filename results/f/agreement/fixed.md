> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement/fixed.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped; one phrase reworded neutrally. Not peer reviewed.

# Exact agreement at every bounded length, with the upper set fixed

Work in ZFC with the maps of [agreement][A] and [factorization][F]. The choices, the map, the upper set and an arbitrary old large set of allowed points may all be fixed in advance. We get simultaneous two-way agreement on any bounded part of the lower domain, and a coherent system of measures on these approximations. We do not get the desired inclusion on the whole domain.

## 1. Statement

Let $j:X\to Y$ have critical point $r$ with $j(r)=a$, $j(a)=b$. Assume the open restriction $h=j|V_a$ has the factor
$$
 i:V\to M,\quad i|V_a=h,\quad i(a)=\sigma=\sup h\,''a,\quad V_\sigma\subseteq M.
$$
Take $a$ supercompact. Put $S=h\,''a$ and let $U_0$ test old subsets of $I=\{x\subseteq a:\operatorname{otp}(x)=r\}$ at $S$ via $j$. Use the normal measure
$$
             \nu=\{Z\subseteq r:r\in h(Z)\}.
$$
It is defined on all subsets of $r$, and normality follows by evaluating regressive functions at $r$. For $x\in I$ write $e_x:r\to x$ for its increasing enumeration. Fix any $A\in U_0$, shrinking it by the old coding set $E$ in [A, §2][A], so $x\cap r=q_x$ is inaccessible on $A$.

Fix any sequence $\vec C$ with $C_q\subseteq\mathcal P_q(r)$ for inaccessible $q<r$, with empty defaults, and let $C=h(\vec C)(r)$. No stationarity is needed yet. For $q<r$ inaccessible consider the tree $T(q)$ with level $\alpha<r$ consisting of increasing sequences $s:\alpha\to a$ with the two properties
$$
\begin{split}
 &\exists x\in A\quad (q_x=q\ \land\ s=e_x\restriction\alpha),\\
 &\forall y\in\mathcal P_q(\alpha)\qquad
                    y\in C_q\ \longleftrightarrow\ s\,''y\in C.     \tag{1}
\end{split}
$$
Write $T_\alpha(q)$ for the level. A system of measures on levels is coherent if restriction to any earlier level pushes the later measure to the earlier one.

**Theorem.** Fix any normal measure $\mu$ on $a$. For $\nu$-almost every $q$, the following hold together.

* Every level of $T(q)$ is nonempty. Indeed for any $\eta<r$ there is a single node of length $\eta$ extending into every higher level, with the stronger measure property below.
* Given any $\eta<r$, there are coherent $a$-complete ultrafilters $W_\alpha$ on all the levels, with $W_\eta$ principal. For some normal measure $D$ on $r$ and $L\in D$ consisting of inaccessibles above $\eta$, at every $\delta\in L$ the measure $W_{\delta+1}$ is the product $W_\delta\otimes\mu$. Equivalently the product on pairs $(s,\xi)$ concentrates on valid concatenations, and concatenation pushes it to $W_{\delta+1}$.
* Moreover for any $\eta<r$ one can start above a fixed node at length $\eta$ and pass to a subtree above it in which every node extends to every higher level and at levels in $L$ every node has a $\mu$-large set of immediate successors. There is no level-preserving order map of this subtree to a branchless tree of height $r$ and size $<a$.

The measures in the second bullet can be required to concentrate on the subtree in the third. The order of the choices matters. The fixed principal node need not be the same when $\eta$ varies.

If the sequence is chosen as in [agreement][A], **any cofinal branch through any one of these trees proves $W(r,a)$**, even if the union of its ranges does not belong to $A$. Indeed the branch gives an increasing $e:r\to a$. Every member of $C_q$ is bounded in $r$, so $e\,''y\in C$ for every $y\in C_q$. Pull back each local test along $e$ and use weak stationarity of $C_q$. This gives reflection of $C$ on $\operatorname{ran}(e)$, contradicting its defining property if $W(r,a)$ fails. Then the full default gives the original inclusion at every point of $E$.

## 2. Why the exact tree works

First fix $\mu$ on $a$. Work at $i(T)(r)$ in $M$, regarding $T$ as the indexed family. Its lower comparison set is $i(\vec C)(r)=C$, whereas its upper comparison set is $i(C)$. They play different roles. For $\gamma<a$ put $p_\gamma=h\restriction\gamma$ on ordinals. Each $p_\gamma$ belongs to $V_\sigma$. We claim
$$
                  p_\gamma\in i(T)(r)_\gamma\qquad(\gamma<a).      \tag{2}
$$

For the first line of (1) form in $X$ the relation $R$ of pairs $(q,s)$ that pass that line, with length $<r$. It is a subset of $V_a$. In $Y$ we have $(r,p_\gamma)\in j(R)$, witnessed by $S$, since $S\cap a=r$ and $S\in j(A)$. For every old $R\subseteq V_a$ we have
$$
                          j(R)\cap V_\sigma=i(R)\cap V_\sigma .
$$
Indeed restrict $R$ first to $V_\beta$ for a sufficiently high $\beta<a$. The restriction is in $V_a$ where both maps agree, and the image ranks exhaust $V_\sigma$. This proves the required existential assertion in $M$ without requiring $S\in M$.

For the second line every $y\in\mathcal P_r(\gamma)$ belongs to $V_a$, and $p_\gamma\,''y=i(y)$ since $|y|<r$. Thus
$$
               y\in C\quad\longleftrightarrow\quad
                  p_\gamma\,''y\in i(C).
$$
All the small sets here are computed correctly by rank agreement. This proves (2). Unlike $R$, the whole tree can be external to $X$.

For any prescribed $\eta'<a$ first restrict $i(T)(r)$ to the nodes comparable with $p_{\eta'}$. This parameter is in $M$ and the external chain is retained. Apply the pruning of [trees §3](trees.md) with this starting tree and the inaccessibles above $\eta'$ as initial candidate levels. The diagonal estimate there uses the successor measure $i(\mu)$. By (2) the same least-removal argument keeps every $p_\gamma$. Now apply [trees §5](trees.md) to the stabilized tree. This uses supercompactness of $\sigma$ in $M$. It gives the coherent measures supported on that subtree and hence also on the original tree, principal at $\eta'$ since that level in the subtree is a singleton. The normal level measure in $M$ is $\mu$ itself. It belongs to $V_\sigma$ and normality is computed correctly. The small-tree assertion follows by taking the unique almost constant image at each level, using completeness and coherence.

This proves the displayed theorem in the image at $q'=r$ for every $\eta'<a$. By elementarity and the definition of $\nu$ the source conclusion follows. We fixed $\mu$ before taking the $\nu$-large set. No intersection over all such $\mu$ is used.

An optional strengthening is to require the $x$ in (1) to have $\operatorname{ran}(s)$ as the initial part of the ordinal action of an elementary map $V_r\to V_a$ with critical point $q$ sending $q$ to $r$, whose full ordinal range is $x$. Indeed the set of such $x$ is old large. Every candidate graph belongs to $V_a$, since $|V_r|=r<a$ and $a$ is regular. The source model also has the correct satisfaction relations for the two set structures, which are its elements. At $S$, the graph of $h$ itself belongs to $V_b$ by the corresponding size bound and verifies the requirement in $Y$. Thus one can intersect $A$ with this extra set before applying the proof.

## 3. A limit model and the position of the missing branch

Here is what taking the limit actually gives. Use a system in §1 at a fixed $q$ and $\eta$. Form
$$
                     k:V\to N=\varinjlim_{\alpha<r}
                                   \operatorname{Ult}(V,W_\alpha)
$$
with the elementary factor maps given by restriction. Classes are represented by $(\alpha,f)$ with $f$ a function on $T_\alpha(q)$, and are compared by pulling to any common later level. This is well-founded. A countable descent would be witnessed in a single later ultrapower by regularity of $r$, contradicting countable completeness. Predecessors of each class form a set up to equivalence since at each later level one may bound the values by the union of the original range, with a default. Take the transitive collapse.

Every ordinal below $a$ is fixed by $k$. This follows by induction since any representative into such an ordinal is almost constant at its own level. In fact ${}^{<r}N\subseteq N$. For a sequence of length $\beta<r$ choose representatives at a common later level, and use their pointwise $\beta$-sequence as one representative, since $k(\beta)=\beta$ and the indices are fixed.

At each level $\alpha$ let $u_\alpha$ be the image in $N$ of the identity representative there. Then $u_\alpha\in k(T(q))_\alpha$ and $u_\gamma\restriction\alpha=u_\alpha$ for $\alpha<\gamma$. Write $u=\bigcup_{\alpha<r}u_\alpha$, taking the union **externally**. It is strictly increasing and
$$
            y\in C_q\quad\longleftrightarrow\quad u\,''y\in k(C)
                          \qquad (y\in\mathcal P_q(r)).             \tag{3}
$$
Indeed $k$ fixes $C_q$ and each $y$ by rank, and we can read the comparison at any level beyond $y$.

**The range of $u$ is cofinal in $k(a)$.** Given $\zeta<k(a)$ take a representative $f:T_\alpha(q)\to a$. Pick $\delta\in L$ above $\alpha$. For every predecessor $s$ at level $\delta$, a $\mu$-large set of successors $\xi$ satisfies $\xi>f(s\restriction\alpha)$. Thus by the product law $u(\delta)>\zeta$. In particular
$$
              \operatorname{cf}^V k(a)=r,\qquad
              \operatorname{crit}(k)=a,\qquad u\notin N.          \tag{4}
$$
For the first claim use regularity of $r$ in $V$. For the second, $k(a)=a$ would contradict that cofinality, and the smaller ordinals are fixed. For the third, $N$ regards $k(a)$ as regular above $r$.

Equations (3) and (4) hold even if $W(r,a)$ is true. Seeking the whole branch **of identity representatives** inside this limit model is therefore impossible. This leaves open a different branch or a further factor embedding discontinuous at $k(a)$, which could introduce a bound for the pointwise image of $u$.

## 4. What works on an old large set of actual points

Return to the original $j$ and the choice rule in [A]. In particular $C$ is weakly stationary whether or not $W(r,a)$ holds. Write
$$
       G_x=\{y\in C_{q_x}:e_x\,''y\in C\}\qquad(x\in E).
$$
We can meet lists of tests that depend on $x$. The witnesses can even be taken from one bounded part of the fixed upper set.

**Proposition.** Suppose $x\mapsto\mathcal L_x$ belongs to $X$ and each $\mathcal L_x$ on $E$ consists of fewer than $r$ functions $[r]^{<\omega}\to r$. There are $\beta<a$ and $B\in U_0$, $B\subseteq A$, such that for every $x\in B$ and every $d\in\mathcal L_x$ some $y\in G_x$ is closed under $d$ and satisfies $e_x\,''y\subseteq\beta$.

In the target $j(\mathcal L)_S$ contains fewer than $a$ tests on $a$. These size statements are correct by the rank bounds in the two models. For each such test choose a closed $y\in C$. By regularity all the chosen sets are contained in one $\beta<a$. Set $D=C\cap\mathcal P_r(\beta)$, an element of $V_a$ even when $C\notin X$. The following set belongs to $X$.
$$
 B=\{x\in A:\forall d\in\mathcal L_x\ \exists y\in C_{q_x}\
        [\,y\text{ closed under }d\ \land\ e_x\,''y\in D\,]\}.
$$
At $S$ the lower comparison set is $j(\vec C)(r)=C$. The chosen witnesses work since $e_S\,''y=j(y)\in j(D)$. Hence $B\in U_0$.

In fact the same proof works for lists of **arbitrary size** if $j(\mathcal L)_S$ has a family of fewer than $a$ members of $C$ meeting all its tests. The exact property of the list that is used is a bounded choice of witnesses. For every $\beta<a$ the set $\mathcal P_r(\beta)$ has size $<a$.

There is a second version allowing many tests. Suppose $C$ belongs to every normal fine $r$-complete measure on $\mathcal P_r(a)$, as can be arranged by [the refined choices](prediction.md). Suppose an old assignment supplies for each $x\in E$ a function
$$
             F_x:[r]^{<\omega}\longrightarrow\mathcal P_{q_x}(r).
$$
On some $B\in U_0$ inside $A$ there is at each $x$ **one** $y\in G_x$ with $F_x(t)\subseteq y$ for all finite $t\subseteq y$. At $S$ the function takes values of size $<r$. A normal fine measure concentrates on sets closed under that function. To see this, fix an offending finite argument by normality and completeness, then include every member of its value by fineness and completeness. Thus some $y\in C$ works. Use a bound for this one $y$ in the preceding transfer. Here we use the existence of the normal fine measure, available by the [trace lemma][T].

In particular suppose the desired inclusion fails under the default rule, so $C$ reflects nowhere. On each $x\in E$ let $d_x$ be any test on $r$ excluding the pullback of the trace of $C$ on $x$. For **every** old $\mathcal L$ as in the proposition, a single old large set forces $d_x\notin\mathcal L_x$ everywhere on it. In the full-measure version, every old $F$ as above misses at least one value of $d_x$ at every point of an old large set. These assertions allow the large set to depend on the attempted approximation.

## 5. Evading both kinds of approximation is insufficient

One external assignment evades **both** kinds of old approximation in §4 on old large sets. Yet it still has a closed witness in $G_x$ on an old large set. This works with $C$ merely weakly stationary.

Enumerate the old assignments of both kinds together in length $a$, using $|X|=a$. At index $\xi$ inspect the image of that assignment at $S$. For a list take all the outputs of its tests on the singleton $\{\xi\}$. For the second kind take the set of permitted outputs there. In either case this gives a subset of $a$ of size $<a$. Choose $g(\xi)<a$ outside it. Define the external test on $r$ at $x$ by
$$
       d_x(\{\alpha\})=e_x^{-1}(g(e_x(\alpha)))
$$
when defined, and use zero otherwise, including on nonsingletons.

For each fixed $\xi$ require $x$ to contain $\xi,g(\xi)$ and the candidate outputs at the singleton of $e_x^{-1}(\xi)$ to omit $e_x^{-1}(g(\xi))$. This is an old requirement using only those two ordinals and the corresponding old assignment. At $S$ the preimages of $j(\xi),j(g(\xi))$ are $\xi,g(\xi)$, so the requirement is old large. On it the chosen $d_x$ evades that approximation.

Nevertheless take $y\in C$ closed under $g$ and containing zero, using the singleton and empty-set inputs of one test. On an old large set $x$ contains $y$ and zero and $e_x^{-1}[y]\in C_{q_x}$, by evaluating at $S$ and using $j(y)=j\,''y$. On that set $e_x^{-1}[y]$ is closed under $d_x$ and belongs to $G_x$. Thus the difficulty is to handle genuine exclusion tests. Avoiding all the old approximations by itself is compatible with agreement on a fixed witness.

[A]: ../bounded-reflection/agreement.md
[T]: ../selector-lists/reflection.md
[F]: ../rank-and-extensions/factor.md
