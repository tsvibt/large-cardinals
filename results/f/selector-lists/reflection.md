> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-selector-lists/reflection.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A reflection criterion, and the cofinal trace supplied by F

This gives a combinatorial formulation of the two remaining questions. All proofs are in ZFC. The connection with F is through the proposed interpretation of $T_*$ and the [open-rank factorization][F].

## 1. Reflection for lists of length $a$

Write $\mathcal P_r(Z)=\{y\subseteq Z:|y|<r\}$. A selector satisfies $f(x)\in x$, and a measure handles a list if it makes each listed selector almost everywhere constant, separately.

Let $r<a$ be uncountable cardinals, $r$ supercompact up to $a$, and $I=\{x\subseteq a:\operatorname{otp}(x)=r\}$. For a set $Z$ call $B\subseteq\mathcal P_r(Z)$ weakly stationary if for every $d:[Z]^{<\omega}\to Z$ some $y\in B$ satisfies $d\,''[y]^{<\omega}\subseteq y$. This fixes the convention throughout. In particular the functions are **single-valued**. Say $B$ reflects weakly at $x\in I$ if $B\cap\mathcal P_r(x)$ is weakly stationary there.

**Theorem.** The following are equivalent.

1. Every list of $a$ selectors on $I$ is handled by some fine $r$-complete ultrafilter on $I$, allowed to depend on the list.
2. Every weakly stationary $B\subseteq\mathcal P_r(a)$ reflects weakly at some $x\in I$.
3. Every $B\subseteq\mathcal P_r(a)$ belonging to **all** normal fine $r$-complete measures there reflects weakly at some $x\in I$.

For $1\Rightarrow2$, suppose reflection fails. Choose $d_x:[x]^{<\omega}\to x$ witnessing failure at each $x$. For each finite $s\subseteq a$ take the selector
$$
 f_s(x)=
 \begin{cases}
 d_x(s)& s\subseteq x,\\
 \min x&\text{otherwise}.
 \end{cases}
$$
Handle these $a$ selectors together and let $d(s)$ be their almost constant values. For any $y\in B$ closed under $d$, use fineness and completeness to take $x$ containing $y$ with $f_s(x)=d(s)$ for all finite $s\subseteq y$. There are fewer than $r$ tests. Now $y$ contradicts the choice of $d_x$.

For $2\Rightarrow3$, every normal fine measure concentrates on the sets closed under any fixed $d$. Otherwise, on a measure-one set choose an offending finite $s\subseteq y$, fix its length by completeness and its entries by normality, then use fineness at $d(s)$.

For $3\Rightarrow1$, use [closure §3](closure.md). An unhandled list produces
$$
 B=\{y\in\mathcal P_r(a):\text{no }x\in I\text{ contains }y
                    \text{ with }f_i(x)\in y\text{ for all }i\in y\}.
$$
This belongs to all the measures, and on every $x$ even the unary function $i\mapsto f_i(x)$ prevents reflection. Use it on singletons, with any default on other finite sets. $\square$

In particular the test in item 3 needs only one weakly reflecting trace per set. Under item 1, for each weakly stationary $B$ the reflecting $x$ actually form a large set for **some** handling measure. If the nonreflecting $x$ were large for the measure handling the displayed selectors (using defaults elsewhere), intersect that set with the tests in the same proof.

There is also a diagonal strengthening of item 2. Given any sequence $\langle B_\alpha:\alpha<a\rangle$ of weakly stationary sets, there is a fine $r$-complete measure concentrating on the $x$ where **every** $B_\alpha$ for $\alpha\in x$ reflects weakly. On each bad $x$ choose an offending index $g(x)\in x$ and a function $d_x$ for it. Complete by defaults elsewhere. Under item 1 handle $g$ along with all the $f_s$ above. If the bad $x$ form a large set, the chosen index is constant there modulo the measure, say $\alpha$. Now the closure argument with $B_\alpha$ contradicts the choice of $d_x$. In particular any fewer than $r$ specified sets can be made to reflect simultaneously by fineness and completeness.

One must distinguish this from requiring a trace stationary for all usual clubs. For instance take $B$ consisting of $y$ with $r\in y$ and $|y|=|y\cap r|$ infinite. This meets every ordinary club on $\mathcal P_r(a)$ by alternately extending into the club and adding as many ordinals below $r$ as the current size, then taking a countable union. But on an $x\in I$ containing $r$, $x\cap r$ has size $<r$, so a cone requiring more than $|x\cap r|$ points of $x$ precludes this trace (here $r$ is inaccessible). Other $x$ miss the trace altogether.

## 2. A parameter set of size $2^a$ gives the exact huge test

Let $P$ be disjoint from $a$, $K=a\cup P$, and assume $r$ is supercompact up to $|K|$. Test $B\subseteq\mathcal P_r(K)$ using $d:[K]^{<\omega}\to a$. At $x\in I$ test the trace on $x\cup P$ using $d_x:[x\cup P]^{<\omega}\to x$. Only the **output** sort is restricted. Parameters in $P$ may occur in the finite arguments at both levels.

The following are equivalent.

* Every family of at most $|K|$ selectors can be handled.
* Every $B$ meeting every global closure test meets every local closure test at some single $x$.
* This last reflection conclusion holds for every $B$ belonging to all normal fine $r$-complete measures on $\mathcal P_r(K)$.

The forward proof uses one selector per finite $s\subseteq K$ as in §1, now requiring just $s\cap a\subseteq x$ and then using fineness for $y\cap a$. Normality on $\mathcal P_r(K)$ still fixes all the entries of a finite offending argument. For the reverse implication index the list by $K$, and take
$$
 G=\{y\in\mathcal P_r(K):\exists x\in I\ (y\cap a\subseteq x
             \ \land\ (\forall t\in y)\ f_t(x)\in y)\}.
$$
The complement fails the local test at every $x$, using the singleton rule $t\mapsto f_t(x)$. Hence $G$ belongs to some normal fine measure. Push it forward by a choice of the witnesses $x$. This gives fineness and completeness, and each value $f_t(x)$ is a regressive choice from $y$ almost everywhere, proving the assertion.

For inaccessible $a$ there are $2^a$ selectors. Thus taking $|P|=2^a$ gives exactly the existence of a huge measure at $(r,a)$ by [splitting §5](splitting.md). In particular if global normality fails but every $a$-list works, some bad $B$ on the larger set has a weakly reflecting projection $\{y\cap a:y\in B\}$ by §1 and normal measure projection. The reflecting trace would have to fail when the finite arguments can use parameters outside $a$.

## 3. The external trace at both sizes

Use [the factorization §2][F] at a pair furnished by the earlier lower bound. We have an elementary $i:V\to M$ such that
$$
 i(r)=a,\quad i(a)=\sigma,\quad
 V_\sigma\subseteq M,\quad {}^{<a}M\subseteq M,\quad
 S=i\,''a\text{ is cofinal in }\sigma.
$$
The map is set-derived. In the applications $a$ is supercompact by the unbounded supply of $\Phi$ maps. For this section $K=a\cup P$ is any set as in §2, including $P=\varnothing$. Choose a normal fine $a$-complete measure $W$ on $\mathcal P_a(K)$.

**Trace lemma.** There is a normal fine $r$-complete measure $D$ on $\mathcal P_r(K)$ given by
$$
 B\in D\quad\Longleftrightarrow\quad
             \{z\in\mathcal P_a(K):i\,''z\in i(B)\}\in W.          \tag{1}
$$
In particular no extra supercompactness assumption on this particular $r$ is needed in §§1–2 under these hypotheses.

Indeed $i\,''z$ is in $M$ by closure, of size $<a=i(r)$ there, and is a subset of $i(K)$. Thus (1) defines an ultrafilter, $r$-complete since $i$ fixes the shorter index sets. Fineness follows from fineness of $W$. If $f(y)\in y$ on a $D$-large set, for $W$-almost every $z$ write $i(f)(i\,''z)=i(t_z)$ with $t_z\in z$. Normality of $W$ fixes $t_z$, giving normality of $D$.

In the ambient universe, for **every** $B\in D$, the trace of $i(B)$ on
$$
                          S\cup i\,''P
$$
meets all the local closure tests of §2 with outputs in $S$ at cardinal $a$. This even holds for arbitrary ambient functions on finite subsets with values in $S\cup i\,''P$. Pull a test back along the bijection $i|K$ and use that almost every $z$ is closed under that function, together with (1). This also shows that the trace contains a set large for the transported normal measure. All the individual $i\,''z$ belong to $M$.

When $K=a$, take $W$ concentrated on ordinal initial segments, equivalently use an ordinary normal measure on $a$. For every $B$ as in §1 item 3,
$$
                 \{\xi<a:i\,''\xi\in i(B)\}
$$
belongs to **every** normal measure on $a$. This is more than weak stationarity along the particular cofinal sequence.

## 4. Exactly what a counterexample must do

Take a proposed failed list $\langle f_t:t\in K\rangle$. For the associated $G$ of §2, $B=\mathcal P_r(K)\setminus G$ belongs to every normal fine measure by the pushforward argument. Its image has the preceding strong external trace. Yet **no bounded** $x\subseteq\sigma$ of order type $a$ can give even a weakly reflecting trace on $x\cup i\,''P$ with outputs in $x$.

Indeed every such $x$ lies in $V_\sigma$, hence in $i(I)$, and the test on singletons
$$
                u\longmapsto i(\vec f)_u(x)
                      \qquad (u\in x\cup i\,''P)
$$
is defined with values in $x$. If $y\in i(B)$ were a subset of this domain closed under that test, then $x$ would witness $y\in i(G)$ inside $M$. For this implication it does not matter if the restricted parameter set or the test function as a whole is absent from $M$. All the objects $y,x,i(\vec f)$ are in $M$ and the assertion about the entries of $y$ is absolute. The argument works unchanged on $x\cup i(P)$.

Thus the parameter restriction in §3 is harmless for this obstruction. **Boundedness** is the remaining distinction. In $M$, $\sigma$ is inaccessible above $a$, whereas in the ambient universe $\operatorname{cf}(\sigma)=a$. In particular $S$ cannot be used for $x$ in the preceding proof. The expression $i(\vec f)_u(S)$ is undefined.

There is a useful stronger necessary condition for a failed list. For $W$-almost every $z$, one has $i\,''z\in i(B)$. Consequently for each such $z$ **every** bounded $x$ of order type $a$ containing $i\,''(z\cap a)$ must have
$$
                  i(f_t)(x)\notin i\,''(z\cap a)
                     \quad\text{for some }t\in z.                \tag{2}
$$
Taking $K=a$ gives the same assertion for almost every ordinal $\xi<a$ and the prefix $i\,''\xi$. Conversely, finding choices avoiding (2) on a $W$-positive set suffices to handle the list. For on that set $i\,''z\in i(G)$, so $G\in D$ by (1), and one pushes $D$ forward. In fact a handled list gives $G\in D$ since $D$ concentrates on sets closed under the function of chosen answers. Thus the positive-set test is exact.

These reductions neither supply a bounded replacement for $S$ nor establish the claimed arithmetic reflection for a huge cardinal. They concern unrestricted handling measures. Preserving the decisions of a specified old measure would be an additional demand.

[F]: ../rank-and-extensions/factor.md
