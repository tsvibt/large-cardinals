> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/square.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Pulling the entire upper trace back through one smaller model

Take the particular $X,Y,D,W$ in [Coherence](coherence.md), including (1) there. We use its class of lifts. The following argument works irrespective of $W(a,b)$. With $j=j_\pi:V\to N$, $d=j(b)$ and $M=j(W)|b$, we obtain in $N$ lifts
$$
                l:X\to j(Y),\qquad h=l|V_a,\qquad
                h(r)=a,\qquad h(\gamma)=b,\qquad h(U^h_\gamma)=M .
$$
They can simultaneously hit any one additional $z\in j(Y)$. We can require $s=h\,''\gamma$ to range over an $M$-large set for each such request. For these lifts there is a transitive ZFC model $L\in V_a$ of size $\gamma$, containing $V_\gamma\cup\{\gamma\}$, and elementary maps forming the square
$$
\begin{array}{ccc}
    L &\xrightarrow{\ t\ }& X\\
    \scriptstyle u\downarrow &&\downarrow\scriptstyle l\\
    Y &\xrightarrow{\ j|Y\ }& j(Y).
\end{array}
$$
Here $t$ has critical point $\gamma$, with $t(\gamma)=a$. The map $u=h|L$ has critical point $r$, with $u(r)=a$, $u(\gamma)=b$. The map $h$ carries **both** $L$ and an actual normal trace on the order-type-$r$ points of $L$ to $Y$ and $D$ respectively.

## 1. Choosing the lift

Fix an external bijection $e:b\to Y$. Take $A_\xi$ as in [Coherence §5](coherence.md), the positive side for each subset of $J$ listed by $e$, with default $J$. Take the two lists $j(e)|b$ and $j(\vec A)|b$ in $j(Y)$ by short closure there. The diagonal
$$
         \{x\in j(J):\forall \xi\in x\cap b\ (x\in j(A_\xi))\}
$$
is in $j(D)$ by relative normality in $N$. Apply $j$ of Coherence (1), requiring this diagonal, height $b$ and a tuple of both lists and $z$. The resulting lift has all the specified data. As in [Measures §1](measures.md), one may additionally hit any $T\in M$, giving $s\in T$. Since $N$ contains every subset of $\mathcal P_a(b)$, this yields the asserted $M$-large set of possible $s$. For $z$ one may in particular take any $Z\subseteq V_b$, since $V_{b+1}$ is correct in $N$ and lies below $d$.

Let $\bar e,\vec B$ be the two preimages of length $\gamma$ and put $C=\operatorname{ran}(\bar e)$. Then $l(C)=j\,''Y$. As proved in [Position §1](position.md),
$$
               C\prec X,\quad C\cap V_a=V_\gamma,\quad
               C\cap a=\gamma,\quad a,r\in C .
$$
Also $C$ is closed under sequences shorter than $\gamma$. Collapse $C$ transitively to $L$, with inverse $t:L\to C\subset X$. The graph $t$ and the collapse belong to $X$ since $C\in X$. Its collapse $L$ has size $\gamma$, so belongs to $V_a$. Applying $l$ maps $t$ to the inverse collapse of $j\,''Y$, namely $j|Y$. Thus $h(L)=Y$ and $l t=(j|Y)u$ with $u=h|L$. The stated critical points and images follow.

## 2. Commuting the decisions

Use $I=[a]^{\operatorname{otp}=r}$ and put
$$
  S=h\,''a,\qquad U=\{A\in X:A\subseteq I,\ S\in l(A)\},
  \qquad
  D_L=\{A\in L:A\subseteq[\gamma]^{\operatorname{otp}=r},\ t(A)\in U\}.
$$
All the individual points on the smaller domain are correct in $L$ by inaccessibility of $\gamma$. All tests on subsets of the domain in this definition refer to the algebra of $L$. In particular $D_L\in V_a$, with no claim that $D_L\in L$.

**Claim.** $h(D_L)=D$.

For $v<\gamma$ the position $h(v)$ belongs to $S\cap b$. Consequently $S\in l(B_v)$ by the diagonal choice, giving $B_v\in U$. The list $\vec B$ has at each entry corresponding to a subset of $I$ either $\bar e(v)$ or its complement. Exactly one is in $U$. Thus for all $v<\gamma$ the positive side is recorded correctly. To transfer this observation write $e_L=t^{-1}\circ\bar e$ as a bijection from $\gamma$ to $L$. The entries $B_v$ also belong to $C$ by elementarity and the default convention. Put $B^L_v=t^{-1}(B_v)$. These two lists lie in $V_a$ and satisfy
$$
                         h(e_L)=e,\qquad h(\vec B^L)=\vec A .
$$
Indeed applying $l$ to each pointwise collapse of a list uses the inverse of $j|Y$ on $j\,''Y$. Thus at **every** upper index $\xi<b$ the entries become $e(\xi)$ and $A_\xi$. On the lower side, $D_L$ is obtained by keeping just the entries $e_L(v)$ that are subsets of the appropriate point space and agree with $B^L_v$. The same operation upstairs yields $D$, proving the claim.

Fineness, relative normality and completeness on lists in $L$ follow by transfer from $D$ on $Y$. For example the statement of relative normality quantifies over selectors in the given set model and tests membership of the fiber in the given trace. It is absolute at the two open target ranks. Hence $D_L$ is an external normal seed on $L$. Its bounded projections are exactly $U^h_\rho$ for $r\le\rho<\gamma$, by testing intersections below $\rho$ and using that $t$ fixes the bounded tests there. In particular for every selector $f\in C$ on $I$, the $U$-constant of $f$ is below $\gamma$. Apply relative normality to $t^{-1}(f)$, then use $t$ on its constant fiber.

More generally $C^*=C$ in the notation of [Position §3](position.md). If $f\in C$ with domain $I$ takes a constant value modulo $U$, enumerate its nonempty range in $X$ by a surjection from $a$ chosen in $C$. Such an enumeration exists since $|I|=a$ in $X$. The function returning the first index of $f(x)$ belongs to $C$ and is constant modulo $U$. Replace it by a selector using that index when it lies in the input and the minimum otherwise. Fineness preserves its constant. The index is below $\gamma$, so belongs to $C$, and evaluation puts the original constant in $C$.

## 3. What the square still misses

The one-step trace on $L$ has the feature that every externally weakly stationary family in $L$ at $(r,\gamma)$ reflects. Use the proof of [Transfer §1](transfer.md), or take the seed at $S$ after applying $lt$. This does not assert external weak stationarity for predicates which the model merely believes to be stationary.

The lift can hit an arbitrary $Z\subseteq V_b$ by its full open map $h$, with preimage $Z_0\subseteq V_\gamma$. But
$$
                            Z_0\in L\quad\Longleftrightarrow\quad Z\in Y,
$$
by $h(L)=Y$. In particular, if $Z$ is a counterexample at $(a,b)$, every such lift hits it **outside** $L$. This is an exact restriction on enlarging the trace using the same square. Hitting an arbitrary external predicate while simultaneously carrying the whole fixed trace is compatible with omitting that predicate from the trace's domain.
