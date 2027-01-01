> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/position.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Which selectors can recover the index?

Apply [Cut][K] with the fixed transitive lifts $X=X_a$ and $Y=X_b$ of [Lifting][L]. Assume $W(a,b)$ fails. The new choice in Cut §1 is to hit the initial segments of **one external bijection onto all of $Y$**. For the particular construction in [Coherence §5](coherence.md), all selectors in the chosen $Y$ have constant fibers, so the recovery selector has no representative there. For the general construction this gives a test for whether the external selector $q$ in Cut has a representative in $Y$ modulo the averaged measure. It also gives an obstruction to coding the component maps, whether or not $q$ itself has such a representative.

## 1. The lower submodel

Fix a normal nonprincipal measure $\pi$ on $b$, let $j:V\to N$ be its ultrapower, and put $d=j(b)$. Choose an external bijection $e:b\to Y$. In the lifted version of Cut, arrange at each retained $i$ for $l_i:X\to Y$ to hit $i$ and $e|i$ as well as any other required targets. This is possible since $Y$ is closed under shorter sequences. As in Cut write $h_i=l_i|V_a$. Put
$$
        l=[i\mapsto l_i]_\pi:X\to j(Y),\qquad h=l|V_a,\qquad
        r=\operatorname{crit}(h),\quad h(r)=a,\quad h(\gamma)=b.
$$
Here $j(X)=X$ by transitivity and size. Equivalently, inside $N$ start by choosing $l$ as in [the fixed output construction](measures.md) with $j(e)|b$ among the targets. This tuple is in $j(Y)$ by closure, since $N$ contains $j(e)$ and $b<d$. Write $g=h|V_\gamma$.

Let $\bar e$ be the preimage of $j(e)|b$ and $C=\operatorname{ran}(\bar e)$. Thus $\bar e$ is a bijection $\gamma\to C$ in $X$ and
$$
                l(C)=j\,''Y,\qquad C\prec X,\qquad
                C\cap a=\gamma,\qquad C\cap V_a=V_\gamma.
$$
Indeed $j\,''Y\prec j(Y)$, and its intersections with $d$ and $(V_d)^N$ are $b$ and $V_b$. For each formula and tuple in $C$, truth in $C$ transfers to truth in $l(C)$ and there agrees with $j(Y)$, hence with truth in $X$ on the original tuple. The image $j\,''Y$ is closed under all sequences of length less than $b$ since they come from such sequences in $Y$. Transfer and closure of $X$ give closure of $C$ under all ambient sequences of length below $\gamma$. We have $a,r\in C$ since $d,a\in j\,''Y$. Also $B_a\in C$ since $l(B_a)=j(B_b)$. In particular $V_\gamma\prec V_a$.

Write
$$
 I=[a]^{\operatorname{otp}=r},\quad J=[b]^{\operatorname{otp}=a},\quad
 S=h\,''a,\qquad U=\{A\in X:A\subseteq I,\ S\in l(A)\}.
$$
This is the seed on the whole algebra of $X$. The set $S$ is in $(V_d)^N$. Since the algebra has size at most $a<b$, on one $\pi$-large set all the seeds from $l_i$ agree with $U$. Indeed for each fixed $A$ test membership by Łoś using $[i\mapsto h_i\,''a]_\pi=S$. Similarly $l_i(\bar e)=e|i$, $h_i(\gamma)=i$ and $h_i|V_\gamma=g$ on a common large set. In the last equality use that each individual value below rank $b$ is fixed by $j$.

## 2. An exact criterion

Let $D\subseteq\gamma$ be the indices $v$ for which $\bar e(v)$ is a selector on $I$. For such $v$ define $c(v)<a$ to be its constant value modulo $U$. It exists since $l(\bar e(v))(S)\in S$. The function $c$ belongs to $V_a$ by regularity, although $U$ need not be in $X$. Put $A=\operatorname{ran}(c)$. For old selectors use the restriction $c_0$ obtained by requiring the graph to be in $B_a$, and put $A_0=\operatorname{ran}(c_0)$.

Use the full measures $W_i$ of [Profiles][P] with all the bounded functions of $X$ as in [Comparison §5][R]. Hitting $e|i$ suffices to handle each of its selector entries. For every retained $i$ and every $\xi<i$ such that $e(\xi)$ is a selector on $J$,
$$
                    e(\xi)=h_i(c)(\xi)\pmod {W_i}.                  \tag{1}
$$
This uses the simultaneous list conclusion of Profiles §2, with the domain $D$ transferred. In detail, test the family $\{x:\bar e(v)(x)=c(v)\}$ for $v\in D$ using the bounded function taking $x$ to the set of successful indices. This function is in $X$ since $c\in V_a$. Every lower answer is positive, and the moved distribution makes every moved entry positive, even at indices outside the pointwise image. The same formula holds for $c_0$ on the old entries.

Let $W_\infty=\sum_\pi W_i$ and fix the selector $q$ from Cut, so $q=i$ modulo $W_i$ on the retained indices. From (1), for each fixed $\xi$ indexing a selector, its component constants represent the ordinal $h(c)(\xi)$ in $N$. In particular
$$
\begin{aligned}
 e(\xi)\text{ has a constant fiber in }W_\infty
       &\iff h(c)(\xi)<b,\\
 e(\xi)=q\bmod W_\infty&\iff h(c)(\xi)=b,\\
 e(\xi)>q\bmod W_\infty&\iff h(c)(\xi)>b.
\end{aligned}
$$
The reason is that $[i\mapsto i]_\pi=b$ and ordinals below $b$ are exactly the constant classes of ordinals less than $b$. Since $h(\gamma)=b$, elementarity yields
$$
\begin{aligned}
 q\text{ has a representative in }Y&\iff\gamma\in A,\\
 \text{every selector of }Y\text{ has a constant fiber}&\iff A\subseteq\gamma.
\end{aligned}                                                       \tag{2}
$$
The assertions are modulo $W_\infty$. In both tests one may replace $Y,A$ by $B_b,A_0$. If $\gamma\in A$, the least index representing the cut is $g(\min c^{-1}\{\gamma\})$, and the indicated selector is in the pointwise range of each retained lift. If $A\setminus\gamma$ is nonempty with least element $\beta$, the least nonconstant selector of $Y$ in the ordering modulo $W_\infty$ has component values $h_i(\beta)$ almost everywhere. Indeed its index can be taken to be $g(\min c^{-1}\{\beta\})$, and $h(\beta)$ is the least value of $h(c)$ at least $b$. These observations also apply to $c_0$.

In particular a gap with $\beta>\gamma$ would be different from full relative normality. The absence of a representative for this particular $q$ does not establish relative normality.


## 3. Two elementary substructures

The set of indices $A$ has an elementary description. In $V$ define
$$
 C^*=\{z\in X:\exists f\in C\ (\operatorname{dom}(f)=I,\ f\text{ a function},\
                                      \{x:f(x)=z\}\in U)\}.
$$
Then
$$
 C\prec C^*\prec X,\qquad |C^*|=\gamma,\qquad C^*\cap a=A.
$$
In fact $C^*$ is closed under all ambient sequences of length less than $r$.

For the proof, constant functions put $C$ in $C^*$ by inclusion. For a formula and finitely many witnessing functions in $C$, choose in $X$ a function on $I$ taking pointwise witnesses wherever possible, with a default otherwise. This uses Collection and Choice. By elementarity such a function belongs to $C$. Require also that equal tuples of inputs give equal outputs, using the set of tuples as the index set for Choice. On the common $U$-large set of constancy the output is therefore constant and witnesses the formula whenever the formula has a witness for the original parameters. This proves the elementary submodel assertion. Each function accounts for at most one element of $C^*$, giving its size. For a sequence of length less than $r$, use the corresponding sequence of witnessing functions in $C$ and combine their values pointwise. The seed $U$ is closed under these intersections since $X$ is closed under short sequences and $l$ fixes all indices below $r$. Finally, if a function in $C$ is constant modulo $U$ with value $\alpha<a$, replace it by the selector using the function value when it belongs to the input, and the minimum otherwise. Fineness makes the replacement agree almost everywhere. This proves $C^*\cap a=A$.

Another description uses
$$
             K=\{l(f)(S): f\in C,\ f\text{ a function on } I\}.
$$
Then $K\prec j(Y)$, $S\in K$ and
$$
               K\cap l\,''X=l\,''C^*,\qquad K\cap S=h\,''A.
$$
Pointwise witnesses give elementarity as above after applying $l$ and evaluating at $S$. The identity function puts $S$ in $K$. The first equality is the definition of the seed test for an individual fiber, and the second follows since $S=h\,''a$. Thus $b\in K$ exactly when the cut is represented in $Y$.

In fact $h\in K$. Fix in $C$ a bijection $w:a\to V_a$, possible by elementarity. Then $l(w)\,''S=h\,''V_a$ belongs to $K$. The inverse of its transitive collapse is exactly $h$, by elementarity of $h$ and transitivity of $V_a$. This collapse can be performed in $j(Y)$, hence belongs to $K$ by unique definability. It follows that $K\cap a=A$, by applying both $h$ and its inverse to $K\cap S=h\,''A$. Also $V_\gamma\subseteq K$, since $\gamma\subseteq A$ and every $V_\xi$ for $\xi<\gamma$ can be enumerated in $K$ by an ordinal below $\gamma$.

In particular $K$ is closed under all ambient sequences of length less than $\gamma$. For a sequence $l(f_\xi)(S)$ of length $\eta<\gamma$, the list $\vec f$ of representatives belongs to $C$ by its closure. Inside $K$ use $l(\vec f)$, $h|\eta$ and $S$ to recover the sequence, evaluating the entry at $h(\xi)$ on $S$. This works because $\eta\in K$ and $h\in K$. As a result the ordinal set $A$ is closed under suprema of nonempty sequences of length below $\gamma$, and $\operatorname{cf}(\sup A)=\gamma$ since $|A|=\gamma$ and $A$ is closed under successors.

Suppose $A\setminus\gamma$ has least element $\beta>\gamma$. Then
$$
          \beta\text{ is inaccessible},\qquad
          C^*\cap V_\beta=V_\gamma,\qquad V_\gamma\prec V_\beta.
$$
Indeed every rank below $\beta$ occurring in $C^*$ lies below $\gamma$. This proves the intersection identity and then elementarity by relativizing to $V_\beta$ in $X$. If $\beta$ had cofinality less than $\beta$, this cofinality would belong to $C^*\cap\beta=\gamma$. A cofinal map in $C^*$ would have all its values below $\gamma$, which is impossible. If $\beta$ were not strong limit, the least cardinal witnessing this would also lie below $\gamma$, contrary to inaccessibility of $\gamma$. The ranks and cardinal tests below $a$ are correct in $X$.

## 4. Normality of other cuts

Keep the retained set $T$ from Cut. For $\gamma\le\alpha<a$ take the image $D^{*}_\alpha$ of $W_\infty$ by cutting at the component value $h_i(\alpha)$. More precisely use $t\mapsto t\cap h_{q(t)}(\alpha)$ when $q(t)\in T$ and $h_{q(t)}(\alpha)\in t$, with empty default. This gives
$$
                 D^{*}_\alpha=\sum_\pi (W_i|h_i(\alpha)).
$$
Here $W_i|\theta$ denotes projection by intersection as in Comparison. Every $D^{*}_\alpha$ is fine and $a$-complete on $\mathcal P_a(b)$, agrees with $W_\infty$ on all bounded projections, and $D^{*}_\gamma$ is the fully normal $M$ of Cut. If $\beta=\min(A\setminus\gamma)$ exists, $D^{*}_\beta$ is normal for all selectors in $Y$ since its cut agrees with the least nonconstant selector of $Y$ modulo $W_\infty$. Indeed, composing a small-subset selector of $Y$ with that cut gives a selector in $Y$ strictly below it almost everywhere, using defaults.

As a special case of [the intermediate lengths](lengths.md), $D^{*}_\alpha$ is fully normal exactly at $\alpha=\gamma$. Indeed for $\alpha>\gamma$ the maximum of the intersection of the cut with $T$ is $i$ almost everywhere in component $i$, by fineness and $i<h_i(\alpha)<\sigma_i<\min(T\setminus(i+1))$. Use a selector default when necessary. Its distribution in the average is $\pi$. In particular if $\beta>\gamma$ the least nonconstant selector normalization in $Y$ is genuinely nonnormal in $V$, even though it is normal for $Y$. Here $D^{*}_\alpha$ is the ultrafilter denoted $D_{h(\alpha)}$ in the intermediate lengths argument.

## 5. A bound for all coded approximations to the maps

For the very same set of retained indices there exists $\rho<a$ such that for **every** function $F:b\to V_b$ in $Y$,
$$
              F(i)\in V_{h_i(\rho)}
                   \qquad\text{for all sufficiently large }i\in T.
$$
In the lower list $\bar e$ take all entries which are functions $a\to V_a$. The ranks of their values at $\gamma$ have a common strict bound $\rho<a$ by regularity and the length $\gamma$. Applying $l_i$ shows that the claimed bound holds at $i$ for every such upper function among the first $i$ entries of $e$. This also works simultaneously on any fixed sublist of size less than $b$.

In particular no $Y$-coded list of candidates in $V_b$, even allowing an arbitrary set in $V_b$ of candidates at each index, guesses $h_i|a$, $h_i\,''a$ or $\sigma_i$ on an unbounded subset of $T$. All have rank at least $\sigma_i>h_i(\rho)$. This obstruction holds independently of (2). It concerns coding the component information and by itself does not decide whether $q$ has a representative in $Y$.

There is an immediate consequence of the spacing of $T$. **No unbounded subset of $T$ belongs to $Y$**. Otherwise the $Y$ function taking $i$ to the next member of that subset above $i$ violates the bound. More generally, for every $Y$ function $F:b\to b$ the interval $(i,\sigma_i)$ contains $F(i)$ for all sufficiently large $i\in T$ whenever $F(i)>i$. On the other hand $T$ is almost contained, modulo a bounded set, in each club of $b$ belonging to $Y$. To see this, each lower club $D\in C$ of $a$ contains $\gamma$ since $C\cap a=\gamma$ and elementarity makes $D\cap\gamma$ unbounded in $\gamma$. Apply $l_i$ to this assertion about the clubs in the list $\bar e$, and use $l_i(\bar e)=e|i$.

[K]: ../upper-seeds/cut.md
[P]: ../upper-seeds/profiles.md
[R]: ../upper-seeds/comparison.md
[L]: ../normality/lifting.md

