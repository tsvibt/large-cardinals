> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/edges.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# A single comparison map and the selectors it must miss

Use the covering $H:B_a\to B_b$ with $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$, and $\sigma=\sup h\,''a<b$ as in [the system criterion][S]. Take $a$ supercompact. Write $S_t=V_{t+1}$ for one successor rank. Weak stationarity uses single-valued functions on finite subsets. The assertion $W(r,\xi)$ says that every weakly stationary family on $\mathcal P_r(\xi)$ reflects weakly on a point of order type $r$.

We use **one** elementary comparison map
$$
 t:S_{h(\xi)}\longrightarrow S_\theta,\qquad
 \operatorname{crit}(t)=h(\xi),\qquad t(h(\xi))=\theta
$$
where $r<\xi<a$ and $\theta>\sigma$ are inaccessible. Section 4 gives such maps to $\theta=b$ on a large set of lengths, with extra parameters. Set
$$
 e=t\circ(h|S_\xi),\quad Z=\mathcal P_r(\xi),\quad
 x=h\,''a,\quad z_\delta=h\,''\delta\qquad(\delta<a).
$$
Then $e:S_\xi\to S_\theta$ is elementary with critical point $r$, sends $(r,\xi)$ to $(a,\theta)$, and agrees with $h$ on $V_\xi$. A family on $Z$, the graph of a selector on $Z$ and a list of $\xi$ such graphs are all coded by subsets of $V_\xi$. Use ordinary finite tuples as tags. The individual members of $Z$ and the points of order type $r$ belong to $V_\xi$ by regularity of $\xi$. These conventions also apply at $(a,\theta)$, and the reflection test is absolute in these ranks.

## 1. Reflection of every large family

Fix any normal measure $\mu$ on $a$. On $Z$ define
$$
 X\in U\quad\Longleftrightarrow\quad
          \{\delta<a:z_\delta\in e(X)\}\in\mu .
$$
This is a fine $r$-complete ultrafilter. Indeed $z_\delta\in e(Z)$, Boolean operations transfer, and intersections indexed below $r$ transfer pointwise by encoding the family as a relation and using fixation of the indices. Fineness at $\alpha<\xi$ follows from $e(\alpha)=h(\alpha)\in z_\delta$ on a tail. No normality of $U$ is assumed.

**Lemma.** Every $X\in U$ reflects weakly at some subset of $\xi$ of order type $r$. This includes families for which global weak stationarity has not been assumed.

**Proof.** The moved family $e(X)$ reflects on $x$. For any test on $x$, pull it back along the increasing enumeration $h|a$. Its club of closure points in $a$ meets the set in the definition of $U$. At such a $\delta$, $z_\delta\subseteq x$ is closed and belongs to $e(X)$. The statement that a reflecting point exists now transfers by $e$. $\square$

In particular for every family $X$ reflecting nowhere at order type $r$, the set of $\delta$ with $z_\delta\in e(X)$ is nonstationary. Indeed a single test excluding $e(X)$ at $x$ gives a club disjoint from it. This is independent of the choice of $\mu$.

For a selector $f$ on $Z$ require $f(y)\in y$ for nonempty $y$, with default zero at the empty set. For $0<\delta<a$ we have $e(f)(z_\delta)\in z_\delta$. Normality of $\mu$ therefore gives a unique $\alpha_f<a$ with
$$
             e(f)(z_\delta)=h(\alpha_f)
                        \quad\text{for }\mu\text{-almost every }\delta .
$$
A constant fiber at $\beta<\xi$ belongs to $U$ exactly when $\alpha_f=\beta$, since $e(\beta)=h(\beta)$. Thus
$$
          U\text{ is normal}\quad\Longleftrightarrow\quad
                       (\forall f)\ \alpha_f<\xi .                   \tag{1}
$$

## 2. Normality at this one comparison would suffice

Let $I=\{v\subseteq\xi:\operatorname{otp}(v)=r\}$. A list of selectors on $I$ is handled if some fine $r$-complete ultrafilter on $I$ makes each selector in the list constant almost everywhere. The ultrafilter is allowed to depend on the list.

For any list $(F_i:i<\xi)$ of selectors on $I$, put
$$
 G=\{y\in Z:\exists v\in I\ (y\subseteq v\ \land (\forall i\in y)\ F_i(v)\in y)\}.
$$
The complement of $G$ has no weak reflection. At $v\in I$ use the test taking a singleton $\{i\}$ to $F_i(v)$, with any values in $v$ on other inputs. Thus $G\in U$ by §1, even if $U$ is nonnormal.

Choose witnesses $v_y$ for $y\in G$ and use a default in $I$ elsewhere. Form selectors on $Z$ by
$$
 f_i(y)=F_i(v_y)\quad (y\in G,\ i\in y),
$$
with $\min y$ otherwise on nonempty $y$. If $\alpha_{f_i}<\xi$ for all $i$, the pushforward of $U$ by $y\mapsto v_y$ handles the original list. Indeed it is fine by $y\subseteq v_y$ on $G$, and $F_i(v_y)=f_i(y)$ holds on the large set $G\cap\{y:i\in y\}$.

**Proposition.** Normality in (1) implies $W(r,\xi)$ and $W(a,\theta)$. For $\theta=b$ it implies $W(r,a)$. The argument requires no auxiliary normal fine ultrafilter on $Z$.

To check the first implication directly, if $D$ is a counterexample at $(r,\xi)$, choose for each $v\in I$ an excluding test $d_v$ on $v$. For each finite $s\subseteq\xi$ set $F_s(v)=d_v(s)$ when $s\subseteq v$, and $F_s(v)=\min v$ otherwise. This list of size $\xi$ cannot be handled. If it were, let $d(s)$ be the almost constant values and choose $y\in D$ closed under $d$. Fineness and $r$-completeness give $v$ containing $y$ and satisfying $F_s(v)=d(s)$ for every finite $s\subseteq y$, a contradiction. The preceding pushforward proves the first implication. The equivalence of $W(r,\xi)$ and $W(a,\theta)$ follows by $e$. At $\theta=b$ use higher truth for $H$ to compare $W(a,b)$ and $W(r,a)$.

## 3. One list witnessing failure for all the comparisons

Assume $W(r,\xi)$ fails. Pick the unhandled list in §2 and fix its associated selectors $(f_i:i<\xi)$ on $Z$. These choices were made **before** choosing $t,\theta$ or $\mu$. For every comparison as above and every $\mu$, at least one of these particular selectors has
$$
                              \xi\le\alpha_{f_i}<a .
$$
Otherwise the pushforward would handle the list. The list can even be arranged so that the set of failing indices is stationary in $\xi$. Repeat each selector on its own stationary set in a partition of $\xi$ into $\xi$ stationary pieces. The simpler version with one failing index will suffice below.

The individual lists at all failing inaccessible $\xi\in(r,a)$ may be chosen as a **single old relation**, by taking the first witnesses using an old well-order of $V_a$. All the data of a single list and its construction belong to $V_a$. Use the tests for being a counterexample and for the displayed choices of functions, each decided in the designated higher rank. This conclusion is a relation indexed by the lengths and the positions in each list. It does not assert that the lists are initial parts of one list on $\mathcal P_r(a)$.

## 4. Every prescribed old list admits simultaneous local success

Now prescribe any one old list $(F_i:i<a)$ of selectors on $\mathcal P_r(a)$, and fix $\mu$. In this section these $F_i$ are defined on **small subsets**, unlike those on $I$ in §2. Use a code $p\subseteq V_a$ of all triples $(i,y,F_i(y))$. Its restriction to $V_\xi$ codes the restrictions of the first $\xi$ selectors to $Z$.

Let $T$ consist of inaccessible $\xi\in(r,a)$ admitting an elementary
$$
 w:S_\xi\to S_a,\quad \operatorname{crit}(w)=\xi,\quad
 w(\xi)=a,\quad w(p\cap V_\xi)=p .
$$
The set $T$ is old by definability and belongs to every normal measure projected from supercompactness at $|V_{a^++\omega}|$, by [the nested range construction][C] restricted to one successor rank. For each $\xi\in T$, higher truth at $h(\xi)\in H(T)$ gives a comparison $t_\xi$ to $S_b$ carrying $h(p\cap V_\xi)$ to $H(p)$. No common old choice of these comparisons is needed.

Write $F'_j$ for the list coded by $H(p)$. For each $i<a$ fix $\alpha_i<a$ by
$$
                 F'_{h(i)}(z_\delta)=h(\alpha_i)
                     \quad\text{for }\mu\text{-almost every }\delta.
$$
These values are independent of the length and of the particular witnessing comparison. For $i<\xi$ we have
$$
 (t_\xi\circ h)(F_i|\mathcal P_r(\xi))=F'_{h(i)}
$$
by the marked code and fixation of $h(i)$ by $t_\xi$. Therefore at every $\xi\in T$ closed under $i\mapsto\alpha_i$ the resulting ultrafilter $U_\xi$ makes each of the $\xi$ restricted selectors almost everywhere constant. The closure condition deletes at most a nonstationary set of lengths.

Under failure of $W(r,a)$, every such $\xi$ fails $W(r,\xi)$ by $w$. At these lengths the list of §3 necessarily has a selector missing from the first $\xi$ restrictions of this prescribed old list. There is a simultaneous form of the difference. For each $\xi$ choose a failing $f^\xi$ from §3 for this very comparison and put $\beta_\xi=\alpha_{f^\xi}\ge\xi$. By diagonal intersection in $\mu$, for almost every $\delta<a$ and every indicated $\xi<\delta$,
$$
            (t_\xi\circ h)(f^\xi)(z_\delta)=h(\beta_\xi),
                  \qquad \xi\le\beta_\xi<\delta .
$$
On a club of $\delta$ the indicated lengths below $\delta$ are cofinal there, so these outputs are cofinal in $z_\delta$ in its inherited order. This exhibits the difference between old lists that can depend on the entire length and restrictions of one old list on the endpoint. It gives neither a normal comparison nor a proof that such a comparison is impossible when $W$ holds.

## 5. Arbitrary choices from old sets of possible values

There is a stronger version of §4. Prescribe an old array $R_i(y)\subseteq y$ for $i<a$ and $y\in\mathcal P_r(a)$, satisfying
$$
                    |R_i(y)|<|y|\quad\text{for infinite }y.
$$
No fixed cardinal below $r$ is required to bound the sizes. Code the relation by triples $(i,y,z)$ with $z\in R_i(y)$, and take the comparisons of §4 preserving this code. Write $R'$ for the moved array.

For each $i<a$ there is a bound $\lambda_i<a$ such that
$$
           R'_{h(i)}(z_\delta)\subseteq h\,''\lambda_i
                  \quad\text{for }\mu\text{-almost every }\delta.
$$
Indeed $\mu$ concentrates on inaccessibles. For such $\delta$ the indices of these elements form a subset of $\delta$ of size less than $\delta$, bounded there. Apply normality to the bound, taking the supremum of the successors of all these indices.

Take $\xi\in T$ closed under $i\mapsto\lambda_i$. For each $i<\xi$ and any selector $f$ on $Z$,
$$
   \{y\in Z:f(y)\in R_i(y)\}\in U_\xi
       \quad\Longrightarrow\quad \alpha_f<\lambda_i<\xi .
$$
This follows at once by evaluating at $z_\delta$. The choice of $f$ may be external and depend on the particular comparison. The same argument even gives, for each $\gamma<\xi$,
$$
 \left\{y\in Z:f(y)\in\bigcup_{i\in y\cap\gamma}R_i(y)\right\}\in U_\xi
                  \quad\Longrightarrow\quad \alpha_f<\xi .
$$
In fact $z_\delta\cap h(\gamma)=h\,''\gamma$ for $\delta>\gamma$. Intersect the $\mu$-large sets giving the bounds for all $i<\gamma$, using $\gamma<a$. On this intersection any chosen value lies in $h\,''\xi$. This last calculation does not require $U_\xi$ to be complete for intersections of length $\gamma$.

Thus, under failure of $W(r,a)$, a failing selector from §3 misses each of these prescribed sets of possible values almost everywhere for $U_\xi$. The assertion holds separately for each bound $\gamma<\xi$. At the full length $\xi$ the moved bound is $e(\xi)=b$, so the moved index set is all of $z_\delta$, including the indices $h(\alpha)$ with $\xi\le\alpha<\delta$. The displayed argument gives bounds only for $i<\xi$. In the source the union at full length can be all of $y$, for example when $R_i(y)=\{i\}\cap y$ for infinite $y$.

## 6. Averaging with all the old parameters

Keep $\mu$ as any normal measure on $a$. Take a second normal measure $\lambda$ on $a$ projected from supercompactness at $|V_{a^++\omega}|$. They may be equal. Let $i:V\to M$ be the open factor of $h$, so $i|V_a=h$, $i(a)=\sigma$, $V_\sigma\subseteq M$. Put $Z_a=\mathcal P_r(a)$.

Two fine $r$-complete ultrafilters on $Z_a$ will be used. The first is the ordinary **normal trace**
$$
 D=\{X\subseteq Z_a:\{\delta<a:z_\delta\in i(X)\}\in\mu\}.
$$
For normality, evaluation of $i(f)$ at $z_\delta$ for a selector $f$ gives $h(\alpha)$ with $\alpha<\delta$ on nonzero indices. Normality of $\mu$ fixes $\alpha$ almost everywhere, and now every $\alpha<a$ is permitted as the index of a constant fiber. The fineness and completeness checks are those of §1. This is the ordinary calculation in [the trace lemma][R]. No normality of the second ultrafilter will be used.

Take an **external** enumeration $d:a\to B_a$. By [C, §1][C] there is a set $T\in\lambda$ of inaccessible $\xi>r$ with maps $w_\xi:S_\xi\to S_a$ of critical point $\xi$ taking $\xi$ to $a$ and hitting every $d(j)$ with $j<\xi$. Restrict the longer maps there to the displayed ranks, which retains the marked values in $S_a$. The preimage of each $d(j)$ is $d(j)\cap V_\xi$ by fixation of $V_\xi$.

For each $\xi\in T$ the tagged code of $(d(j):j<\xi)$ is old by short sequence closure. Transfer the assertion that **some** elementary map as above hits every entry of this tuple. The moved tuple has length $h(\xi)$ and at $h(j)$ has value $H(d(j))$. We get a comparison $t_\xi$ to $S_b$ hitting all these values. As $t_\xi$ fixes $V_{h(\xi)}$ pointwise, its preimage of $H(d(j))$ is $H(d(j))\cap V_{h(\xi)}=h(d(j)\cap V_\xi)$. Thus the maps $e_\xi=t_\xi\circ(h|S_\xi)$ satisfy
$$
        e_\xi(d(j)\cap V_\xi)=H(d(j))\qquad(j<\xi\in T).
$$
The transfers are separate for the individual lengths. The enumeration and the family of witnesses do not have to be old.

At each length take $U_\xi$ from §1 with $e_\xi$ and $\mu$. The second ultrafilter is
$$
 X\in U^*\quad\Longleftrightarrow\quad
               \{\xi\in T:X\cap V_\xi\in U_\xi\}\in\lambda .
$$
This is a fine $r$-complete ultrafilter by completeness of the factors and the fact that every tail belongs to $\lambda$.

**Agreement and reflection.**

1. For every old $X\subseteq Z_a$, one has $X\in U^*$ iff $X\in D$. Indeed on a tail of $T$ the expression $e_\xi(X\cap V_\xi)$ is $H(X)$. The latter agrees with $i(X)$ on $V_\sigma$, by first restricting $X$ to bounded ranks and using cofinality of the $h$-images of these ranks. Each $z_\delta$ lies there. In particular $U^*$ handles all old selectors, since each of their individual fibers is old.
2. For every $\gamma<a$ the projections of $U^*$ and $D$ by $y\mapsto y\cap\gamma$ coincide, even on arbitrary external subsets of $\mathcal P_r(\gamma)$. Write $D_\gamma$ for the common projection. For $C\subseteq\mathcal P_r(\gamma)$ both decisions are exactly $h\,''\gamma\in h(C)$. At any $\xi\in T$ above $\gamma$ we have $e_\xi(C)=h(C)$ and $z_\delta\cap h(\gamma)=h\,''\gamma$ whenever $\delta>\gamma$. The same equalities apply with $i$.
3. Every $X\in U^*$ reflects at some point of order type $r$, by §1 at any successful length. Every old such $X$ is also genuinely weakly stationary, by item 1 and normality of $D$. Likewise the projection of any $X\in U^*$ is weakly stationary on $\mathcal P_r(\gamma)$ for each $\gamma<a$ by item 2. For the stationarity assertion, a normal fine measure concentrates on the sets closed under a fixed finitary test. Otherwise one could choose a violating finite tuple on a large set, fix its length by completeness, fix its entries by normality, and apply fineness to the output. No global weak stationarity of an arbitrary $U^*$-large family is claimed.

In particular old $U^*$-large families can be intersected with fewer than $r$ other such families and with the closure requirements of any fewer than $r$ **external** finitary tests while retaining true weak stationarity. The intersection belongs to $D$. To obtain reflection as well from item 3 one needs membership in $U^*$, for example when the closure requirements are old or depend only on bounded projections.

## 7. Simultaneous reflection with prescribed bounded traces

Fix $\gamma<a$ and any external list $(X_j:j<\gamma)$ of $U^*$-large families. Let $A$ be an old subset of the points of order type $r$ in $a$ with $x=h\,''a\in H(A)$. Consider the points $v\in A$ satisfying
$$
       X_j\text{ reflects weakly at }v\qquad(j\in v\cap\gamma).
$$
The family of their projections $v\cap\gamma$ belongs to $D_\gamma$. In other words, for $D_\gamma$-almost every $u$ there is such a $v$ with $v\cap\gamma=u$.

Indeed choose $\xi\in T$ above $\gamma$ with $e_\xi(A\cap V_\xi)=H(A)$ and $X_j\cap V_\xi\in U_\xi$ for every $j<\gamma$. This uses $\lambda$-completeness. For any $C\in D_\gamma$, the point $x$ belongs to $H(A)$, satisfies $x\cap h(\gamma)=h\,''\gamma\in h(C)$, and reflects each $e_\xi(X_j\cap V_\xi)$ by §1. In the moved list the indices required at $x$ are exactly the $h(j)$ for $j<\gamma$. Apply elementarity of $e_\xi$ to the code of the list of restrictions, the set $A\cap V_\xi$, and $C$. This gives such a point $v\subseteq\xi$ with $v\cap\gamma\in C$. The test for reflection at this point only uses members of $X_j$ in $V_\xi$. Since the projection meets every $C\in D_\gamma$ it belongs to that ultrafilter.

For a list of length less than $r$ one can require reflection in **all** coordinates by fineness and completeness. In general the index set in the statement is $v\cap\gamma$. The proof does not replace $\gamma$ by $a$.

## 8. An exact distinction between the two orders of averaging

For $X\subseteq Z_a$ form the matrix
$$
     R_X(\xi,\delta)\quad\Longleftrightarrow\quad
             z_\delta\in e_\xi(X\cap V_\xi)\qquad(\xi\in T,\ \delta<a),
$$
using false outside $T$. For $\delta\le\xi$ in this domain we have
$$
              R_X(\xi,\delta)\quad\Longleftrightarrow\quad z_\delta\in i(X).
$$
Indeed $z_\delta\in V_{h(\xi)}$ even for $\delta=\xi$, by regularity of $h(\xi)>a$ and the bound on its size. The last comparison map $t_\xi$ fixes that open rank pointwise and $h(X\cap V_\xi)=i(X)\cap V_{h(\xi)}$. Thus
$$
\begin{aligned}
 X\in U^*&\iff \{\xi:\{\delta:R_X(\xi,\delta)\}\in\mu\}\in\lambda,\\
 X\in D&\iff \{\delta:\{\xi:R_X(\xi,\delta)\}\in\lambda\}\in\mu .
\end{aligned}
$$
These agree on old families and on all sets pulled back from bounded projections. They need not be interchangeable by completeness alone.

**Sharp separation.** If $X\in D$ reflects nowhere at order type $r$, then for $\mu$-almost every $\delta$ we have simultaneously for all $\xi\in T$
$$
                    R_X(\xi,\delta)\quad\Longleftrightarrow\quad \delta\le\xi.
$$
The assertion for $\delta\le\xi$ follows from the preceding computation. For each $\xi$ the restriction $X\cap V_\xi$ still reflects nowhere. By §1 there is a club of $\delta$ on which the entry is false. Diagonally intersect these clubs so that at $\delta$ all conditions for $\xi<\delta$ hold together.

For one specific test use $X=B_\lambda$ from [Decisions, §§1 and 4][D], formed with the same long projection $\lambda$. Under failure it is a counterexample belonging to every normal fine $r$-complete ultrafilter on $Z_a$, in particular $D$. When $W(r,a)$ holds the construction gives $X=Z_a$, and the matrix on $T$ is identically true. Consequently agreement of the two orders for this **one** family is equivalent to $W(r,a)$. Even the failure of the displayed exact separation for this family suffices. This is a criterion, and we have not proved the required agreement.

## 9. Normalizing the average by an initial segment

Assume $U^*$ is nonnormal, as is necessary under failure of $W(r,a)$. Indeed the argument of §2 for lists on points of order type $r$ applies to $U^*$ on $Z_a$ using §6, item 3.

For any selector $f$ on $Z_a$ let $\alpha_f(\xi)$ be the index in §1 for $f|\mathcal P_r(\xi)$ and $e_\xi$, using a default off $T$. There is a dichotomy.

* If $\alpha_f(\xi)<\xi$ on a $\lambda$-large set, normality of $\lambda$ fixes the index there modulo $\lambda$. The corresponding fiber of $f$ belongs to $U^*$.
* Otherwise $\alpha_f(\xi)\ge\xi$ on a $\lambda$-large set, and $f$ is unbounded modulo $U^*$, meaning $\{y:f(y)>\gamma\}\in U^*$ for every $\gamma<a$. Indeed for $\xi>\gamma$ the corresponding test at $z_\delta$ compares $h(\alpha_f(\xi))$ to $h(\gamma)$.

In particular **every bounded selector modulo $U^*$ has a large constant fiber**. This uses the two levels of averaging, beyond the agreement on bounded projections.

Take $f$ least modulo $U^*$ among the unbounded selectors. Such a least equivalence class exists by countable completeness, since a descending sequence would give a pointwise descent on a common large set. Define
$$
       p_f(y)=y\cap f(y),\qquad \overline D=(p_f)_*(U^*).
$$
Then $\overline D$ is a normal fine $r$-complete ultrafilter on $Z_a$. Fineness follows by unboundedness of $f$ and fineness of $U^*$. For normality, if $g$ is a selector on $Z_a$, then $g(p_f(y))\in y$ and $g(p_f(y))< f(y)$ almost everywhere. Modify on the exceptional set to obtain a selector. Minimality rules out unboundedness, so the dichotomy gives a large constant fiber. The bounded projections of $\overline D$ are the same as those of $U^*$, since $p_f(y)\cap\gamma=y\cap\gamma$ almost everywhere for each $\gamma<a$.

Put $\alpha(\xi)=\alpha_f(\xi)$. The exact decision formula is
$$
 X\in\overline D\quad\Longleftrightarrow\quad
       \{\xi\in T:z_{\alpha(\xi)}\in e_\xi(X\cap V_\xi)\}\in\lambda .
$$
For each $\xi$ the moved initial segment at $z_\delta$ is $z_\delta\cap h(\alpha(\xi))=z_{\alpha(\xi)}$ for $\mu$-almost every $\delta$. Thus for the test $B_\lambda$ of §8 under failure, the matrix is true at $(\xi,\alpha(\xi))$ for $\lambda$-almost every $\xi$, by normality and fineness of $\overline D$ and the choice of $B_\lambda$.

For old $X$ the formula reduces to
$$
       X\in\overline D\quad\Longleftrightarrow\quad
       \{\delta:z_\delta\in i(X)\}\in\rho,\qquad \rho=\alpha_*\lambda.
$$
The uniform $a$-complete ultrafilter $\rho$ makes every **old** regressive function $g:a\to a$ constant almost everywhere. Indeed $U^*$ concentrates on sets closed under $g$ by agreement with $D$ on the old closure predicate. Thus $g(f(y))$ is almost everywhere a selector below $f(y)$, giving a constant value by minimality and the dichotomy. To evaluate this constant-fiber assertion, on a tail of $T$ the graph of $g|\xi$ moves to $H(g)$ since $g$ is regressive. At $z_\delta$ the composition has value $H(g)(h(\alpha(\xi)))=h(g(\alpha(\xi)))$ for $\mu$-almost every $\delta$. This proves the assertion for $\rho$.

If $\alpha(\xi)=\xi$ almost everywhere for $\lambda$, then $\rho=\lambda$ and $\overline D$ is the ordinary normal trace using $\lambda$, by the diagonal computation in §8. In the other case $\alpha(\xi)>\xi$ almost everywhere and $\rho$ misses the club of closure points of $\alpha$. Indeed $\alpha(\xi)$ is not such a closure point whenever it exceeds $\xi$. In this case one cannot infer genuine normality of $\rho$ from its behavior on old functions. Neither case by itself identifies $\overline D$ with $U^*$.

## 10. A matrix of actual normal measures at the upper endpoint

Use the extra supply of original coverings from [Mitchell predecessors, §1][M], and choose as $\lambda$ the distinguished measure there. The designated covering $H$ used to define the old predicates can remain fixed. Retain the notation of [Decisions][D] for the old sequence $D_\eta$ with empty defaults, its moved sequence $D'_\theta$ and the sets
$$
       A_y=\{\eta<a:y\in D_\eta\},\qquad
       X=B_\lambda=\{y\in Z_a:A_y\in\lambda\}.
$$
Here $D_\eta$ denotes the local family from [Decisions][D]. In §§6–7 the same letter with a subscript denoted a projected measure.

Choose a Mitchell predecessor $m=[\xi\mapsto n_\xi]_\lambda$ agreeing with $\lambda$ on all the $A_y$. On a $\lambda$-large set, $n_\xi$ is an actual normal measure on $\xi$. We claim that simultaneously for all $y\in\mathcal P_r(\xi)$ on a $\lambda$-large set of $\xi$,
$$
                     y\in X\quad\Longleftrightarrow\quad
                             A_y\cap\xi\in n_\xi .
$$
For each fixed $y$, this follows almost everywhere by the representation of $A_y$ at index $a$ in the normal ultrapower and agreement of $m$ and $\lambda$. Use diagonal intersection over an enumeration of $Z_a$ in type $a$, restricting to the club where the first $\xi$ entries cover $Z_a\cap V_\xi$. This gives the simultaneous assertion.

In §6 use the full elementary maps on $V_{\xi^+}$ from [C, §1][C] in the transfer of each short tuple, and restrict to the single successor ranks afterwards. Thus each $e_\xi$ extends to
$$
                   \widehat e_\xi:V_{\xi^+}\to V_{b^+}.
$$
The normal measure $n_\xi$ belongs to its domain. After shrinking $T$ by a $\lambda$-null set put $\tau_\xi=\widehat e_\xi(n_\xi)$. These are **actual** normal measures on $b$, since the two ranks contain all the sets and functions needed to test normality and completeness. Also ensure that the old relation coding the $D_\eta$ is among the parameters preserved at every remaining length. The displayed simultaneous assertion in its form using the truncated $D_\eta$ sequence transfers to
$$
 e_\xi(X\cap V_\xi)=
    \{z\in\mathcal P_a(b):\{\theta<b:z\in D'_\theta\}\in\tau_\xi\}.
$$
Consequently, writing $Y_\delta=\{\theta<b:z_\delta\in D'_\theta\}$, the matrix in §8 is precisely the decision $Y_\delta\in\tau_\xi$. Each $Y_\delta$ is old at $b$ by definability using $z_\delta\in V_b$. In fact the list of these sets has an old code at $b$ by short sequence closure, since $a<b$. This gives no preimage of the list under the particular $H$ being used.

Under failure we therefore obtain
$$
      Y_\delta\in\tau_\xi\quad\Longleftrightarrow\quad\delta\le\xi
       \qquad(\mu\text{-almost every }\delta,\ \text{all }\xi\in T).
$$
For each $\xi$ these decisions can even be realized at a single ordinal $\theta_\xi>\sigma$ in the moved set of eligible lengths of [Decisions, §1][D]. Intersect the $\tau_\xi$-chosen sides of all $Y_\delta$ with that set and the tail above $\sigma$, using $a<b$ and $b$-completeness. One may additionally impose the chosen sides of all $H(A_y)$ for $y\in Z_a$, still only $a$ many choices. This produces a sequence of upper witnesses. The construction does not give a single upper measure or ordinal realizing the unbounded collection of positive decisions.

[S]: ../lift-barriers/system.md
[C]: ../lift-barriers/coherent.md
[D]: ../lift-barriers/decisions.md
[R]: ../selector-lists/reflection.md
[M]: mitchell.md
