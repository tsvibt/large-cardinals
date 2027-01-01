> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-answer-set/rows.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Two ways to measure the same guesses

Use [Seed](seed.md) with the original hypotheses of [Coherence][C]. We choose the lower counterexample list so that the answer $C$ is also the limit of **one old list on ordinals** under an ordinary normal measure $\lambda$ on $b$. For each generic we can reproduce the decisions of $\lambda$ in that model by first sampling an order-type-$a$ point and then sampling a position in it. The same external set tests the discrepancy for **all** these reproductions.

Write $I=[b]^{\operatorname{otp}=a}$, $e_t:a\to t$ increasing onto for $t\in I$, and $\delta_t=t\cap a$ when it is an ordinal below $a$. Use the same $D^0$ as in Seed. Let
$$
 K:V_{a^+}\to V_{b^+},\qquad
 \nu=\{E\subseteq a:a\in K(E)\},\qquad \lambda=K(\nu).
$$
These are genuine normal measures on $a$ and $b$. We use the factorized $K$ of Seed §1. The following results can be required simultaneously in the construction.

## 1. Agreement on every set of any one generic model

For a full ultrafilter $W'$ extending the old decisions on $I$ define an ultrafilter on $b$ by
$$
 A\in L(W')\quad\Longleftrightarrow\quad
       \{t\in I:e_t^{-1}[A]\in\nu\}\in W'.                         \tag{1}
$$
For **each** $N_b$-generic $G'$ we can choose an admissibility witness $W'$ normal on $Y'=N_b[G']$ for which
$$
                        L(W')\cap Y'=\lambda\cap Y'.              \tag{2}
$$
The measure $L(W')$ on the full power set is uniform and $a$-complete. Completeness follows from the two factors. For any fixed bound $\xi<b$, almost all $t$ contain $\xi$ and only a bounded set of positions in such $t$ is at most $\xi$.

**Proof of (2).** Add a requirement to the lower assertion in [Seed §2](seed.md). At the lower pair $(p,a)$ write $h_0$ for the open map used in that proof and $\nu_0=\{E\subseteq p:p\in h_0(E)\}$. The lower version of $\lambda$ is $h_0(\nu_0)$. Indeed the lower rank map is $h_0|V_{p^+}$ and the lower base distribution is $\nu_0$.

Fix an arbitrary $N_a$-generic $g'$. Lift this same ground covering over $g'$ as in [Transfer §1][T], obtaining $l':N_a[g']\to N_b[G'_0]$ with seed $s=h_0\,''a$. For $A\subseteq a$ in $N_a[g']$ the lower predicate in (1) is in that model with $\nu_0$ in place of $\nu$. Its image contains $s$ just when
$$
                     (h_0|a)^{-1}[l'(A)]\in h_0(\nu_0).
$$
The inverse image here is $A$. Extending the lower seed decisions to the full ultrafilter as in Transfer preserves every one of these tests. Thus (2) holds at the lower pair for every $g'$ with the same lower normal measure. Include this universal assertion when transferring the existence of the choices in Seed, with the ordinary measure defined from the quantified rank map. The predicates, generics, full ultrafilters and membership tests all fit in the ranks used for transfer. This proves (2). For the particular $Y$ and $W$ used to obtain the seed ultrapower the same argument applies to the chosen lower seed, so (2) holds for them too.

For sets in $B_b$, (2) holds for **any** full extension of the old decisions. Indeed the predicate of (1) is then old, using $\nu\in V_b$.

## 2. A choice with ordinary normal guesses

In $B_a$ code a table $T$ with entries
$$
       T(\delta,\eta)\subseteq\mathcal P_\delta(\eta)
       \qquad(\delta<\eta<a\text{ inaccessible}).
$$
Use a counterexample to $W(\delta,\eta)$ if there is one and the full space otherwise. Where possible require the counterexample to belong to all normal fine $\delta$-complete measures on that space. This is possible by [Reflection §1][R] when there is such a measure, and the extra condition is empty otherwise. Choose the first eligible set by a fixed old well-order of $V_a$ and use empty defaults on other pairs. The tests at the two smaller cardinals have bounded rank. Use tagged triples to code the relation.

Write $T'=K(T)\in B_b$, since $K(B_a)=B_b$. Set
$$
                C_\delta=T'(\delta,a), \qquad D_\gamma=T'(a,\gamma)
$$
with the same defaults. Use $\vec C$ as the lower list in [Answers][A], and write $C=K(\vec C)(a)$ for its answer. We have
$$
 \begin{split}
  S&=\{\gamma\in(a,b):\gamma\text{ inaccessible},\
                 D_\gamma=C\cap\mathcal P_a(\gamma)\}\in\lambda,\\
  C&=\{u\in\mathcal P_a(b):\{\gamma:u\in D_\gamma\}\in\lambda\}.    \tag{3}
 \end{split}
$$
For each $\delta<a$ inaccessible and each $y\in\mathcal P_\delta(a)$, testing at $a$ gives
$$
       y\in C_\delta
         \quad\Longleftrightarrow\quad
         \{\eta<a:y\in T(\delta,\eta)\}\in\nu ,
$$
since $K(y)=y$. This assertion about $T,\vec C,\nu$ holds in $V_{a^+}$. Apply $K$ and evaluate at $\delta=a$ to obtain the second line of (3). For the first line, if disagreement occurs on a measure-one set of inaccessible $\gamma$, choose a witness $u_\gamma\in\mathcal P_a(\gamma)$ on each such cut. Normality fixes its size and then each entry of its increasing enumeration. Completeness gives one witness on a measure-one set, contradicting the second line. Here inaccessibles above $a$ have measure one by normality at the measurable $b$.

Thus a **single** ordinary normal measure suffices for (3) and the all-generic assertion (2). If $W(a,b)$ fails then $C$ is externally weakly stationary, belongs to all normal fine $a$-complete measures on the small subsets, and reflects nowhere by Seed. In this case we can restrict $S$ to cuts where $W(a,\gamma)$ fails without changing it modulo $\lambda$. For instance remove a bounded initial segment after which the restriction of $C$ is never the full space. We keep the original definition of $S$ in (3).

## 3. Coherent local guesses on a measure-one set of positions

For $\delta_t$ inaccessible put $P(t)\subseteq a$ equal to the set of $\xi<a$ such that $\gamma=e_t(\xi)>a$ is inaccessible and
$$
        \forall y\in\mathcal P_{\delta_t}(\xi)\quad
          \big(y\in C_{\delta_t}\ \longleftrightarrow\
                                         e_t\,''y\in D_\gamma\big). \tag{4}
$$
Use the empty set otherwise. This uses $\vec C$ and the old table, with no parameter $C$ or $S$. Write $R(t)=e_t\,''P(t)$. There is a single $E\in D^0$ such that for every $t\in E$,

1. $\delta_t$ is inaccessible and $P(t)\in\nu$.
2. For $\gamma<\gamma'$ in $R(t)$,
   $D_\gamma=D_{\gamma'}\cap\mathcal P_a(\gamma)$.
3. For each $\gamma\in R(t)$ the set
   $F_\gamma=\{\beta>\gamma:\beta<b\text{ inaccessible},\
          D_\beta\cap\mathcal P_a(\gamma)=D_\gamma\}$
   belongs to some normal measure on $b$.

For item 3 use an old unary predicate for the indicated property of $\gamma$, defined over $V_{s(b)}$. Use the predicate itself in defining $E$. In particular we do not ask the small model to compute which extensions are measure-one. The conditions defining $E$ are old by higher definable closure.

**Proof.** In the chosen $i:Y\to Z$ evaluate the definition at $\hat t=i\,''b$. Then $\delta_{\hat t}=a$, and
$$
                     i(P)(\hat t)=S,\qquad i(R)(\hat t)=i\,''S .
$$
Indeed at position $\xi<b$, the table entry tested upstairs is $i(D_\xi)$, the lower set is $i(\vec C)(a)=C$, and the increasing enumeration of $\hat t$ takes each $y\in\mathcal P_a(\xi)$ pointwise to $i(y)$. All the required small $y$ are in $Z$. The cut is tested for inaccessibility at $i(\xi)$, equivalent to the original test at $\xi$. This proves both identities. In particular $S\in Z$. The factor $k_{a^+}$ of Seed fixes $S$ and sends $i(\nu)$ to $\lambda$, so $S\in i(\nu)$ by (3).

For item 2 any two positions in $S$ have compatible guesses on the **whole** smaller domain. Apply $i$ to the compatibility assertion for this pair. For item 3 each $\gamma\in S$ has $F_\gamma\in\lambda$, since $S\setminus(\gamma+1)\subseteq F_\gamma$. Thus $i(\gamma)$ satisfies the moved unary predicate. This proves $\hat t\in i(E)$, as required.

In particular $R(t)$ is cofinal in $t$. The construction gives an increasing sequence of globally compatible guesses at a $\nu$-large set of positions, each with measure-one many extensions for some normal measure. The normal measure in item 3 is allowed to vary with the position.

## 4. The missing common extension

For $t\in E$ let $\sigma_t=\sup t$ and put
$$
               B(t)=\bigcup_{\gamma\in R(t)}D_\gamma .
$$
This is a family on $\mathcal P_a(\sigma_t)$. It **reflects at $t$**. Indeed $y\in C_{\delta_t}$ is bounded in $a$, so choose $\xi\in P(t)$ above its supremum. By (4), $e_t\,''y\in B(t)$. Now pull any closure test on $t$ back to $a$ and use the weak stationarity of $C_{\delta_t}$.

Suppose $W(a,b)$ fails. We may arrange that every $D_\gamma$ for $\gamma\in R(t)$ is a counterexample. To do this, shrink $E$ in §3 by requiring $W(a,\gamma)$ to fail at every $\gamma\in R(t)$. This is an old condition large by the same seed proof, after requiring in (4) that $\gamma$ exceed a fixed bound $\beta_0<b$ above a missing member of $C$. More precisely choose $u_0\notin C$, take $\beta_0>\sup u_0$, and discard the $\gamma\le\beta_0$ from $R(t)$ and their positions from $P(t)$. At the seed this replaces $S$ by $S\setminus(\beta_0+1)$, still in $i(\nu)$. Every remaining correct guess omits $u_0$. In the positive case we make no change.

Under failure, $B(t)$ has no reflecting point bounded in $\sigma_t$, since each such point lies below some $\gamma\in R(t)$ and $B(t)$ restricts there to $D_\gamma$. The cofinal reflecting point $t$ prevents *any* end extension to a nonreflecting family. In particular
$$
     \bigcap_{\gamma\in R(t)}F_\gamma
        \ \cap\ \{\beta>\sigma_t: \neg W(a,\beta)\}
                    =\varnothing .                              \tag{5}
$$
In fact the intersection of the $F_\gamma$ alone is empty. A member would have to be at least $\sigma_t$, and cannot be $\sigma_t$ since $\operatorname{cf}(\sigma_t)=a<\sigma_t$ (require $a\in t$ in $E$). Its guess cannot be full as it extends a proper guess. It would thus contradict (5).

The $F_\gamma$ along this chain are decreasing. Every subfamily of size less than $a$ has intersection in some normal measure by going farther along the chain and using §3. Consequently any one of the following findings for a **single** $t\in E$ implies $W(a,b)$.

* Some normal measure on $b$ contains $F_\gamma$ for cofinally many $\gamma\in R(t)$.
* Fewer than $a$ such measures cover cofinally many of the requirements.
* $R(t)\cap S$ is unbounded in $t$.

For the first assertion use $b$-completeness. The second reduces to the first by regularity of $a$. Even $a$ measures $\langle m_i:i<a\rangle$ suffice if on a $\nu$-positive subset of the positions $\xi\in P(t)$ some $i<\xi$ satisfies $F_{e_t(\xi)}\in m_i$. Normality of $\nu$ fixes the index on a measure-one set. For the third use $\lambda$ itself. In the positive case the third condition holds for every $t\in E$ as constructed in §3. Indeed at the seed the positions in $S$ have full guesses. Include the corresponding old condition that all $D_\gamma$ along $R(t)$ are full, shrinking $E$ once more in this case.

In particular, in the negative case, for **every** $t\in E$ we have $e_t^{-1}[S]\notin\nu$, since its intersection with $P(t)\in\nu$ is bounded. This proves the separation
$$
       S\in\lambda,\qquad S\notin L(W')\quad
           \text{for every full }W'\text{ extending }D^0.         \tag{6}
$$
Only the one old positive set $E$ is needed for the second assertion. For any chosen generic, we have full agreement (2) on its model. Thus the additional decision in (6) is precisely one that cannot be inferred from this agreement under failure.

For this choice of table we have the equivalences
$$
 W(a,b)\quad\Longleftrightarrow\quad
 \exists G'\ (C\in N_b[G'])\quad\Longleftrightarrow\quad
 \exists G'\ (S\in N_b[G']).
$$
The first equivalence is [Answers §3][A]. The two sets are interdefinable over any of these models if one of them belongs to it. Use the old table and, from $S$, take the union of the correct guesses over $S$. Even one unbounded subset of $S$ in a generic model suffices for that union. Equations (2) and (6) supply a separate proof of omission of $S$.

## 5. How many normal limits must remain possible?

Let $\mathscr B$ consist of the limits of the fixed row $\langle D_\gamma:\gamma<b\rangle$ as in the second line of (3) using **all** ordinary normal measures on $b$. Assume $\neg W(a,b)$. For *every* $\theta<b$,
$$
     |\{B\in\mathscr B:B\cap\mathcal P_a(\theta)
                             =C\cap\mathcal P_a(\theta)\}|\ \ge b. \tag{7}
$$
Otherwise, for each other limit agreeing up to $\theta$ take a disagreement with $C$. The fewer than $b$ witnesses fit below a common $\eta<b$ by regularity. Now $C$ is the unique limit agreeing with a specified restriction to $\eta$. That restriction belongs to $V_b$, and the normal-limit test is absolute to $V_{s(b)}$. Higher definable closure from the restriction and the old table puts $C$ in $B_b$, a contradiction. In particular a bound strictly below $b$ on the number of distinct limits in **one** such neighborhood would suffice for capture. The same argument applies to a subclass defined over $V_{s(b)}$ from allowed parameters if it still includes $C$.

A direct consequence is a sequence of $b$ pairwise incompatible nodes extending any prescribed correct initial segment, each having extensions on a set in some normal measure. At each step use (7) to choose a different limit agreeing with $C$ beyond the preceding node heights. Go past a disagreement with $C$ and take a correct guess for the new limit at a larger inaccessible height, possible by the first line of (3) for the new measure. Every later choice agrees with $C$ through that disagreement. This argument does not imply that any of the individual measures can be chosen in a lifted model.

The concrete remaining task in §4 is to keep one measure through an $a$-sequence of decreasing requirements. Neither completeness of each separate measure nor the agreement of (2) supplies this. Obtaining $W(a,b)$ would still leave the passage to simultaneous normality for hugeness in [Reflection §2][R].

[A]: ../normal-cut/answers.md
[C]: ../normal-cut/coherence.md
[T]: ../normal-cut/transfer.md
[R]: ../selector-lists/reflection.md
