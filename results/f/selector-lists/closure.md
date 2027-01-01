> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-selector-lists/closure.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Closure criteria for normality on external selectors

Work in ZFC. Let $r<a$ be uncountable cardinals, $r$ strongly compact, $a$ measurable. This applies to the super almost huge critical points below the large $a$ in [normality §2](../normality/normal.md). Indeed given a desired degree of supercompactness below the first image of an almost huge embedding, use the pointwise image of that ordinal as seed. The required sequence is in the target by the short-sequence closure there.

Alternatively, [the trace lemma](reflection.md) shows that every critical point of the fixed maps used in [capture](capture.md) is itself supercompact when $a$ is supercompact. Thus the finite-list result applies at the very same $r$. The proof still need not preserve its old measure.

Write $I=\{x\subseteq a:\operatorname{otp}(x)=r\}$. A selector on $I$ is a function $f$ with $f(x)\in x$. Say a list is handled if there is a fine $r$-complete ultrafilter on $I$ making each selector in the list constant almost everywhere. The measure may vary with the list. There is no requirement here that it extend particular old decisions.

## 1. A sharp closure test for lists shorter than $r$

For each cardinal $0<\nu<r$ the following are equivalent.

1. Every list of $\nu$ selectors is handled.
2. For every $d:{}^\nu a\to\mathcal P_r(a)$ there is an $x\in I$ with
$$
               t\in{}^\nu x\quad\Longrightarrow\quad d(t)\subseteq x.       \tag{1}
$$
3. For every $f:I\to{}^\nu a$ with $f(x)\in{}^\nu x$, some fiber contains extensions of every member of $\mathcal P_r(a)$.

Here $\mathcal P_r(a)$ denotes subsets of size strictly below $r$. To see $1\Rightarrow3$, apply the handling measure to the coordinate selectors. Use completeness to intersect all the constant fibers and any fewer than $r$ fineness tests. Conversely the fiber in 3 and the cones of supersets of members of $\mathcal P_r(a)$ generate a proper $r$-complete filter, which extends to an $r$-complete ultrafilter by strong compactness. If 3 fails, choose $d(t)$ whose cone avoids the fiber of $t$, and use $t=f(x)$ to contradict (1). If 2 fails, take for each $x$ a tuple violating (1). Its fiber misses the cone above $d(t)$, contradicting 3.

There is a version preserving any given proper fine $r$-complete filter $\mathcal D$. Require the ultrafilter to extend $\mathcal D$ in 1 and the fiber to be $\mathcal D$-positive in 3. Replace 2 by
$$
 \forall (D_t:t\in{}^\nu a)\in{}^{({}^\nu a)}\mathcal D\quad
          \exists x\in I\quad\forall t\in{}^\nu x\quad x\in D_t.
$$
The same proofs apply. Thus preserving an old filter requires meeting arbitrary indexed filter sets, whereas plain fineness uses just the cones.

## 2. All finite lists work

Fix a positive integer $n$ and $d:{}^n a\to\mathcal P_r(a)$. Fix a normal measure $D$ on $a$. In a sufficiently large regular $H_\theta$ name $a,r,d,D$ and a well-order predicate giving definable Skolem functions. Build an elementary submodel $M_0$ of size $<r$ with $M_0\cap r$ an ordinal. For instance take a countable chain of Skolem hulls, including at the next step all ordinals below every element of the current intersection with $r$. Regularity of $r$ suffices.

Given $M_i$ of size $<r$, choose $\zeta_i< a$ above $\sup(M_i\cap a)$ and in every set in $M_i\cap D$. This uses $a$-completeness. Take $M_{i+1}$ to be the Skolem hull of $M_i\cup\{\zeta_i\}$. Then $M_{i+1}\cap a$ end-extends $M_i\cap a$. In fact if $\eta\in M_i\cap a$ is positive and a Skolem term with old parameters evaluated at $\zeta_i$ is below $\eta$, totalize that term to a function on $a$ into $\eta$ by replacing values outside $\eta$ by zero. This function is in $M_i$ by definability in the expansion. It has a unique $D$-almost constant value, which by elementarity belongs to $M_i$. Its large fiber belongs to $M_i$ as well, proving the claim. In particular $M_{i+1}\cap r=M_i\cap r$.

Use unions at limits and continue for $r$ steps. Put $M=\bigcup_{i<r}M_i$, $x=M\cap a$. There are $r$ distinct added points, and each proper initial segment of $x$ has size below $r$ by end-extension. Thus $x$ has order type $r$. Each finite tuple from $x$ belongs to $M$, so $d(t)\in M$. Its size is an ordinal in $M\cap r$, which is an initial segment of $r$. Taking an enumeration inside $M$ gives $d(t)\subseteq M$. This proves (1), hence the finite-list assertion.

One may even preserve a fixed filter. Let $\mathcal D$ consist of the sets containing all $x\in I$ closed under some $F:[a]^{<\omega}\to\mathcal P_r(a)$, with closure by inclusion. These sets form a proper fine $r$-complete filter. Pointwise union combines fewer than $r$ functions, and the same elementary chain naming $F$ produces a closed $x$. For a family $(D_t:t\in{}^n a)$ in this filter choose witnessing functions $F_t$. Take
$$
    F(u)=\bigcup\{F_t(v):t\in{}^n u,\ v\subseteq u\}
           \qquad (u\in [a]^{<\omega}).
$$
Closure under $F$ implies $x\in D_t$ for every $t\in{}^n x$, by taking $u$ to include the desired arguments and the range of $t$. Thus the filter version of §1 applies. No identification of this filter with the decisions of a specific old measure is claimed.

This argument does not give the countable-list case. A union at a limit of countable cofinality may miss countable tuples of its own members. Closing it under such tuples can introduce new small ordinals, losing the end-extension property.

## 3. A test for one prescribed $a$-list

For $\vec f=(f_i:i<a)$ define
$$
 G_{\vec f}=\{y\in\mathcal P_r(a):\exists x\in I\ (y\subseteq x
                \land (\forall i\in y)\ f_i(x)\in y)\}.
$$
Suppose $r$ is $a$-supercompact. The following are equivalent.

1. The list is handled.
2. $G_{\vec f}$ belongs to some normal fine $r$-complete ultrafilter on $\mathcal P_r(a)$.
3. $G_{\vec f}$ belongs to every such ultrafilter.

Given a handling measure, write $g(i)$ for the chosen value. Every such normal measure concentrates on $y$ closed under $g$. Indeed a regressive choice of an offending $i$ would be almost constant, contradicting fineness at $g(i)$. For any such $y$, intersect the fewer than $r$ fibers indexed by $y$ with the cone on $y$ to obtain the required $x$. Conversely choose witnesses $x_y$ on the large set in 2 and use any default elsewhere. The pushforward under $y\mapsto x_y$ is fine and $r$-complete. For each $i$, the value $f_i(x_y)$ lies in $y$ almost everywhere and hence is almost constant by normality. This gives 1.

Equivalently $G_{\vec f}$ contains an entire family $\{y:g\,''y\subseteq y\}$ for some unary function $g:a\to a$. The forward argument proves inclusion for every such closed $y$ using the selected values. Conversely the family belongs to every normal fine measure.

For every $x\in I$, the trace $G_{\vec f}\cap\mathcal P_r(x)$ contains a club. Use the subsets closed under $i\mapsto f_i(x)$ on $x$. In fact $G_{\vec f}$ is stationary in $\mathcal P_r(a)$ for the finite-function club tests. Given a finitary function $F:[a]^{<\omega}\to a$, use the construction of §2 naming $F$ to obtain a closed $x\in I$, then take a small subset of $x$ closed under both $F$ and $i\mapsto f_i(x)$. The same argument accommodates a map to $\mathcal P_r(a)$ with closure interpreted by inclusion.

Consequently an unhandled list would give a set $\mathcal P_r(a)\setminus G_{\vec f}$ large for **every** normal fine $r$-complete measure and nonstationary on each $x$ of order type $r$. The conversion of club information on those $x$ into positivity for a normal measure remains open in this argument. In particular the finite-list theorem does not prove normality on a prescribed $a$-list or the huge lower bound.
