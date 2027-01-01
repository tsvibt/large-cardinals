> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/rows.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# One row, or a small list of possible answers

Fix an original covering $H:B_a\to B_b$, write $h=H|V_a$ and let $r=\operatorname{crit}(h)$, $h(r)=a$. Assume $a$ supercompact. Put $S_u=V_{u+1}$. Use the higher truth and closure assumptions of [the setup][O]. A predicate on $V_a$ is **old** if it belongs to $B_a$. A collection of predicates will be called **definable** here if given over $V_{s(a)}$ from $a,B_a$ and finitely many old parameters. In particular every member of $V_a$ is an allowed parameter. We do not assume that such a collection has an old enumeration or that its members are old.

A counterexample at $(r,a)$ is a weakly stationary subset of $\mathcal P_r(a)$ reflecting weakly on no subset of $a$ of order type $r$. Weak stationarity uses single-valued closure tests on finite subsets. Write $W(r,a)$ for the assertion that there is no counterexample.

## 1. Using one output of one map

No old predicate can be a counterexample. Indeed $H$ would send it to an actual counterexample at $(a,b)$, which reflects at $h\,''a$. Pull any test on that set back to $a$ and use a closed member $y$ of the original family. Its image $h(y)=h\,''y$ is a closed member of the moved family, since $|y|<r$.

Suppose $r<\xi<a$ is inaccessible and
$$
        f:S_\xi\longrightarrow S_a,\qquad
        \operatorname{crit}(f)=\xi,\qquad f(\xi)=a
$$
is elementary. In $S_\xi$ choose $P$ to be **any** counterexample at $(r,\xi)$ if one exists, and the full family otherwise. The tests and their graphs can be coded on $V_\xi$ and likewise at $a$, so $f$ preserves this specification and $W(r,\xi)\leftrightarrow W(r,a)$. Consequently
$$
                         W(r,a)\iff f(P)\in B_a .                    \tag{1}
$$
The full family is old by definability. No choices of $P$ need to commute between different lengths. In particular, finding **one** such map with range contained in $B_a$ would suffice. This latter assertion is only sufficient. By short sequence closure it is equivalent to oldness of the code $(X,y)\mapsto[y\in f(X)]$ for $X\in S_\xi$, $y\in V_a$, since $S_\xi\in V_a$ has size less than $a$.

There are many external maps $f$ by [the nested construction][C]. For any one of them the restrictions $X\mapsto f(X)\cap V_\eta$ are genuine elementary maps $S_\xi\to S_\eta$ of critical point $\xi$ taking $\xi$ to $\eta$, for almost every $\eta$ in **every** normal measure on $a$. Evaluate this assertion at $a$ in its normal ultrapower $j$. There $j(f)(X)\cap V_a=f(X)$ for every $X\in S_\xi$, the domain is fixed and the target $S_a$ is correct by closure under $a$-sequences. In particular the problem of predicting a row can be posed entirely with genuine smaller maps.

## 2. The amount of uniform prediction that suffices

For $P\subseteq V_a$ write $P|\eta=P\cap V_\eta$. A list $R$ assigns to each inaccessible $\eta<a$ a set $R_\eta\subseteq S_\eta$ of guesses. Write
$$
             G_R(P)=\{\eta<a:\eta\text{ inaccessible and }P|\eta\in R_\eta\}.
$$

**Lemma.** Let $\mathcal A$ be a nonempty definable collection of predicates. Suppose there is a normal measure $\nu$ on $a$ and a list $R$ such that
$$
    |R_\eta|<\eta\quad \nu\text{-almost everywhere},\qquad
    G_R(P)\in\nu\quad(P\in\mathcal A).
$$
Then $|\mathcal A|<a$, and every member of $\mathcal A$ is old. Neither $R$ nor $\nu$ has to be definable.

**Proof.** Normality fixes a cardinal $\rho<a$ equal to the width almost everywhere. If there are $\rho^+$ distinct members, take a common level below $a$ distinguishing each pair, using regularity and $\rho^+<a$. Intersect the $\rho^+$ good sets with the width set and the tail above this level. At any point of the intersection the list must have more than $\rho$ entries. Thus $|\mathcal A|\le\rho$. Each member is uniquely specified in $\mathcal A$ by some bounded restriction, which is an allowed parameter. Apply definable closure. $\square$

Here is a version that needs only **one** desired output. Let $\mathcal D$ be any nonempty collection of normal measures on $a$ definable in the same sense, with the same allowed parameters. For example take all normal measures, those containing a particular old positive set, or projections from supercompactness at $|V_{a^++\omega}|$ satisfying some such decisions. These tests are correct in $V_{s(a)}$. Suppose $R$ has an old code and width $<\eta$ at the inaccessible levels. Then
$$
            (\forall \nu\in\mathcal D)\ G_R(P)\in\nu
                        \quad\Longrightarrow\quad P\in B_a .        \tag{2}
$$
Apply the lemma to the definable class of **all** predicates meeting the left side, and choose any one $\nu\in\mathcal D$. One can likewise use guessing on a club relative to a fixed old stationary set $T$ of inaccessibles. In that case take the definable collection of predicates guessed on a club relative to $T$. If there were $a$ distinct such predicates, diagonally intersect the witnessing clubs and close under bounds distinguishing pairs of predicates. At $\eta\in T$ in this club, the first $\eta$ predicates would require $\eta$ distinct guesses. Thus the collection has size $<a$, and bounded separation again applies.

For (1) it suffices that an old relation $R$ at each sufficiently large inaccessible $\eta$ list fewer than $\eta$ possible values at $P$ of comparison maps into $S_\eta$, and that $f(P)|\eta$ be listed in the sense of (2). It suffices equally to list possible local graphs for the whole row by coding the graphs on $V_\eta$ and taking their values at $P$ above its rank. There is no global width bound below $a$ in this test.


## 3. What happens with the actual old sequence

Use the canonical old relation $\langle D_\eta:\eta<a\rangle$ of [Decisions][D]. At the relevant inaccessible lengths the entries are counterexamples if $W(r,a)$ fails, with full defaults when it holds. Those lengths belong to every normal measure on $a$. Set $Z=\mathcal P_r(a)$ and
$$
 A_y=\{\eta\text{ relevant}:y\in D_\eta\},\qquad
 B_\nu=\{y\in Z:A_y\in\nu\},\qquad
 S(P)=\{\eta\text{ relevant}:D_\eta=P|\eta\}.
$$
The use of a singleton guess gives the exact identity
$$
                    S(P)\in\nu\quad\Longleftrightarrow\quad P=B_\nu
                         \qquad(P\subseteq Z).                       \tag{3}
$$
Indeed at $a$ in the normal ultrapower, $j(D)_a=B_\nu$ and $j(P)\cap V_a=P$. Equivalently, diagonally intersect the chosen sides of the $A_y$ and take closure points of an enumeration of $Z$. Distinct $P$ have bounded intersection of their sets $S(P)$.

**Dichotomy.** If $W(r,a)$ holds then $B_\nu=Z$ for every normal measure. If it fails, take any nonempty definable class $\mathcal D$ of normal measures as in §2. Then

* $\{B_\nu:\nu\in\mathcal D\}$ contains at least $a$ distinct predicates, all counterexamples.
* For every $\nu\in\mathcal D$ and every $\gamma<a$, at least $a$ distinct answers still occur among measures in $\mathcal D$ with $B_\tau|\gamma=B_\nu|\gamma$.
* For every $P\subseteq Z$, no old $T$ positive for some member of $\mathcal D$ can force agreement on $P$. More precisely some $\tau\in\mathcal D$ contains $T\setminus S(P)$.

For the first two conclusions, [Decisions, §2][D] gives counterexamples. Each indicated collection is definable since the extra bounded restriction is an allowed parameter. A nonempty such collection of size $<a$ would have all its members old by bounded separation as in §2, contradicting §1. For the last conclusion restrict $\mathcal D$ to the measures containing $T$, and use (3) and the first conclusion. The same proofs permit any $<a$ prescribed old decisions consistent with a member of $\mathcal D$, by short sequence closure. In particular each $S(B_\nu)$ is large for the corresponding measure but cannot contain an old positive subset, even modulo the ideal of sets null for every member of $\mathcal D$.

Even if $R$ is an **external** list of width $<\eta$ at every inaccessible $\eta$, for any **one** normal measure $\rho$ fewer than $a$ of the distinct answers above can have $G_R(B_\nu)\in\rho$, by the width calculation in §2. Yet the old singleton list $D_\eta$ guesses **each** answer on a set large for its own measure. Replacing a common measure by individually chosen measures loses exactly the uniformity used in that calculation.

## 4. A tree test that avoids choosing a measure

For any such $\mathcal D$ form the old relation of possible initial answers
$$
   T_\eta=\{B_\nu|\eta:\nu\in\mathcal D\}\qquad(\eta<a).
$$
This is a tree under restriction, with projections onto all lower levels. Under failure each cone eventually has width at least $\rho$ for every fixed cardinal $\rho<a$, by distinguishing $\rho$ of its answers at a bounded level using §3. Thus there is a club $C\subseteq a$ such that at every inaccessible $\eta\in C$ **each** cone starting strictly below $\eta$ has at least $\eta$ nodes at level $\eta$. To see this, at each $\gamma<a$ take a common bound for all nodes through $\gamma$ and all cardinals through $\gamma$. There are fewer than $a$ of both. Close under this bound and take inaccessible closure points. Surjectivity of the projections retains all the lower bounds.

In particular it suffices for $W(r,a)$ that on stationarily many inaccessible $\eta$ some nonempty cone based strictly below $\eta$ have width $<\eta$ there. Only the possible answers enter this width test.

[O]: ../rank-and-extensions/factor.md
[C]: ../lift-barriers/coherent.md
[D]: ../lift-barriers/decisions.md

