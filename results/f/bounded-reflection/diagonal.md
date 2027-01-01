> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-bounded-reflection/diagonal.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A single external selector and the old seed filter

This gives an exact reduction for lists of length strictly below $r$ **when the old decisions must be kept**. The unrestricted closure question in [closure §1](../selector-lists/closure.md) is a consequence of the proposed test. The test itself remains open here.

## 1. Fixed data and a coding fact

Use the fixed transitive models and lift $j:X\to Y$ in [capture](../selector-lists/capture.md), with critical point $r$, $j(r)=a$, $j(a)=b$ and $S=j\,''a$. Put
$$
 I=\{x\subseteq a:\operatorname{otp}(x)=r\},\qquad
 U_0=\{A\in X:A\subseteq I,\ S\in j(A)\}.
$$
Use strong compactness of $r$, available by the trace lemma in [reflection §3](../selector-lists/reflection.md) under its hypotheses. The filter on old sets is fine and closed under ambient intersections of fewer than $r$ members, since $X$ is closed under sequences shorter than $a$.

For every $0<\nu<r$ fix an injection $\pi_\nu:{}^\nu a\to a$ in $X$, using inaccessibility of $a$ and the correctness of these sequence spaces. Then
$$
         E_\nu=\{x\in I:\pi_\nu\,''({}^\nu x)\subseteq x\}
                   \in U_0.                                    \tag{1}
$$
In fact every $\nu$-sequence in $S$ equals $j(t)$ for a $\nu$-sequence $t$ in $a$. Take the coordinatewise preimages, use closure of $X$ and use $j(\nu)=\nu$. Now $j(\pi_\nu)(j(t))=j(\pi_\nu(t))\in S$. This proves (1) without assuming that the list of selectors to be coded belongs to $X$.

## 2. External diagonal intersections

For an arbitrary ambient sequence $\vec A=(A_\xi:\xi<a)$ of members of $U_0$, let
$$
       \Delta\vec A=\{x\in I:(\forall \xi\in x)\ x\in A_\xi\}.
$$
Let $\mathcal D$ be the family of all ambient supersets in $I$ of such diagonals. Call a filter normal if it is closed under the displayed diagonal operation for arbitrary sequences from the filter.

**Proposition.** The following assertions are equivalent.

1. Each single ambient selector $f(x)\in x$ is constant modulo some fine $r$-complete ultrafilter extending $U_0$.
2. Every list of fewer than $r$ ambient selectors is handled simultaneously by such an ultrafilter.
3. Every $\Delta\vec A$ as above is nonempty.
4. There is a proper normal fine $r$-complete filter on $I$ extending $U_0$.
5. $\mathcal D$ is such a filter, and every list in item 2 can be handled by an ultrafilter extending $\mathcal D$.

The filter in item 5 is the least one satisfying item 4. The handling ultrafilters may vary with the lists. They are not asserted to be normal on all selectors.

**Proof.** If a diagonal is empty, take $f(x)$ to be the least $\xi\in x$ with $x\notin A_\xi$. No fiber is compatible with $U_0$, proving $1\Rightarrow3$. Also $4\Rightarrow3$ is immediate.

Assume 3. Constant sequences show $U_0\subseteq\mathcal D$. Pointwise intersection gives $r$-completeness, and 3 gives properness. To see normality, take $B_\xi\in\mathcal D$ and choose $A_{\xi,\eta}\in U_0$ with
$$
        \Delta_{\eta<a} A_{\xi,\eta}\subseteq B_\xi .
$$
Code the pairs by $\pi_2$. Take $C_{\pi_2(\xi,\eta)}=A_{\xi,\eta}$, filling unused entries by $I$. Then $E_2\cap\Delta\vec C\subseteq\Delta\vec B$ by (1). Minimality follows since every filter in 4 contains all the original diagonals.

For a single selector $f$, some fiber is $\mathcal D$-positive. Otherwise the diagonal of the complements of the fibers would belong to $\mathcal D$ and be empty. Adjoin this fiber to $\mathcal D$. Intersecting a filter member with the fiber gives a base for a proper $r$-complete filter, so strong compactness gives an $r$-complete ultrafilter extending it.

For a list $(f_i:i<\nu)$ use the single selector
$$
          f(x)=\pi_\nu((f_i(x):i<\nu))\quad(x\in E_\nu),
$$
with default $\min x$ off $E_\nu$. A constant value of this selector on a large set fixes the entire tuple by injectivity and (1). The empty list is automatic. This proves $3\Rightarrow5$ and the remaining implications are immediate. The same coding directly gives $1\Rightarrow2$. $\square$

## 3. What a negative answer would require

Each **bounded** diagonal already has the old decision. Namely, for any $\gamma<a$,
$$
      B_\gamma=\{x\in I:(\forall \xi\in x\cap\gamma)\ x\in A_\xi\}
                         \in U_0.                                \tag{2}
$$
The restricted sequence belongs to $X$. Evaluate at $S$, using $S\cap j(\gamma)=j\,''\gamma$ and $S\in j(A_\xi)$ for every $\xi<\gamma$. The whole sequence of these bounded decisions need not be in $X$.

Consequently failure is equivalent to the existence of an ambient selector $f$ for which
$$
 \forall\gamma<a\quad \exists B\in U_0\quad
                       (\forall x\in B)\ f(x)\ge\gamma .          \tag{3}
$$
Indeed the least offending index in §2 has (3) by (2), and (3) rules out a constant fiber for every extension. This strengthens a fiber-by-fiber obstruction to a tail obstruction with **one old set for each bound**. Equivalently there are decreasing $B_\gamma\in U_0$ such that for every $x$ some $\gamma<\sup x$ has $x\notin B_\gamma$. In one direction take (2) and use that $x$ has no largest member. In the other, choose the first such $\gamma$ and the least member of $x$ above it. This is a selector satisfying (3).

For example, suppose a proposed $d:{}^\nu a\to\mathcal P_r(a)$ for $0<\nu<r$ has no closed $x\in I$. Take $B_\gamma$ to require closure under $d$ on tuples in $({}^\nu(x\cap\gamma))$. The restriction of $d$ to $({}^\nu\gamma)$ has rank below $a$ by inaccessibility and regularity. At the seed each tested tuple is $j(t)$ and $j(d(t))=j\,''d(t)\subseteq S$ by the size bound. Thus $B_\gamma\in U_0$. Every violating tuple in $x$ is bounded strictly below $\sup x$, since $\nu<r$ and the order type of $x$ is $r$. This supplies the decreasing family and hence a single selector as in (3).

Conversely under the proposition's equivalent conditions, the closed sets for **all** such external $d$ belong to the same normal filter $\mathcal D$. At index $\pi_\nu(t)$ put the old cone requiring $d(t)\subseteq x$. Intersect the resulting diagonal with $E_\nu$. The filter contains every such intersection. Thus the requirement at arbitrarily many separate arities holds in one filter. It still leaves open simultaneous normality of an ultrafilter on a list of length $r$ or more.
