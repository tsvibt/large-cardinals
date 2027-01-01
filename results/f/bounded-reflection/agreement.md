> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-bounded-reflection/agreement.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# One agreement test for every list of length $a$

This is the shortest route we found from the bounded reflection problem to a **single** selector over a fixed seed. It does not prove that the selector can be handled.

## 1. The setup

Fix one elementary $j:X\to Y$ from [lifting §1](../normality/lifting.md), with $X,Y$ transitive ZFC models containing $V_a,V_b$ respectively and their endpoints. Write $h=j|V_a$, $r=\operatorname{crit}(j)$, $j(r)=a$, $j(a)=b$,
$$
 I=\{x\subseteq a:\operatorname{otp}(x)=r\},\quad
 S=j\,''a,\quad U_0=\{A\in X:A\subseteq I,\ S\in j(A)\}.
$$
For $x\in I$ let $e_x:r\to x$ enumerate it increasingly. Where $x\cap r$ is an ordinal $<r$, denote it by $q_x$.

Write $W(p,t)$ for the assertion that every weakly stationary subset of $\mathcal P_p(t)$ reflects weakly to a subset of $t$ of order type $p$. Use the single-valued finitary tests of [reflection §1](../selector-lists/reflection.md). At the pairs considered here the earlier supercompactness argument applies, so $W(r,a)$ is equivalent to the unrestricted handling of every list of length $a$. Each list may use a different fine $r$-complete ultrafilter. This is distinct from handling all $2^a$ selectors at once.

## 2. The choice made below $a$

For every inaccessible $q<r$, if $W(q,r)$ fails choose a weakly stationary nonreflecting $C_q\subseteq\mathcal P_q(r)$. Otherwise let $C_q=\mathcal P_q(r)$. Use empty defaults at other indices. The whole sequence $\vec C$ belongs to $V_a$. Fix it before applying the map. Define
$$
                         C=h(\vec C)(r).
$$
These choices need not be canonical. What matters is that the rule for what qualifies as a choice is first order and absolute at the two ranks. The assertion about $\vec C$ holds in $V_a$, since all tests at $q,r$ fit there. By elementarity it holds for $h(\vec C)$ at $a$ in $V_b$. Thus
$$
      \neg W(r,a)\quad\Longrightarrow\quad
      C\text{ is weakly stationary and has no reflecting point}.    \tag{1}
$$
All tests on $C$ are actual ones by the rank bound. Note that $C$ need not belong to $X$.

Fix in $X$ a bijection $w:a\to\mathcal P_r(a)$, possible by inaccessibility. Define an old set $E\subseteq I$ by the requirements that $q_x$ exist and be inaccessible, and
$$
       (\forall y\in\mathcal P_{q_x}(r))\quad e_x\,''y\in w\,''x.   \tag{2}
$$
Then $E\in U_0$. Indeed $S\cap a=r$. For every $y\in\mathcal P_r(a)$ the increasing enumeration of $S$ takes $y$ pointwise onto $j(y)$ since $|y|<r$. That is $j(w)(j(\xi))$ for the index $\xi$ of $y$.

## 3. One diagonal

Look for one $x\in E$ satisfying
$$
                 \forall y\in C_{q_x}\quad e_x\,''y\in C.          \tag{3}
$$
This implies $W(r,a)$. Pull any finitary test on $x$ back along $e_x$, choose a closed $y\in C_{q_x}$ using weak stationarity, and use (3). This gives a reflecting point of $C$, contrary to (1) if $W(r,a)$ fails. **No prior prediction property of $r$, no simultaneous list of demands on different seeds and no elementarity of $e_x$ are needed.**

The test can be expressed by a diagonal of members of $U_0$. For $\xi<a$ with $w(\xi)\in C$ put $A_\xi=E$. If $w(\xi)\notin C$, put
$$
 A_\xi=\{x\in E:w(\xi)\not\subseteq x\
                    \lor\ e_x^{-1}[w(\xi)]\notin C_{q_x}\}.
$$
Each individual choice is in $X$. In the second case, at $S$ the preimage of $j(w(\xi))$ is precisely $w(\xi)$, and the comparison set is $j(\vec C)(r)=C$. Thus $A_\xi\in U_0$ in both cases. The sequence is external. By (2) and injectivity of $e_x$,
$$
   \Delta_{\xi<a} A_\xi=\{x\in E:x\text{ satisfies (3)}\}.           \tag{4}
$$
Indeed if (3) fails, a violating image $e_x\,''y$ equals $w(\xi)$ for some $\xi\in x$, giving a failed test. The other direction follows by taking the preimage of a failed test.

For a single selector put
$$
 g(x)=\min\{\xi\in x:x\notin A_\xi\}
$$
where possible, with default $\min x$. If any extension of $U_0$ to an ultrafilter makes $g$ constant with value $\xi$, intersect that fiber with $A_\xi$. We obtain a point of (4), proving $W(r,a)$. Even nonemptiness of (4) suffices. In the other direction if $W(r,a)$ fails then for **each** fixed seed as above the constructed selector has no compatible constant fiber. Indeed for every $\gamma<a$ a single old large set forces $g(x)\ge\gamma$, by the bounded diagonal calculation in [diagonal §3](diagonal.md).

**Converse for the stated rule.** If $W(r,a)$ holds, elementarity applied to the default in §2 gives $C=\mathcal P_r(a)$. Then $A_\xi=E$ for every $\xi$, the diagonal is exactly $E$, and $g(x)=\min x$ everywhere. Every ultrafilter extending $U_0$ makes this selector constantly zero almost everywhere. Thus nonemptiness in (4), existence of a compatible constant fiber for this $g$, and $W(r,a)$ are equivalent. In fact $g\in X$ is also equivalent, since the old seed handles all selectors in $X$. The converse uses the particular default. The sufficient direction only needs all $C_q$ at inaccessible indices to be weakly stationary and to witness failure whenever possible.

The construction requires the truth values at smaller pairs $(q,r)$, all decided within $V_a$. The equivalent test is a reduction in the number of simultaneous requirements on the measure. There is no claim of a reduction in consistency strength or of a measure handling all selectors simultaneously.

## 4. What makes the test external

For $x\in E$ define the local positive indices
$$
       P_x=\{\xi\in x:w(\xi)\subseteq x,\
                                  e_x^{-1}[w(\xi)]\in C_{q_x}\}.
$$
The map $x\mapsto P_x$ is old, using defaults off $E$. The objective is a single inclusion
$$
                      P_x\subseteq \{\xi<a:w(\xi)\in C\}.
$$
Every individual positive assertion on the right is the seed decision on the corresponding old query $\{x\in E:\xi\in P_x\}$. The choice of $C$ in §2 makes that answer pattern depend only on $h$ and $\vec C$, not on the list to be handled. Making the reverse inclusion on $x$ a requirement is unnecessary.

If the answer pattern belonged to $X$, its negative tests could be assembled in $X$. The old normality calculation would put (4) in $U_0$. More generally, **any** $D\in X$ with $D\subseteq\{\xi:w(\xi)\in C\}$ and $P_x\subseteq D$ on some $x\in E$ would suffice. The earlier [weak amenability obstruction](../normality/lifting.md) precludes using general weak amenability of the concrete measures. It does not decide (3) for this particular sequence.

A natural next target is therefore to select the lower counterexamples $C_q$ so that the image at $r$ contains one of these bounded copies. The gap is exactly the simultaneous inclusion for all $y\in C_{q_x}$ at a single $x$. Separate membership in $U_0$ of all the $A_\xi$ does not establish that inclusion.
