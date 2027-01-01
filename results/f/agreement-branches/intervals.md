> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/intervals.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Combining disjoint parts of the fixed agreement tree

Use the hypotheses and notation of [fixed §§1–2](../agreement/fixed.md), including the fixed $h$, $A$, $C$, $\vec C$, $\nu$ and $T(q)$. We find one point carrying agreements from unboundedly many different nodes. The point need not be in $A$. We obtain a normal-measure-large sublist of tests at that point, short of weak stationarity.

## 1. A common measure and a compatible first segment

For $\nu$-almost all $q$ there is **one** normal measure $D$ on $r$ with this property. For each $\rho<r$ there is a node $t$ at level $\rho$ such that for every $\eta\in[\rho,r)$ we can take the system of [fixed §1](../agreement/fixed.md) with the same $D$, with $W_\eta$ principal at an extension $t_*$ of $t$. The set $L\in D$ of product levels may depend on $\eta$. In particular for every $\delta\in L$ above $\eta$, every $\alpha\in(\delta,r)$ and every $\xi<a$, there is a node $s$ of length $\alpha$ extending $t_*$ with $s(\delta)>\xi$. Indeed the product at $\delta$ gives this inequality almost everywhere since $\mu$ contains tails. Coherence imposes both requirements at level $\alpha$.

For the additional quantifier order, repeat the proof of [fixed §2](../agreement/fixed.md) in $M$ with $D'=\mu$. For every $\rho'<a$ take $t'=p_{\rho'}$, which individually belongs to $M$. For every $\eta'\ge\rho'$ below $a$, the construction there yields measures principal at $p_{\eta'}$, extending $p_{\rho'}$, with that same $D'$. Transfer this first-order statement by $i$ at index $r$. No simultaneous internal sequence of the $p_{\eta'}$ is needed.

## 2. A large sublist at one point

Assume $C_q$ weakly stationary for inaccessible $q$, as in the application. Fix $q,D$ as in §1. For $\delta<r$ prescribe a test $d_\delta:[r]^{<\omega}\to r$. We allow the test at $\delta>0$ to be evaluated by an arbitrary rule depending on the first $\beta_\delta<\delta$ terms of the eventual increasing enumeration $e:r\to a$, with these lengths prescribed in advance.

**Theorem.** There is one $x$ of order type $r$ with $x\cap r=q$ such that for $D$-almost all $\delta$ there is
$$
 y_\delta\in C_q,\qquad \delta\in y_\delta,\qquad
 e_x\,''y_\delta\in C,\qquad
 d_\delta(e_x|\beta_\delta)\,''[y_\delta]^{<\omega}\subseteq y_\delta .
$$
Here the rule notation includes a fixed test by taking a constant rule. The same proof allows a countable list at each index. In the refined case where $C_q$ belongs to a normal fine $q$-complete measure on $\mathcal P_q(r)$ we can take fewer than $q$ tests at each index and prescribe a subset of $r$ of size $<q$ to be included in $y_\delta$, with the same dependence on the first segment.

**Proof.** By normality restrict to a set in $D$ where $\beta_\delta$ is constant. Take $\rho$ greater than both that constant and $q$, and choose $t$ by §1. Evaluate the rules on its indicated prefix. For each remaining $\delta$ choose $y_\delta$ in $C_q$ containing $\delta$ and closed under the resulting tests. Use marker coding for countably many tests including the constant $\delta$ as in [lift §2](../bounded-reflection/lift.md). In the refined case, closure under each test holds on a measure-one set by normality and fineness. Intersect the fewer than $q$ tests and the cones at the required points by completeness.

Restrict further to inaccessibles $\delta>\rho$ with $y_\delta\cap\delta$ equal to one fixed set $v$. Indeed $y_\delta\cap\delta$ is bounded in $\delta$ as $|y_\delta|<q<\delta$. Normality first fixes a bound below $r$, then $r$-completeness and strong limit cardinality fix the subset. Choose $\eta\ge\rho$ below $r$ with $v\subseteq\eta$, and take $t_*,L$ from §1. Intersect our index set with $L$ and the club of closure points in $r$ for $\delta\mapsto\alpha_\delta=\sup(y_\delta)+1$, using zero off its domain. Keep only indices above $\eta$. The result $H$ belongs to $D$. For $\delta\in H$ we have
$$
 y_\delta\subseteq v\cup[\delta,\alpha_\delta),\qquad
 \alpha_\delta<\delta'\text{ whenever }\delta<\delta'\text{ lie in }H .
$$

Begin $e$ with $t_*$. In increasing order of $\delta\in H$, first fill all vacant positions below $\delta$ in increasing order above the previous values. At a limit of earlier blocks take their union before filling the gap. The domain so far is an initial segment of length at most $\delta$, and its values are bounded in $a$ by regularity. Use §1 to choose a node $s_\delta$ of length $\alpha_\delta$ extending $t_*$ with $s_\delta(\delta)$ above all those values. Copy its entire interval $[\delta,\alpha_\delta)$ to $e$.

This gives a strictly increasing sequence of length $r$ as $H$ is unbounded. Its range $x$ satisfies $x\cap r=q$ because $t$ has length greater than $q$ and extends into an enumeration with that intersection. At each $\delta\in H$, $e$ agrees with $s_\delta$ on $y_\delta$, including the common part $v$. Thus $e\,''y_\delta\in C$ by exact agreement at that node. The tests are the ones evaluated using $t$. In fact two-way agreement holds for **every** member of $\mathcal P_q(\eta\cup[\delta,\alpha_\delta))$ by this same argument. $\square$

## 3. When all rows of an array can be handled

For an array with $r$ rows of tests indexed by $\delta<r$, suppose the witnesses at the preceding root-selection step can be chosen so that the corresponding sets $v_i$ for the rows $i<r$ all lie inside one $\eta<r$. Use fixed tests here, or rules whose necessary first segment is common. Then one $x$ works for **unboundedly many indices in each row**. Indeed choose the common $t_*,L$ at this $\eta$, increasing $\eta$ if necessary to cover the first segment. Schedule each row $r$ times in $r$ steps. At each step choose a good index of that row in $L$ above the supremum of all earlier block endpoints. Carry out the same interval construction. In particular if each row repeats a single test, all the given tests can be met under the common bound hypothesis.

This hypothesis obstructs a straightforward repetition proof. For a row repeating the constant test $i$, every possible $v_i$ must contain $i$ since $\delta>i$ almost everywhere. Thus the family of all constant tests has no common bound in this construction. For a single list, if tests labeled $i<\delta$ are scheduled at position $\delta$, normality makes the label constant almost everywhere. Even putting fewer than $q$ such labels at each index makes the set of these labels constant almost everywhere by the same bounded-root argument.

The gluing does not control small sets of positions meeting multiple later blocks, or queries about the full enumeration. It gives no cofinal branch and leaves the full inclusion open.

## 4. Dependence on the enumeration with no prescribed support

In §2 replace the prescribed lengths by the following condition. At each inaccessible $\delta>q$, for every increasing $e:r\to a$ and each individual output of the rule producing $d_\delta(e)$, there is a $\beta<\delta$ such that every increasing $e'$ agreeing below $\beta$ has the same output. This applies separately to evaluation at each finite argument. The lengths may depend on $e$ itself. The conclusion remains true, with $d_\delta(e_x)$ used in the theorem. For simplicity take one test at each index.

Take just **one** coherent family $W$ with product levels $L\in D$, without requiring the principal node at a later root length. For $\delta\in L$ above $q$, the whole test is determined by $s=e|\delta$. Every node $s$ there admits such extensions. Since $2^r<a$, $W_\delta$ selects one almost constant test. Choose $y_\delta\in C_q$ containing $\delta$ closed under that test. For each $s$ realizing it, take the supremum of support lengths for the finite arguments from $y_\delta$ at any extension of $s$. This is below $\delta$ by regularity and $|y_\delta|<q$. Every extension of the corresponding shorter prefix agrees on those evaluations. By $a$-completeness arrange a common bound $\beta_\delta<\delta$ on a $W_\delta$-large set of nodes. Now restrict to a $D$-large subset of $L$ with $\beta_\delta=\beta$ and $y_\delta\cap\delta=v$ both fixed, and choose $\eta>\max(\beta,q)$ containing $v$ as a subset. Thin by the same club of closure points as in §2 and require $\delta>\eta$.

At each remaining $\delta$ let $B_\delta$ consist of the selected good nodes of length $\delta$. The set of $t_*$ of length $\eta$ admitting an extension in $B_\delta$ is $W_\eta$-large by coherence. So is the set of $t_*$ admitting an extension to length $\alpha_\delta$ with **unboundedly many possibilities for the value at $\delta$**. To prove the latter, at each $s$ of length $\delta$ consider all $\xi$ for which $s^\frown\langle\xi\rangle$ extends to that length, counting the node itself when $\alpha_\delta=\delta+1$. This successor set is $\mu$-large for $W_\delta$-almost every $s$, by coherence from level $\alpha_\delta$ and the product law. Project such $s$ to level $\eta$.

As $r<a$, take one $t_*$ in all these $W_\eta$-large sets. Repeat the interval construction of §2. At each index the first projection ensures that every enumeration beginning with $t_*$ has the correct test evaluations on $y_\delta$. The second projection ensures room to copy the later block. They need not use the same extension of $t_*$. This proves the stronger assertion.

## 5. What the copied intervals guarantee

In both proofs one can prescribe arbitrary block ends $b_\delta\in(\delta,r)$ in advance, replacing $\alpha_\delta$ by $\max(\alpha_\delta,b_\delta)$ before taking the club of closure points. Likewise $\eta$ can be required to exceed any prescribed bound below $r$. The resulting enumeration gives exact comparison simultaneously on
$$
 \bigcup_{\delta\in H}\mathcal P_q\bigl(\eta\cup[\delta,b_\delta)\bigr)
$$
for some $H\in D$. However this entire union is weakly nonstationary. Choose two indices $\delta_0<\delta_1$ in $H$. No member of the union contains both, since the intervals are disjoint and above $\eta$. A single test outputting $\delta_0$ on the empty argument and $\delta_1$ on $\{\delta_0\}$ excludes the union. There can be further agreements outside the copied intervals. The proofs give no control of them.
