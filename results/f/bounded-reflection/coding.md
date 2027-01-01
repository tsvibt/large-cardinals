> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-bounded-reflection/coding.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A single club defeating all approximations from a fixed height

Use the notation of [lift](lift.md). In particular $r<a$ are inaccessible, $I$ consists of the subsets of $a$ of order type $r$, and $R_B$ is the set of $x\in I$ at which $B\subseteq\mathcal P_r(a)$ reflects weakly. Weak stationarity uses single-valued functions on finite subsets. This note concerns the bounded reflection question with no auxiliary parameters.

## 1. Coding a missing set by one closure condition

Fix the old transitive model $X$ of size $a$ containing $V_a$ and $a$. Choose in $X$ an injection
$$
                  c:{}^{<a}2\longrightarrow a .
$$
The domain is correct. For any external binary sequence $D$ of length $a$ put
$$
 d_D(\xi)=c(D\restriction\xi),\qquad
 B_D=\{y\in\mathcal P_r(a):d_D\,''y\subseteq y\}.
$$
This is a club for ordinary inclusion and closure under increasing unions of length $<r$. For unboundedness iterate the unary operation countably often. It belongs to every normal fine $r$-complete measure on $\mathcal P_r(a)$ by fineness and normality.

For every $B\subseteq\mathcal P_r(a)$ there is an exact identity
$$
           R_{B\cap B_D}=R_B\cap K_D,\qquad
           K_D=\{x\in I:d_D\,''x\subseteq x\}.                    \tag{1}
$$
For necessity, for each $\xi\in x$ use a test requiring $\xi$ in the closed witness $y\subseteq x$. Then $d_D(\xi)\in y$. For sufficiency use the test on $x$ together with the unary function $d_D|x$, combining finite tests as in [lift §2](lift.md). In particular $R_{B_D}=K_D$.

**Recovery lemma.** Suppose $Z$ is a transitive ZFC model containing $V_a,a,c$. If $Z$ contains any collection $\mathcal A\subseteq K_D$ with unbounded union in $a$, then $D\in Z$.

For each $\xi<a$, in $Z$ choose an $x_\xi\in\mathcal A$ containing some ordinal $\eta_\xi\ge\xi$. At level $\xi$ form the list
$$
 T_\xi=\{s\restriction\xi:s\in{}^{\eta_\xi}2,\ c(s)\in x_\xi\}.
$$
Every list has size at most $r$ and contains $D\restriction\xi$. The construction also works with any sets of size at most $r$ in place of the $x_\xi$ if one only requires $c(D\restriction\eta_\xi)\in x_\xi$. All the lists are in a single sequence in $Z$.

In $Z$ take the tree of strings belonging to their indicated lists whose every proper initial segment belongs to its own list. Prune to the nodes with extensions at arbitrarily high levels of the original tree. These tests use just the given tree and ordinals up to $a$, so the result is absolute. Each node remaining has a remaining extension at every higher level. Otherwise at one such level the bounds on the heights of extensions of at most $r$ nodes would have supremum below $a$. All prefixes of $D$ remain.

Some prefix of $D$ has no incompatible continuations above it in this pruned tree. Otherwise at each of $r^+$ steps choose a node diverging from $D$ above all previous lengths. This works since $r^+<a$ and $a$ is regular. The chosen nodes are pairwise incompatible. Extending them all to one common higher level contradicts its width bound. The isolating prefix belongs to $V_a$. In $Z$ take the union of the pruned nodes extending it to recover $D$. $\square$

## 2. Consequences across all generic changes

Take $D$ coding on $a$ a well-order of type $\theta=\operatorname{Ord}\cap X$, using a pairing map in $X$ (include this map among the fixed parameters). The code exists since $|X|=a$ and $a\in X$. No transitive ZFC model of height at most $\theta$ containing the parameters can contain $D$. It would recover the actual order type by transitive collapse. In particular **no set-forcing extension of $X$**, of any forcing size, can contain this code. We are considering models in the ambient universe, so all the simultaneous uses of $D$ and the cardinals refer to that universe.

It follows that no such model contains a family with unbounded union included in $R_{B_D}$. In fact it cannot even supply sets of size at most $r$ capturing $d_D(\xi)$ at all indices of an unbounded set in the model, by the list version of the proof. This answers a different question from whether a generic function eventually dominates an external one.

Now consider any lifted model $Z$ in this class, with any seed map of the kind used in [lift §1](lift.md) at $r,a$. If $C,Q\in Z$ satisfy the guarded approximation test [lift §2, (2)](lift.md) for $B_D$, then
$$
                     R_{C,Q}\subseteq R_{B_D}.
$$
But $R_{C,Q}\in Z$ and it has unbounded union, since it belongs to the fine old seed measure. This is impossible. The argument permits an arbitrary external choice of the error witness and a different model for each attempted approximation. It also excludes any method that would put an old family covering unboundedly many ordinals inside the reflecting points.

This applies to $B_0\cap B_D$ for **every** $B_0$ belonging to all the normal fine measures. If $B_0$ is a hypothetical nonreflecting set, the intersection retains that failure as well. In contrast with [lift §4](lift.md), the obstruction works across all generic changes at once, but here the permitted errors are the guarded ones. Weakly nonstationary errors without any guard would be easy for $B_D$ itself because it is a club.

## 3. The obstruction can occur even when reflection holds

For measurable $a$, $R_{B_D}$ contains points above any prescribed bound. Indeed [the elementary chain argument](../selector-lists/closure.md) produces an $x$ of order type $r$ closed under any given finitary function into $\mathcal P_r(a)$ by inclusion. Include the desired ordinal as a constant and the values of $d_D$ at singletons. We can impose another external finitary closure test at the same time. Thus $R_{B_D}$ is itself weakly stationary on $I$ even in this example.

In the notation of [diagonal §2](diagonal.md), $K_D$ also contains the diagonal of the old cones at $d_D(\xi)$, one for each $\xi<a$. So it belongs to the family generated by external diagonal intersections. This last observation is useful only if that family is proper. The old filter generated by ordinary supersets of seed decisions can never contain $K_D$ for this $D$, since each seed decision has union $a$.

The example separates finding a bounded reflecting point from finding a whole old large family of such points. It gives no negative conclusion about the huge lower bound.
