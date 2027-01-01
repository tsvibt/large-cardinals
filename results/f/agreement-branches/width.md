> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/width.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Width of a prescription when the map can vary

Use a predicting critical point and the refined lower sequence of [adaptive](../agreement/adaptive.md). The following strengthens the number of tests per point there in terms of three cardinal characteristics. It leaves the fixed-map question open.

Let $\mathfrak d_r$ be the minimum size of an eventually dominating family in $r^r$. Let $\operatorname{cov}(\mathcal M_r)$ denote the minimum size of a family of dense open subsets of $r^r$ with empty intersection, in the topology of initial segments of length $<r$. Both cardinals are strictly above $r$ by diagonalization and recursion respectively. No improvement over width $r$ is asserted to be strict in the intended universe.

The conclusion of adaptive §1 holds in any of the following cases.

* Fewer than $\mathfrak d_r$ fixed tests per point.
* Fewer than $\operatorname{cov}(\mathcal M_r)$ rules per point satisfying adaptive (1), with support bounded below $\lambda_x$ separately at each argument.
* Fewer than $\min(\mathfrak p_r,\operatorname{cov}(\mathcal M_r))$ rules per point with the more general filter supports of adaptive §4.

As there, a single map is chosen after the prescription, the set of successful points meets every old family in the statement, and the witnesses for each test are cofinal under inclusion. No requirement of a uniform bound on the widths below the indicated cardinal is needed. The third case uses the pseudointersection number defined below. In each case add a constant test if the prescription is empty to guarantee cofinality.

## 1. Several witnesses with the same marker

Start with the same counterexample as in adaptive §2 in case of failure, and use the same recursion through old families. In the success case simply use the full default. We can relax the requirement on the added positives $z$. Each still has a marker $m\in z$. We now require that for each single marker $m$ the union of all positives assigned to $m$ has size $<r$. Indeed, on any tested $u$ of order type $r$, prescribe at $\{m\}$ a value in $u$ outside that union when $m\in u$. This excludes all added positives contained in $u$. The argument combining this with an exclusion of the original family is unchanged.

At the chosen point $x$, take a tail of fresh positions $\alpha<r$ in the enumeration $e_x$ above every previously used ordinal. For each fixed test $d$ and $v\in\mathcal P_{q_x}(r)$ let $f_{d,v}(\alpha)<r$ be a strict upper bound for a chosen
$$
      y\in C_{q_x}\text{ closed under }d,\qquad v\cup\{\alpha\}\subseteq y .
$$
Such a witness exists by the full measure condition. There are fewer than $\mathfrak d_r$ such functions since $r$ is inaccessible. Choose $g:r\to r$ not eventually dominated by any of them. For each pair take a fresh-tail position $\alpha$ with $g(\alpha)> f_{d,v}(\alpha)$ and add the corresponding $e_x\,''y$, assigning it to the marker $e_x(\alpha)$. Multiple assignments to one positive can be reduced to one. For each marker its assigned union is contained in $e_x\,''g(\alpha)$, of size $<r$. All the positives at this point together still number at most $r$, regardless of the width. Continue with markers above this point at later stages. Prediction applies to the final union.

The threshold is exact for this way of producing a new family of witnesses at a point. There is a pointwise dominating family of $\mathfrak d_r$ functions, obtained by modifying an eventually dominating family on arbitrary bounded initial segments. Here $r^{<r}=r$. Turn each function $f$ into a test with $d(\{\alpha\})=f(\alpha)$. If every witness is assigned a marker in itself with bounded union per marker, let $g(\alpha)$ strictly bound the union for marker $\alpha$ in enumeration coordinates. A pointwise dominator of $g$ excludes all these witnesses. This observation does not exclude success using the original counterexample or another construction.

## 2. Adaptive rules

At one chosen point consider histories of length $<r$ of positive additions. At each step choose $y\in C_{q_x}$ and $\alpha\in y$ above the current bound, and choose a new bound $\rho<r$ strictly above the whole of $y$ and the preceding bound. Add $e_x\,''y$ using its position $\alpha$ for the marker. At a limit take the supremum of the bounds. A step is allowed even if the positive is already present. The first bound puts all markers above earlier points. The tree of histories is closed under unions of increasing chains of length $<r$ by regularity. Each history admits between one and $r$ next choices. Fix a surjection from $r$ onto those choices at each history. This lets each member of $r^r$ specify a run, where every possible next move remains available after every prefix.

For each pair of a rule $D$ and $v\in\mathcal P_{q_x}(r)$ require a step witnessing it permanently. At the current upper family $B$, call a step successful if $v\subseteq y$, $y$ is closed under $D(B)$, and for each finite $t\subseteq y$ there is a support bound $\beta_t$ as in adaptive (1) with some $\xi\in y$ satisfying $e_x(\xi)>\beta_t$. This is a condition on a prefix, and is dense. Indeed choose bounds for all finite arguments, choose $b(t)<r$ with $e_x(b(t))>\beta_t$, and require closure under both $b$ and $D(B)$, also including $v$ and a fresh marker position. The full measure hypothesis supplies $y$. All future additions contain an ordinal above the relevant bounds, as does this addition itself, so the successful step witnesses the requirement for the final family.

The dense opens so obtained are fewer than $\operatorname{cov}(\mathcal M_r)$. Use a run in their intersection and proceed to the next chosen point. The markers are distinct in this version. The verification of nonreflection and of prediction is unchanged.

## 3. Filter supports

Use $\mathfrak p_r$ for the least size of a family of subsets of $r$ such that every intersection of fewer than $r$ members has size $r$ but there is no unbounded $S\subseteq r$ almost included in every member, where almost means modulo bounded sets. The diagonal recursion choosing successively from initial intersections gives $\mathfrak p_r>r$. For existence use a nonprincipal $r$-complete ultrafilter on $r$. Any unbounded candidate $S$ splits into two unbounded pieces and the ultrafilter contains the complement of at least one piece.

Before choosing a run at $x$, consider **all** histories in §2, without any restriction to a particular set of markers. There are only $r$ histories. For each history, rule, and finite argument choose a support $H_t$ as in adaptive §4 at its current family $B$. Collect
$$
      A_t=\{\alpha<r:e_x(\alpha)\notin H_t\}
$$
for all these choices. There are fewer than $\mathfrak p_r$ sets and every intersection of fewer than $r$ of them has size $r$, by the common filter requirement. Choose an unbounded $S$ almost included in each. Restrict the moves of §2 to markers at positions in $S$. These histories are among the ones already treated. At a successful step require that for each finite $t\subseteq y$ there be a position $\xi\in y\cap A_t$, and also $S\setminus\rho\subseteq A_t$ for the new bound $\rho$. This replaces the support check in §2. To prove density take $b(t)\in A_t$ and choose the witness as before with its marker in $S$. After $y$ is chosen, raise $\rho$ past the exceptional initial segments for its fewer than $r$ finite arguments. The step and all further additions at this point avoid membership in the protected $\mathcal P_r(H_t)$.

In moving to later points keep the markers above all supports used at earlier points. This is possible even counting all candidate histories and all rules, since $\operatorname{cov}(\mathcal M_r)\le 2^r<a$, each support is bounded in $a$, and $a$ is regular. Thus the argument also preserves answers through the full recursion.
