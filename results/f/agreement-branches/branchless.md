> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/branchless.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 8 links remapped. Not peer reviewed.

# Branchless subtrees inside the exact agreement trees

Use [fixed §1](../agreement/fixed.md). Retain the **original** map $j_0:X\to Y$, its open restriction $h_0$, the measure $\nu$ on $r$ derived from $h_0$, the lower sequence $\vec C$, its fixed upper value $C=h_0(\vec C)(r)$, and the specified old large set $A$. The set $A$ may already have been shrunk by the coding set $E$ and by the old large set of ordinal ranges of elementary maps $V_r\to V_a$ with the critical data specified there. Write $T(q)$ for the original tree with this fixed choice. Fix a normal measure $\mu$ on $a$.

**Theorem.** For $\nu$-almost every $q$, there is a **branchless** downward closed subtree $R\subseteq T(q)$ with all the measure conclusions of [fixed §1](../agreement/fixed.md). For every $\eta<r$ there are coherent $a$-complete ultrafilters on the levels of $R$, principal at level $\eta$, whose successor transitions are products with $\mu$ on a set large for a normal measure on $r$. They can be supported on a subtree in which every node extends to every higher level and every node at the distinguished levels splits on a member of $\mu$. The proof in §§1–4 allows the supporting subtree and measures to depend on $\eta$. Section 5 obtains one common subtree and one common set of splitting levels, with a system principal at any prescribed node of that subtree.

This shows that even **inside** the original trees the indicated systems do not force a branch through their supporting trees. We impose extra conditions to define $R$. The proof does not show that $T(q)$ itself is branchless. For example the lower and upper predicates can both be full on the relevant domains. Then the full tree has branches whenever it is nonempty, by its first defining condition.

## 1. Minimize while retaining extension witnesses

Write $\sigma_0=\sup h_0\,''a$. By the original factorization, $h_0$ is cofinal elementary from $V_a$ to $V_{\sigma_0}$. Consider cofinal elementary maps
$$
             h:V_a\longrightarrow V_\sigma,\qquad
             \operatorname{crit}(h)=r,\qquad h(r)=a.
$$
For each such map put
$$
 A^h=\bigcup_{\beta<a}h(A\cap V_\beta),\qquad p^h_\gamma=h\restriction\gamma\quad(\gamma<a).
$$
Here $A\subseteq V_a$ because each range in $A$ is bounded in $a$. The images of the restrictions agree on overlaps, so $A^h\cap V_{h(\beta)}=h(A\cap V_\beta)$.

Minimize $\sigma$ subject to the following conditions in addition to the displayed critical data.

1. $h(\vec C)(r)=C$, and for every $Z\subseteq r$ we have $r\in h(Z)$ iff $Z\in\nu$.
2. For every $\gamma<a$ there is an $x\in A^h$ of order type $a$ with $x\cap a=r$ and $e_x\restriction\gamma=p^h_\gamma$, where $e_x$ is its increasing enumeration. In particular $x$ is bounded in $\sigma$, since $A^h\subseteq V_\sigma$.

The original $h_0$ qualifies. Indeed $A^{h_0}=i_0(A)$ for its original factor $i_0$, by the same computation on restrictions and cofinality. The first-line calculation of [fixed §2](../agreement/fixed.md) gives the required individual witnesses in the original factor model. This is the only place we need the original lift to the closed models. Minimizing without the second condition would give no such guarantee.

Fix a minimizer $h$. The cofinal map factorization of [rank §1](../bounded-reflection/rank.md) gives $i:V\to M$ with $i|V_a=h$, $i(a)=\sigma$, $V_\sigma\subseteq M$, and $i(A)=A^h$ by restrictions. In particular $M$ regards $\sigma$ as supercompact by elementarity. The new $h$ need not have a lift of the original kind.

Choose $f:a\to a$ so that for every $\gamma<a$ one witness to condition 2 is a subset of $h(f(\gamma))$. This is possible by cofinality. The function $f$ is in $V_\sigma$. Even though $h$ itself need not be in $M$, all individual witnesses and $p_\gamma=p^h_\gamma$ are in $V_\sigma$. Their ordinal and enumeration properties are absolute to $M$.

## 2. The extra tree conditions

Choose a bijection $d:a\to V_a$ and put $v=i(d):\sigma\to V_\sigma$. Both are in $M$. We have $v(h(\xi))=h(d(\xi))$ for $\xi<a$.

In $M$ start with $i(T)(r)$, where $T$ denotes the original indexed family. Each $p_\gamma$ lies on its level $\gamma$. For the first condition of the tree use condition 2 above. For the second use $i(\vec C)(r)=C$ from condition 1 and $i(y)=p_\gamma\,''y$ for $y\in\mathcal P_r(\gamma)$. Thus the comparison against $i(C)$ holds in both directions.

For a node $s$ of length $\alpha<a$ define
$$
             k_s(d(\xi))=v(s(\xi))\qquad(\xi<\alpha).
$$
Keep the node just when the following tests hold.

* $k_s$ preserves truth between $V_a$ and $V_\sigma$ on all finite tuples from its domain. For each $\beta<\alpha$ also in its domain require $k_s(\beta)=s(\beta)$. Require $s$ to fix each ordinal below $r$ in its domain and to take $r$ to $a$ if $r<\alpha$.
* For $\vec C$ in the domain require $k_s(\vec C)(r)=C$. For each $Z\subseteq r$ in the domain require $r\in k_s(Z)$ iff $Z\in\nu$.
* Whenever $\beta<\alpha$ and $A\cap V_\beta$ is in the domain require
$$
                k_s(A\cap V_\beta)=i(A)\cap V_{s(\beta)}.
$$
* For every $\gamma<\alpha$ with $f(\gamma)<\alpha$, require an $x\in i(A)$ of order type $a$ with $x\cap a=r$, $e_x\restriction\gamma=s\restriction\gamma$ and $x\subseteq s(f(\gamma))$.

All parameters belong to $M$ and these requirements are hereditary to initial segments. Call the resulting tree $Q$. It retains every $p_\gamma$, since $k_{p_\gamma}$ is the corresponding restriction of $h$. The extra function $f$ ensures that prefix witnesses can be taken below the supremum of a prospective branch.

## 3. Why no branch exists in the factor model

Suppose $s:a\to\sigma$ were a branch in $M$. Then $\lambda=\sup s\,''a<\sigma$ by regularity there. Work externally with this same branch. The union $k$ of its partial maps is elementary $V_a\to V_\sigma$ with ordinal action $s$. By the first test $k$ has critical point $r$ with $k(r)=a$.

In fact $V_\lambda\prec V_\sigma$. For any existential formula and $\beta<a$, Collection in $V_a$ gives $\theta<a$ bounding witness ranks for all true instances on parameters from $V_\beta$. Transfer by $k$ and use that the $V_{k(\beta)}$ exhaust $V_\lambda$. This is the Tarski–Vaught criterion. The range of $k$ lies in $V_\lambda$ by the same exhaustion, so $k:V_a\to V_\lambda$ is cofinal elementary.

The second test preserves condition 1 of the minimization. The third yields
$$
                A^k=\bigcup_{\beta<a}k(A\cap V_\beta)
                     =i(A)\cap V_\lambda .
$$
For each $\gamma<a$ the last test eventually applies, yielding a witness contained in $s(f(\gamma))<\lambda$. It belongs to $V_\lambda$ since $\lambda$ is a limit ordinal, hence to $A^k$. This gives condition 2, contradicting minimality. Consequently $M$ sees $Q$ as branchless.

## 4. Transfer the measures

For each $\eta'<a$, in $M$ restrict $Q$ to nodes comparable with $p_{\eta'}$. All external prefixes remain. Apply [trees §§2–3 and 5](../agreement/trees.md) to that starting tree, using the inaccessibles above $\eta'$ for the initial set of splitting levels. The diagonal bound uses the new factor and $i(\mu)$. Its proof only requires the cofinal map factorization. Pruning and averaging require the presence of every external prefix individually and supercompactness of $\sigma$ in $M$, as verified above. They give coherent $\sigma$-complete measures, principal at $\eta'$, with products by $i(\mu)$ on levels large for $\mu$, supported on the required subtree. They also define measures on $Q$ itself by inclusion.

Thus in $M$ at index $r$ there exists a single branchless subtree of $i(T)(r)$ admitting the indicated systems for every $\eta'<a$. The assertion quantifies existentially over the subtree, so the additional parameters defining $Q$ need not be in the range of $i$. By elementarity and the preservation of $\nu$ in condition 1, the claimed result holds for $\nu$-almost all $q$ in the original family. No change to the prescribed upper comparison set or to the original measure on indices is needed.

## 5. One set of splitting levels and principal systems at every node

The conclusion can be strengthened. There are **one** nonempty branchless subtree $R$, **one** normal measure $D$ on $r$ and **one** set $L\in D$ of inaccessibles such that for **each** node $s\in R$ there is a coherent system supported on $R$, principal at $s$ at its level, with product transitions by $\mu$ at every $\delta\in L$ at or above that level. Consequently every node extends to every higher level, and every node at a distinguished level has a $\mu$-large set of immediate successors. Indeed a higher measure projects to the principal one, and for the splitting assertion use the product immediately after the principal level.

Here are details replacing the pruning in §4. Work first in $M$ and write $m=i(\mu)$. For a downward closed tree $P\subseteq Q$, $s\in P$ of length $\eta$, and $K$ a subset of the inaccessibles below $a$, ask for the corresponding coherent $\sigma$-complete system on $P$, principal at $s$, with products by $m$ on $K\setminus\eta$.

**Failure certificate.** If the system does not exist, there is a list of fewer than $\sigma$ tagged subsets of levels of $P$ and fewer than $\sigma$ assignments $F$ as in [trees §2](../agreement/trees.md) for which the following is impossible. Decide the listed subsets positively or negatively so that for every $\gamma\in[\eta,a)$ there is a node $t\in P_\gamma$ extending $s$ satisfying both requirements.

* Its restrictions at every listed level $\le\gamma$ realize all corresponding decisions.
* For each listed assignment and $\delta\in K\cap[\eta,\gamma)$, one has $t(\delta)\in F(t\restriction\delta)$.

Indeed if every small list admits such decisions, average them over a fine $\sigma$-complete ultrafilter on the $\mathcal P_\sigma$ of the set of all tests. Exactly as in [trees §5](../agreement/trees.md), any failure of completeness or coherence contradicts realization at a single later level. The principal decision is forced by extending $s$. Each assignment test holds almost everywhere at every required successor level since we can impose both the assignment and the tagged subset encoding its success. Choosing fibers or their complements gives the product law. Here the splitting set is fixed in advance.

For every candidate $K$ prune $Q$ by retaining at each successor stage just those nodes for which **every** prefix, including the node itself, has the specified system in the previous tree, with the principal level taken at that prefix. Intersect at limits and continue to stabilization. For each removed node $s$ whose own system failed at the step of its removal choose one failure certificate for that step. No certificate is needed if removal was due only to a proper prefix.

For each increasing sequence $t$ of length $<a$ in $\sigma$, intersect the sets $F(t)$ for all assignments in all the selected certificates at prefixes of $t$, over **all** candidates $K$. The resulting assignment $F_*$ takes values in $m$ because in $M$ there are at most $2^a<\sigma$ candidates, fewer than $a$ prefixes and fewer than $\sigma$ assignments per certificate. Use $\sigma$ for an empty intersection. Return to the ambient universe and take
$$
             K=\{\delta<a:\delta\text{ inaccessible and }
                              h(\delta)\in F_*(p_\delta)\}.
$$
The diagonal bound of [trees §2](../agreement/trees.md) gives $K\in\mu$, and $K\in M$ by rank.

No external prefix disappears for this candidate. Otherwise at the first such step take a shortest disappearing prefix $p_\eta$. Its own system failed in the preceding tree. Decide the tagged subsets of its certificate along the external prefixes. The decisions belong to $M$ because they can be coded using an enumeration in $M$ as a subset of an ordinal below $\sigma$. At each $\gamma\ge\eta$ the individual $p_\gamma$ still belonged to the preceding tree and realizes the decisions there. All assignment tests hold since for $\delta\ge\eta$ the prefix $p_\eta$ was included when defining $F_*(p_\delta)$. This contradicts the selected certificate in $M$.

The stabilized tree for this $K$ in $M$ is therefore nonempty and remains branchless there. At every node it has the required system with the same $K$ and level measure $\mu$. Transfer as in §4. This strengthening also applies to the measure construction on a tree with the external prefixes when no branchlessness argument is made.
