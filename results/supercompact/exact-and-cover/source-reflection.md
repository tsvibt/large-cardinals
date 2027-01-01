> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/source-reflection.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# An alternative upper bound for common-source copies

For the much lower upper bound now available, see [the virtual copy construction](source-exact.md). This note records the independent argument through actual elementary embeddings and an obstruction to lowering that particular hypothesis.

For the finite definitions and the final extraction use [Every subset is a copy](common-source.md). The proof here concerns **Exact**, hence also **Cover**. It is a sufficient condition. It still entails many supercompacts in an inner rank and does not establish a matching lower bound.

## Localizing the hypothesis

For an inaccessible $\lambda$, put
$$
 S_\lambda=\{\alpha<\lambda:\alpha\text{ is }{<}\lambda\text{-supercompact}\}.
$$
For a positive integer $n$ let $P_n(\lambda)$ mean that every coloring $f$ of increasing $n$-tuples from $S_\lambda$ by $n$-tuples of ordinals below their first entry has a homogeneous set of size $2n$ in $S_\lambda$. We may include the requirement that $S_\lambda$ be unbounded for convenience.

**Sufficient hypothesis.** For every $n\ge1$ there exists an inaccessible $\lambda$ with $P_n(\lambda)$. The cardinals $\lambda$ may vary. One may replace the finite homogeneous-set property above by $n$-ineffability relative to $S_\lambda$. To see this, code a finite tuple by an ordinal less than its cutoff on a club closed under finite-tuple coding, then apply the relative ineffability property to singleton sets of codes, restricting the homogeneous stationary set to that club. For the direct hypothesis, no stationarity stronger than the stated partition requirement is needed.

**Proof.** Work with fixed $n$ at such a $\lambda$. For every $U\in[S_\lambda]^n$ let $\kappa=\min U$. Choose $\theta<\lambda$ far enough above $\max U$ to contain the complete full board and its score computations, using every partial increasing downward map at each height and every word. For instance take the next cardinal above $\max U$ for the rank height. The relevant formulas use these data on ordinal prefixes and are absolute there. Choose a $\kappa$-supercompactness ultrapower $i:V\to M$ closed through at least $|V_\theta|$, with $i(\kappa)>\theta$, using a measure at a size still below $\lambda$.

In $M$ the restriction $i\upharpoonright V_\theta$ is present and is elementary from $V_\theta^M=V_\theta$ to $V_{i(\theta)}^M$. Its critical point is $\kappa$, its critical image is $i(\kappa)$, and the source tuple $U$ maps to $i(U)$. The source height $\theta$ is below $i(\kappa)$. By elementarity back to $V$, there is an elementary embedding from some $V_{\bar\theta}$, with $\bar\theta<\kappa$, into $V_\theta$ with critical image $\kappa$, carrying a tuple $C_U$ starting at its critical point onto $U$. Relativize the full-board calculation to the ranks, with sufficient room over both tuple maxima as in the original argument. The restricted action supplies the incoming copy on the entire source prefix. All its inverse prefixes are legal maps in the ambient full board.

The tuple $C_U$ lies below $\min U$. Apply $P_n(\lambda)$ to obtain $H$ of size $2n$ with one common source $C$. For the outgoing arrow, use a supercompactness measure at $h_n$ of sufficiently high degree below $\lambda$ for closure through the old segment, all selected maps and the score calculations. The image of $h_n$ exceeds $\max H$. This gives the outgoing copy and exact inverse prefixes. The construction now satisfies precisely the hypotheses of the finite extraction in [Every subset is a copy](common-source.md), including full agreement on the old prefix. That proof gives the required finite data.

## Why the reduction in hypothesis is strict

Suppose the original hypothesis holds at $\Lambda$, witnessed by a normal measure $D$ on $\Lambda$ concentrating on $S_\Lambda$. Then $V_\Lambda$ models **the full new hypothesis**.

To prove this, let $j:V\to M$ be the ultrapower by $D$. The model $M$ contains $V_\Lambda$ and calculates $S_\Lambda$ correctly since each of the degree tests below $\Lambda$ takes place in this rank. It also contains every subset of $\Lambda$ by $\Lambda$-sequence closure. In $V$, any tuple coloring as in $P_n(\Lambda)$ is homogeneous on a member of $D$ contained in $S_\Lambda$. For a fixed nonempty prefix, the last entry can be homogenized on a measure-one tail by completeness, since all colors lie below the first entry coordinatewise. Diagonally intersect the sets obtained for all prefixes, grouping by their maxima. Induct down to one variable, where normality handles the finitely many regressive coordinates. Thus for every such coloring in $M$ there is a homogeneous finite set, which also belongs to $M$. The unboundedness clause is absolute. Consequently $M$ satisfies $P_n(\Lambda)$ for all positive integers $n$ simultaneously, and $\Lambda$ is inaccessible there.

Since $\Lambda<j(\Lambda)$, elementarity yields in $V$ some inaccessible $\lambda<\Lambda$ satisfying all $P_n(\lambda)$ simultaneously. These assertions are absolute to $V_\Lambda$. Hence that transitive rank is a model of ZFC with the new hypothesis. This gives strictness in the usual consistency comparison assuming consistency of the original theory. It leaves a considerable gap above one supercompact.

## Eliminating the outgoing ultrapower

There is a further reduction to elementary embeddings with only finite ordinal parameters. It uses a pullback of the whole successful configuration.

For an increasing finite tuple $U$ of inaccessible cardinals with $\kappa=\min U$ and $\theta=(\max U)^+$, consider the following local requirement. For every $\xi<\kappa$ there are a regular uncountable $\bar\theta<\kappa$ and
$$
 i:H_{\bar\theta}\longrightarrow H_\theta
$$
elementary with $\xi<\operatorname{crit}(i)$, $i(\operatorname{crit}(i))=\kappa$ and $U\in\operatorname{ran}(i)$. Here $H_\rho$ is the set of all objects of hereditary size less than $\rho$. Only the indicated ordinal tuple has to be in the range. No predicate parameter is required.

**Further sufficient hypothesis.** For each $n$ there is a set $S$ of inaccessible cardinals having the finite partition property of $P_n$ (with $S$ in place of $S_\lambda$), and the local requirement for all tuples from $S$ of lengths $n$ and $n+1$. For the $n$-tuples it suffices to have one embedding each without the arbitrary lower bound on its critical point.

The preceding sufficient hypothesis implies this one. For a tuple as above, use a supercompactness embedding at $\kappa$ with closure above $|H_\theta|$ and image above $\theta$, still using a size below $\lambda$. Reflect its restriction to $H_\theta$ exactly as for the ranks above. The bound $\xi$ is fixed by that embedding, so the reflected critical point can be required to exceed $\xi$.

**A coding detail.** At every infinite height $p$ admit all strictly increasing partial maps at or below the identity on $[0,p]$ of cardinality strictly less than $|p|$. At every finite height admit all maps of the specified kind. Take all words. On a segment ending at an inaccessible $b$ this gives a board of size at most $b$ since $b^{<b}=b$. It therefore belongs to $H_{b^+}$. The source heights through $\bar b=i^{-1}(b)$ see the same map families as the ambient universe. In fact $H_{\bar\theta}$ computes cardinalities of ordinals below its height correctly and contains every individual graph on $\bar b$. The full board through $\bar b$ belongs to $H_{\bar\theta}$ by elementarity. All scores transfer. Every required inverse through an image point $q$ has cardinality less than $\min U\le q$ since the whole source lies below $\min U$. It is therefore legal even in this restricted board. Alternatively one may use arbitrary infinite cardinal marks and the full unrestricted maps if one uses $\theta=(2^{\max U})^+$ throughout.

**Proof by pullback.** Fix a test and $n$. For each $U\in[S]^n$ the preimage $C_U$ is below $\min U$ and starts at the critical point. Restricting the chosen embedding gives the desired incoming copy on the corresponding board, preserving the graph law and scores on every old word. Color by $C_U$ and choose $H=\{h_1<\cdots<h_{2n}\}$ with a common source. All these copies coexist because the boards agree on prefixes. In the board through $h_{2n}$ we have the statement that some $C<H$ works with exact incoming maps for every $U\in[H]^n$. It holds inside $H_\theta$ at the height stipulated for $\max H$. All required witnesses, including their actions on letters, belong to this $H_\theta$.

Now apply the local requirement to the suffix $(h_n,\ldots,h_{2n})$ of length $n+1$. Take its embedding $i$ with critical point greater than $h_{n-1}$ if $n>1$. Every earlier mark is fixed, so $H$ itself is in the range. By elementarity its preimage $\bar H$ admits a common source $\bar C$ and all incoming copies inside $H_{\bar\theta}$. They are genuine copies in the ambient board by the coding observation. We have
$$
 \bar h_n=\operatorname{crit}(i),
 \qquad \max\bar H<\bar\theta<h_n.
$$
Use $\bar C,\bar H$ as the new source and middle marks and put $Q=\{h_n,\ldots,h_{2n-1}\}$. The embedding $i$ itself supplies the outgoing copy, with its exact inverse legal in the ambient board. No upward embedding with closure over the original board was required in this part of the proof. The same finite extraction applies because the infinite data meet the same copying and return requirements, and restricting a legal graph to a finite chain is always allowed by the finite problem.

This local formulation uses no claim of a strict consistency separation from $P_n$. It isolates the parameter and closure requirements. The strict comparison with the original normal-measure hypothesis follows already from the preceding section.

## An obstruction to further lowering this particular method

For two marks $\kappa<b$, consider the above elementary embedding $i:H_{\bar\theta}\to H_{b^+}$ with critical point $\mu$, critical image $\kappa$, $b$ in the range, and $\bar\theta<\kappa$. Write $\bar b=i^{-1}(b)$. Then $\mu<\bar b$ and $\bar b$ is inaccessible in the ambient universe. Indeed the source sees inaccessibility by elementarity and the hereditary-size structure is correct about cardinality, cofinality and all individual subsets below $\bar b$. For the strong-limit assertion one can use that for each smaller $\gamma$ the target has an enumeration of the power set of its image by an ordinal below $b$. This transfers back and enumerates every actual subset.

For every $\mu\le\eta<\bar b$, the whole of $\mathcal P(P_\mu\eta)$ lies in $H_{\bar\theta}$, and $i\,''\eta$ is an element of $P_\kappa(i(\eta))$ in $H_{b^+}$. The derived measure
$$
 \{X\subseteq P_\mu\eta:i\,''\eta\in i(X)\}
$$
is normal, fine and $\mu$-complete by the seed argument. It belongs to $V_{\bar b}$. Thus $V_{\bar b}$ satisfies ZFC with a supercompact cardinal. A proof from one supercompact cannot establish even this two-mark elementary-embedding input, assuming consistency, by the second incompleteness theorem. This obstruction concerns the method. The finite statements themselves ask only for score-preserving maps and do not provide such elementary embeddings.
