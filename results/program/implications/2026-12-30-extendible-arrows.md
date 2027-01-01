> **Provenance.** Imported 2026-12-31. Source: local working notes of the Codex sessions, file notes/2026-12-30-extendible-arrows.md. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What one extendible gives in V

**One extendible implies a proper class of Woodin cardinals in V.** The same argument gives a proper class of superstrong cardinals. The atlas drew just the much weaker consequence about inaccessibles.

## Why the witnesses escape every bound

Fix an extendible $\kappa$. A useful general observation is that if $\kappa$ has a property witnessed in a bounded stretch of the cumulative hierarchy, one can often move the witness as well as the cardinal.

For Woodinness, choose any bound $\beta$. Take a limit $\lambda$ above both $\beta$ and $\kappa+\omega$, and use extendibility to obtain

$$
j: V_\lambda \longrightarrow V_\theta, \qquad
\operatorname{crit}(j)=\kappa, \qquad j(\kappa)>\lambda.
$$

The cardinal $\kappa$ is supercompact and hence Woodin. Use the local extender test for Woodinness. For each $A\subseteq V_\kappa$, some $\alpha<\kappa$ is strong for $A$ up to every height below $\kappa$. The short extenders for the individual heights can be taken in $V_\kappa$. The predicates, extenders, and tests of their well-foundedness are available in $V_\lambda$. Thus $V_\lambda$ sees that $\kappa$ is Woodin.

By elementarity $V_\theta$ sees that $j(\kappa)$ is Woodin. It contains the same full stretch of ranks above $j(\kappa)$, so the local test gives Woodinness in $V$ as well. We now have a Woodin above $\beta$.

## An even stronger instance with a concrete witness

Fix **one** elementary embedding
$$
e:V_{\kappa+1}\longrightarrow V_\eta
$$
with critical point $\kappa$ and $e(\kappa)>\kappa+1$. Extendibility supplies it. Now choose $\lambda$ in the previous argument large enough to contain $e$, its domain and codomain, and their satisfaction relations. Then
$$
j(e):V_{j(\kappa)+1}\longrightarrow V_{j(\eta)}
$$
witnesses that $j(\kappa)$ is $(j(\kappa)+1)$-extendible **in V**. Both ranks are actual ranks and elementarity between these set structures is absolute. This local degree of extendibility already implies superstrongness by the derived extender argument. See [Bagaria, §2, end of the proof of Proposition 2.4](https://arxiv.org/pdf/1908.09664#page=5), citing Kanamori 26.11(a).

The same reasoning does **not** certify that $j(\kappa)$ is fully supercompact in $V$. Full supercompactness asks for witnesses at every height, including those beyond $\theta$.

## Which arrows compose?

- If $A$ implies arbitrarily large $B$ in $V$, and every $B$ is a $C$ at the same cardinal, then $A$ implies arbitrarily large $C$ in $V$. An implication yielding just one smaller $C$ need not suffice.
- If $A$ gives arbitrarily large $B$ in $V$ and each $B$ has $C$'s unbounded below it that remain $C$'s in $V$, the conclusion still holds. For any bound, first choose a $B$ above it, then a $C$ between them.
- If the first step only gives unboundedly many $B$ inside one $V_\kappa$, the argument stops at $\kappa$. For instance, the strong cardinals supplied internally by one Woodin $\delta$ are strong in $V_\delta$. Neither unboundedness in $V$ nor strength for all heights of $V$ follows from that comparison.

In particular the Woodins above give unboundedly many measurables in $V$, since each Woodin is a limit of measurables and measures below it are absolute here. A normal measure yields stationary homogeneous sets for every fixed finite arity. This supplies the atlas's stationary partition scheme $T_p$, whose pair case gives class-many ineffables.

The map uses an explicit list in `static/relations.js`. Folding suppresses edges with hidden endpoints, and the rail keeps only the shortest displayed direct arrow per source. It computes neither transitive closure nor a transitive reduction. The vertical ordering alone licenses no inference.
