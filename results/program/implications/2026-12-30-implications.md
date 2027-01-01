> **Provenance.** Imported 2026-12-31. Source: local working notes of the Codex sessions, file notes/2026-12-30-implications.md. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What follows from what in the large cardinal atlas

30 December 2026 · ZFC unless the row specifies a different background theory

A useful distinction is whether a proof **keeps the cardinal, finds another cardinal, or changes the universe**. For example, a Ramsey cardinal need not be ineffable. There are nevertheless ineffables unbounded below it. Thus a proper class of Ramsey cardinals suffices for a proper class of ineffables.

## Selected calculations

| Hypothesis | Consequence | Scope |
|---|---|---|
| One $C^{(n)}$-extendible, fixed $n\ge 2$ | Supercompacts | Proper class in $V$ |
| One extendible $\kappa$ | Supercompacts | Unbounded below $\kappa$ in both $V$ and $V_\kappa$ |
| One extendible | Superstrongs, Shelahs, Woodins, measurables and ineffables | Proper classes in $V$ |
| One Woodin $\delta$ | Strong cardinals | Proper class inside $V_\delta$ |
| One Woodin $\delta$ | Cardinals $\alpha$ with $o(\alpha)\ge\alpha^+$ | Unbounded below $\delta$, also in $V$ |
| One Ramsey $\kappa$ | Almost ineffable | At $\kappa$ |
| One Ramsey $\kappa$ | Ineffables | Unbounded below $\kappa$ |
| One subtle $\delta$ | Strongly uplifting cardinals | Stationarily many inside $V_\delta$ |
| Stationary partitions $T_p$ | $n$-ineffables | Proper class in $V$ for each fixed standard $n\ge 2$ |

### Two ways to move beyond an extendible

An extendible $\kappa$ is $\Sigma_3$-correct. For every $\alpha<\kappa$, the assertion that some supercompact lies above $\alpha$ holds in $V$ with witness $\kappa$. Supercompactness is $\Pi_2$, so reflect this $\Sigma_3$ assertion into $V_\kappa$. Correctness also transfers supercompactness of each reflected witness back to $V$. This gives witnesses **below** $\kappa$. To obtain a proper class of supercompacts by the same reasoning would require transferring an entire $\Pi_4$ assertion. A $C^{(2)}$-extendible gives precisely the needed correctness. See [Bagaria, Propositions 3.3–4](https://arxiv.org/pdf/1908.09664#page=6) and [Tsaprounis, p. 4](https://myria.math.aegean.gr/~ktsap/cnext.pdf#page=4).

For superstrongness, one extendible already suffices for a proper class. Take a fixed elementary map witnessing $(\kappa+1)$-extendibility. Move this set by an extendibility map on a sufficiently high rank, sending $\kappa$ above the desired bound. The moved map still relates actual ranks, so it witnesses the corresponding local degree of extendibility in $V$. This suffices for superstrongness by the extender argument cited at the end of [Bagaria, Proposition 2.4](https://arxiv.org/pdf/1908.09664#page=5). See also the [longer argument](2026-12-30-extendible-arrows.md).

Every superstrong is Shelah. Every Shelah is both measurable and Woodin, with Woodins unbounded below it. See [Martin, Theorems 6.2.7–9](https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=342). Consequently the original extendible implies $T_p$. Above each bound choose a measurable, then use finite induction on arity and diagonal intersections in a normal measure to produce a measure-one homogeneous set. The set is stationary.

### When an internal argument has an external consequence

Fix a Woodin $\delta$. In $V_\delta$ there are arbitrarily large strong cardinals. In obtaining the witnesses from the Woodin predicate test, code the desired ordinal bound as a singleton. A critical point at or below the bound would move that ordinal too far for predicate agreement.

For such a witness $\alpha$, just the $(\alpha+2)$-strength inside $V_\delta$ gives $o(\alpha)\ge\alpha^+$ there by [Proposition 3.2 on Mitchell order](https://arxiv.org/pdf/1808.06390#page=10). The normal measures, functions representing predecessors in the normal ultrapowers, and the relevant order computations are present below the inaccessible cut. Thus the Mitchell-order conclusion holds in $V$ at these same witnesses. Global strength would require embeddings for heights above $\delta$ as well.

This explains why a proper class of Woodins gives a proper class of such high-order measurables. First finish the local argument separately at each Woodin. Only then pass to the unbounded class of Woodins.

### The partition and reflection steps

- [Gitman, Theorems 1.7, 3.3 and 3.7](https://arxiv.org/pdf/0801.4723#page=9) distinguishes the same-cardinal almost ineffability result from the limit of ineffables result. The least Ramsey cannot itself be ineffable.
- [Baumgartner’s theorems as stated by Friedman, 2.1–2.3 and 2.6](https://arxiv.org/pdf/math/9811187#page=15) give the interleaving of the finite list tests and identify the stationary $(n+1)$-tuple test with $n$-ineffability. Apply $T_p$ separately for each standard arity. The witnesses can change. For subtlety versus weak compactness see [Friedman, Subtle cardinals and linear orderings, p. 14](https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/subtlecardinals-1tod0i8.pdf#page=14).
- [Hamkins and Johnstone, Theorems 6–7](https://arxiv.org/pdf/1403.2788#page=10) give strongly uplifting cardinals inside the subtle rank and strong unfoldability at each such cardinal there. The former uses arbitrarily high extensions **in that rank**.
- For the atlas’s diagonal Mahlo assertion, a weakly compact $\kappa$ satisfies $D(\kappa,\kappa)$. Induct through $\beta<\kappa$. Once $D(\kappa,\beta)$ holds, reflect it together with an arbitrary club predicate and a lower bound to find the required smaller $\gamma$ with $D(\gamma,\beta)$. At the top the club test is universal second-order. The earlier stages at smaller cardinals are first-order over $V_\kappa$ by set recursion. Reflect the whole diagonal test the same way to obtain stationarily many diagonal witnesses below $\kappa$. Hence a proper class of weakly compacts suffices for the atlas’s diagonal assertion. This compares the set theories and adds no new Lean theorem about F.

## Scope of the computation

The atlas starts from 177 typed premises, including project comparisons and elementary consequences of definitions. It records 3,836 results for 2,993 ordered pairs. Multiple conclusions can have different scopes for the same pair. The map is a selection. Use **Implications → From** or **To** to see the full computed list. Select a result for the chain and its references.

The calculation checks the composition rules, given the input claims. It does not formally verify the papers. A missing path can reflect a missing premise or an inference outside the rules. In particular the absence of a path is no separation theorem.
