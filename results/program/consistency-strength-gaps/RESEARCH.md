> **Provenance.** Imported 2026-12-31. Source: branch cardinals/consistency-strength-gaps, commit 5db1c2555030, path RESEARCH.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# What a gap in consistency strength proves

Throughout, “inaccessible” means strongly inaccessible. Use ordinary effectively axiomatized extensions of ZFC with standard proof predicates. Write $\mathrm{Con}(T)$ for the arithmetic sentence saying that no finite $T$-proof of a contradiction exists.

## Strictness

Consider a lower theory $L$ and an upper theory $U$. In the examples below the extra axioms of $L$ follow from $U$, and this proof translation is formalizable in ZFC. Thus

$$
\mathrm{ZFC}\vdash\mathrm{Con}(U)\rightarrow\mathrm{Con}(L).
$$

Suppose also that $U\vdash\mathrm{Con}(L)$. If ZFC proved the reverse implication, $U$ could apply it to obtain $\mathrm{Con}(U)$. Gödel's second incompleteness theorem rules that out if $U$ is consistent. In this sense $L<U$ in consistency strength. Even without the proof translation, consistency of $L$ alone shows that $L$ cannot prove the particular theorem $\mathrm{Con}(L)$ that $U$ proves.

The existence of a formal proof in $U$ can be checked independently of whether $U$ is consistent. The argument for strictness uses the consistency assumption. The argument gives no numerical distance and does not show that the two theories are adjacent.

## One inaccessible to two

Let $A_0$ be ZFC plus the existence of an inaccessible, and let $B$ be ZFC plus the existence of at least two. Set

$$
A_{n+1}=A_n+\mathrm{Con}(A_n),\qquad
A_\omega=\bigcup_{n<\omega}A_n.
$$

Inside $B$, choose inaccessibles $\kappa<\lambda$. The rank segment $V_\lambda$ is a transitive model of ZFC in which $\kappa$ is still inaccessible. It therefore models $A_0$.

If $V_\lambda$ models $A_n$, the ambient theory can infer $\mathrm{Con}(A_n)$ by soundness. The model and the surrounding universe have the same natural numbers and agree on this arithmetic sentence. Thus $V_\lambda$ also models $A_{n+1}$. Induction using satisfaction for a set-sized structure gives a model of every axiom of $A_\omega$. In particular, $B$ proves $\mathrm{Con}(A_\omega)$.

Consequently, assuming $B$ is consistent,

$$
A_0<A_1<A_2<\cdots<A_\omega<B.
$$

This supplies an explicit lower bound on the interval. It does not count all theories in it. The proof above covers the finite stages and their union.

## A chain of natural large cardinal axioms

Each row adds the stated assertion to ZFC. Read downwards in increasing consistency strength, assuming consistency of the Mahlo theory. Each row after the first gives a model of the preceding assertion. For the finite family, the same argument works at every successor.

| Added assertion | Why the preceding theory has a model |
| --- | --- |
| At least one inaccessible | For inaccessible $\kappa$, $V_\kappa$ models ZFC. |
| At least $n+1$ inaccessibles, for each fixed finite $n\geq 1$ | Cut at the last of $n+1$ increasing witnesses. The first $n$ remain inaccessible. |
| An infinite set of inaccessibles | For any fixed finite $n$, cut at the $(n+1)$st inaccessible. |
| An inaccessible above an infinite set of inaccessibles | Cut at that inaccessible. Regularity makes a countable sequence of smaller witnesses bounded below the cut, so such a sequence belongs to the model. |
| A proper class of inaccessibles | Choose an increasing sequence of length $\omega$, an inaccessible above its supremum, and a still larger inaccessible at which to cut. |
| An inaccessible $\kappa$ that is a limit of inaccessibles | In $V_\kappa$, every ordinal has a larger inaccessible below $\kappa$. This is the proper-class assertion inside the model. |
| A Mahlo cardinal $\mu$ | The inaccessibles below $\mu$ are stationary. Their limit points form a closed unbounded set, so some inaccessible $\kappa<\mu$ is a limit of inaccessibles. Then $V_\mu$ sees this witness. |

The proper-class assertion means that every ordinal has a larger inaccessible. It does not require any inaccessible to be a limit of smaller ones. The distinction is visible by cutting at the *first* inaccessible limit of inaccessibles. The resulting model contains unboundedly many inaccessibles and no inaccessible limit of them.

## Interpreting a chart

Three different claims can appear under the word “gap.” Strict order asks whether two consistency strengths differ. An intermediate hierarchy gives evidence about how much fits between them. A claim of adjacency excludes all intermediate strengths in a specified class and needs a separate proof. None of these comparisons alone defines ratios between distances on a chart.
