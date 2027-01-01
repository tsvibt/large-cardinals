> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 6 links remapped. Not peer reviewed.

# Full-Domain Triples and common decisions

29 December 2026 · [Previous lift results](../lift-barriers/README.md) · [Original inclusion](../bounded-reflection/agreement.md) · [Scope of the proposed interpretation of F](../normality/README.md)

**The main advance is a directedness theorem for the normal measure supplied by the coverings.** There is now a single increasing Mitchell chain of length $a^+$ below that measure, preserving all the old decisions at once. With one old list of decisions we can also construct old codes for chains indexed by any old well-order. The common predicate for a single open map, $W(r,a)$, and the huge lower bound remain open. These are paper arguments in ZFC from the embedding hypotheses, conditional for F on the proposed interpretation. There is no new Lean verification.

## Setting

Use an original covering $H:B_a\to B_b$ from [the setup](../rank-and-extensions/factor.md), with $a$ supercompact, $h=H|V_a$, $r=\operatorname{crit}(h)$ and $h(r)=a$. A predicate on $V_a$ is old when it belongs to $B_a$. The family has size $a$ and is closed under short tagged sequences and the designated higher definability. When using the distinguished measure $\lambda$ we also assume $P_*(a,b')$ for unboundedly many $b'$. The particular $H$ may remain fixed throughout.

Write $W(r,a)$ for weak reflection of every weakly stationary family on $\mathcal P_r(a)$ to some subset of $a$ of order type $r$. Any old counterexample would move to a counterexample reflecting on $h\,''a$, an impossibility. The old list $A_y$ from [Decisions](../lift-barriers/decisions.md) gives
$$
                  B_\nu=\{y\in\mathcal P_r(a):A_y\in\nu\}.
$$
When $W$ fails this is a counterexample for every normal measure $\nu$ on $a$. Just one old $B_\nu$ suffices to prove $W$.

## What can be held fixed

1. [Directedness and chains, §1](chains.md) and [the predecessor construction](mitchell.md) give a normal $\lambda$ on $a$ projecting from supercompactness at every height. Any at most $a$ Mitchell predecessors of $\lambda$ have a common strict upper bound still below $\lambda$. The same representing functions still give those predecessors from this bound. One can keep the local theory over any one predicate, all old decisions, and projection at every height. Iterating **upwards** below the fixed top gives the $a^+$-chain.
2. [Old representatives, §§2–4](chains.md) show that any one old representing function changes an explicitly constructed old test. Yet for a prescribed old list of length $a$, a single old array gives a chain preserving the entire list, indexed by any given old well-order of a subset of $a$. This includes the tests $A_y$. The associated rank among measures with the same answer is at least the supremum of old coded order types.
3. [Comparisons, §§6–10](edges.md) identify a difference between two orders of averaging. They agree on every old family and on every bounded projection. Under failure the matrix for $B_\lambda$ has an exact cutoff. With $D'_\theta$ the moved local families, set $Y_\delta=\{\theta<b:h\,''\delta\in D'_\theta\}$. For a large set of $\delta$ we have simultaneously at all selected lengths $\xi$
   $$
                        Y_\delta\in\tau_\xi\iff\delta\le\xi .
   $$
   [Persistence of the cutoff, §5](chains.md) shows that each upper normal measure $\tau_\xi$ can have $b^+$-directed predecessors and a Mitchell chain of length $b^+$ below it agreeing on every old test at $b$. Even this much agreement within each column leaves the dependence on $\xi$.

## How little coding would suffice

[One row, §§1–2](rows.md) reduces the goal to recovering one output of a comparison map. Lists of fewer than $\eta$ guesses at inaccessible $\eta<a$ suffice if a fixed output is guessed almost everywhere for every measure in some nonempty class definable from old parameters. [Sections 3–4](rows.md) explain the problem with individual guesses. The old singleton list $D_\eta$ already guesses $B_\nu$ almost everywhere for $\nu$. Under failure at least $a$ different answers survive every consistent restriction by fewer than $a$ old tests, even within such a class. Each answer's set of correct guesses contains no old subset positive for the class.

[Omission](omission.md) and [descent](descent.md) show why prescribing too many parameters prevents an old system. If the endpoint ranges cover all old subsets of $a$, even the lengths contain no unbounded old subset. At accumulation points one can descend to a strictly smaller system preserving the earlier maps. Stationary reflection of the lengths allows the smaller system to remain stationary.

[The tower argument](tower.md) gives another sufficient condition. Extend the moved bounded measures to a fine $a$-complete ultrafilter on $\mathcal P_a(\sup h\,''a)$ keeping the identity seed's intersection with the moved $a$ equal to $a$. The direct average always fails this last requirement. Even with that condition, the resulting normal seed on the lower direct limit is provably not weakly amenable there.

## Next question

Seek **an old positive subset of one set of correct guesses**. For example, for $P=B_\lambda$ and $S(P)=\{\eta\text{ eligible}:D_\eta=P\cap V_\eta\}$ we have $S(P)\in\lambda$. An old unbounded subset would already recover $P$ by union. Even an old positive set contained in $S(P)$ modulo the common null ideal of a suitable definable class of normal measures would suffice by [one row, §3](rows.md). The chain proof preserves $S(P)$ as a measure-one set when it preserves $P$, but supplies no such old subset. This is a concrete test of whether a comparison argument contributes information beyond agreement of the measures on the chosen list.

A proof of $W$ would still leave [the passage from lists of length $a$ to simultaneous normality](../selector-lists/reflection.md) for the huge lower bound.

