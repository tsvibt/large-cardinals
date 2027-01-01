> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-normal-cut/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# Full-Domain Triples and the normal cut

29 December 2026 · [Previous construction](../upper-seeds/README.md) · [Embedding assumptions](../rank-and-extensions/factor.md) · [Scope for F](../normality/README.md)

**We can retain the order type and make every selector of a fixed transitive upper model constant. The fully normal cut has the very same bounded projections, and those projections witness almost hugeness.** Under failure of reflection, a single explicit list of old tests has an answer set omitted by every generic model considered here.

These are paper proofs in ZFC under the indicated embedding hypotheses. Applying them to F remains conditional on the proposed interpretation of $T_*$. There is no new Lean verification. Neither weak reflection nor the target $\mathrm{PA}+F\vdash R(\mathrm{ZFC}+\mathrm{huge})$ is established.

## Main construction

Use $P_*(a,b)$ and $a$ supercompact. Let $J$ consist of all subsets of $b$ of order type $a$. A selector chooses a member of its input. The old predicates on $V_t$ belong to $B_t$. The [lifting construction](../normality/lifting.md) gives transitive ZFC models $X,Y$ of sizes $a,b$ containing the respective open ranks. The upper model is $Y=N_b[G]$ for a particular generic $G$ over the uniformly defined small ZF model.

1. [Transfer](transfer.md) gives one trace on the old subsets of $J$ that extends, for **every** such $G$, to a full fine $a$-complete measure on $J$ handling every selector in $N_b[G]$. The full extension can depend on $G$. Every externally weakly stationary family in one of the models reflects.
2. [Coherence](coherence.md) is the main proof. Choose the source generic to decide open requirements for small elementary maps. An original covering then witnesses the moved requirements. Transfer back and then transfer the entire existence statement upwards. This gives one $Y$ and one full measure $W$ handling all its selectors. Put $D=W\cap Y$. For **every** $A\in D$, $z\in Y$ and $a\le\theta<b$, a lift $l:X\to Y$ hits $z$, has $l\,''a\in A$, and supplies the exact required projection $W|\theta$ by moving its own lower seed measure. The lift may vary. The selected lifts have the properties in Coherence (1), including any fixed finite list of the higher-truth requirements chosen before the construction.
3. For any normal $\pi$ on $b$, $M=j_\pi(W)|b$ is a fully normal measure on $\mathcal P_a(b)$ agreeing with $W$ on every bounded projection. [Stabilization](stabilization.md) gives an exact criterion for its bounded tower to witness almost hugeness from $a$ to $b$. Coherence §4 proves it for this choice. The key is that taking the entry of $t\in J$ at position $f(t\cap\theta)$ is a selector in $Y$ for every external $f:\mathcal P_a(\theta)\to a$. Almost hugeness was already available using $\Phi$. The advance here is compatibility with these particular measures and covering maps.
4. [Measures](measures.md) fixes the normal cut before choosing an external predicate and gives $b^+$-directed Mitchell predecessors, including a chain of length $b^+$ below it preserving every bounded projection. [The commuting square](square.md) carries the whole trace on the chosen model up from one smaller model, while also hitting an arbitrary external predicate via the open map. The preimage belongs to that smaller model exactly when the predicate belongs to $Y$.

## What failure would look like

Write $W(a,b)$ for weak reflection of every weakly stationary family on $\mathcal P_a(b)$ to some point of $J$, using single-valued closure tests on finite subsets. This notation with two arguments is separate from the measure $W$.

Under failure, the averaging in Coherence §5 gives $W_\infty\cap Y=D$ and a selector $q$ with $(t\mapsto t\cap q(t))_*W_\infty=M$. Thus the average handles **every** selector in $Y$, including unbounded ones. Still an external selector below $t\cap a$ has no constant fiber. The factor from the normal cut to the average has critical point exactly $a$. [Position](position.md) characterizes the possible selector values for general averages and [Lengths](lengths.md) computes the exact normality thresholds along the intermediate cuts, with a strictly increasing Rudin–Keisler chain of cardinality $2^b$.

## One outstanding list

Start with [Answers](answers.md). Choose counterexamples $C_\delta$ at $(\delta,a)$ when possible with full defaults otherwise. The single old list tests whether the increasing collapse of $u\subseteq t$ belongs to $C_{t\cap a}$. Let $C$ be the set of $u\in\mathcal P_a(b)$ whose tests are accepted by the fixed old trace. Then
$$
           W(a,b)\quad\Longleftrightarrow\quad C\in B_b
                    \quad\Longleftrightarrow\quad
                     \exists G\ (C\in N_b[G]).
$$
Under failure, $C$ meets every closure test in every one of the lifted models and reflects nowhere. The same reasoning rules out any nonreflecting superset in any of those models. It is open whether the hypotheses force the positive answer. Recovering the *whole* tower inside the chosen $Y$ is impossible by the height argument of Answers §4.

A next question is whether the freedom to choose the lower families $C_\delta$ or the trace permits this single list of decisions to be recovered. Even a positive answer leaves [the simultaneous normality problem for hugeness](../selector-lists/reflection.md).
