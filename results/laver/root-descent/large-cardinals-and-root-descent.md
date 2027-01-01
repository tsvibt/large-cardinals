> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/large-cardinals-and-root-descent.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for three claims, which are checked by a second reader (two reports, both by Claude, claude-opus-5-6). First, in section 3: LT proves D_h for every fixed h (over PA). Second, in section 4: the growth bound for h = 1. Third, in section 4: the growth bound for h = 2, which uses published results of Dougherty. Changes at import: 1 link remapped, 1 link to unpublished material reduced to text, one cross-reference in the introduction cut. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-root-descent-bounds-summary.md](../../../reviews/2026-12-31-claude-root-descent-bounds-summary.md), for those three claims only.

# Extenders, structural reflection and finite square-root descent

Research note · December 24, 2026

**Main finding.** Three apparently different places to look give the same arithmetic benchmark once we take separate axioms of all finite lengths. The more interesting question is what remains at a fixed local depth. Section 3 gives a short finite experiment in which this distinction matters. Section 4 gives lower bounds on witness size. Section 5 identifies two ways a proposed extender construction loses its power.

This note follows the [research program](../../program/early-guides/laver-large-cardinal-research.md). I have separated results in the sources from my deductions. I have not independently verified the full Hu preprint, formalized the reductions or established originality.

## 1. A common benchmark

Let $H_n$ mean existence of an $n$-huge cardinal, $S_n$ existence of an $n$-superstrong cardinal in the sense of Bagaria–Lücke Definition 8.8, and $R_n$ existence of an increasing sequence $(\lambda_0,\ldots,\lambda_n)$ satisfying parameter-free $\Pi_1$ sequential exact structural reflection. Here $n\ge 1$. The meanings of $n$ differ slightly across the three columns.

| Hypothesis | What the witness can do |
|---|---|
| $S_n$ | For $j:V\to M$ and $u_i=j^i(\operatorname{crit}j)$, the target contains $V_{u_n}$. |
| $H_n$ | The target is closed under $u_n$-sequences. This lets it contain entire relevant graphs. |
| $R_n$ | For each eligible class, every target structure with predicate ranks $(\lambda_1,\ldots,\lambda_n)$ receives an elementary embedding from one in the same class with ranks $(\lambda_0,\ldots,\lambda_{n-1})$. The rank of the universe is the last indicated rank on each side. |

**Deduction from the sources.** In ZFC the following bounds suffice.

$$
 H_n\Rightarrow S_n,\qquad S_{n+2}\Rightarrow H_n,\qquad
 H_n\Rightarrow R_n,\qquad R_{n+1}\Rightarrow H_n .
$$

* The first implication uses closure and inaccessibility. Inductively $u_i$ is inaccessible in $V$. Its image is inaccessible in $M$, and closure rules out a witness in $V$ to singularity or failure of the strong limit property. A rank induction using closure then gives $V_{u_n}\subseteq M$.
* From $S_{n+2}$ restrict $j$ to $V_{u_{n+1}}$. Its target is the actual $V_{u_{n+2}}$, and the domain still contains $u_n$. This gives Hu's $E(n)$, hence $H_n$ by Proposition 14.2. These bounds leave room for sharper offsets.
* For the other two arrows use [Bagaria and Lücke, *Huge Reflection*](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf), Definitions 9.1–9.2, Proposition 9.3 and Theorem 9.8. At each finite length the existence of a weakly 1-exact witness agrees with the existence of the corresponding $\Pi_1$-ESR sequence. An $n$-huge witness gives length $n$ in the weakly exact formulation. Length $n+1$ in that formulation gives an $n$-huge below the starting cardinal. The ESR tuple has one additional entry.

Write $T_H,T_S,T_R$ for ZFC plus the respective **separate axioms** for each standard positive $n$. The arrows give the same deductive strength. The translations only need to change finite indices by a bounded amount and instantiate fixed proofs. Using uniform formulas for the finite sequences and partial truth for the fixed definability class, this also gives the usual PA proof-code translations. This last formalization is my deduction.

[Hu, *Classical Laver tables and the Wholeness Axiom*, v1](https://hexagonmath.org/pdf/2612.03816v1), Theorem A, gives the first equivalence below. The remaining equivalences follow by the translations just described.

$$
 \mathrm{LT}\ \longleftrightarrow\
 \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_H)\
 \longleftrightarrow\ \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_S)\
 \longleftrightarrow\ \mathrm{RFN}^{\rm arith}_{\Sigma^0_1}(T_R).
$$

Here LT means that the first-row periods of the classical Laver tables are unbounded. This compares uniform arithmetic soundness for existential sentences with bounded matrices. It does **not** equate the individual levels, identify the witnessing cardinals or give a finite characterization of one strong, Woodin, extendible or huge cardinal. The single assertion $\forall n\,H_n$ inside ZFC already proves LT. See Hu §17 for this distinction.

## 2. Closest prior art

**Hugeness and algebras.** [Joseph Van Name, *Generalizations of Laver tables*](https://arxiv.org/pdf/1812.02761), §9.2 and Problem 10.2, is a particularly close match. He proposes measuring strength by the finite table generated by a truncated extendibility map. Section 9.2 explicitly outlines the results without proofs. Read the cutoff notation with Definition 9.9, which records membership below a rank. The problem of calibrating that algebra is distinct from a purely arithmetic unboundedness assertion. In the same paper Theorem 9.14 and Example 9.15 give a genuine finite conclusion from I1. In particular, two expressions $s(x)*x$ and $t(y)*y$ can be made equal with matching critical points and a prescribed term still nonidentity, subject to the stated hypotheses on $s,t$. The author explains how the family entails classical freeness. This is a serious precedent for the finite use of a reflection argument.

**Earlier finite upper bounds.** [Dougherty and Jech, §9](https://arxiv.org/pdf/math/9209202) explicitly describe a level-by-level conclusion from $k$-hugeness. [Hu, Proposition 4.2](https://hexagonmath.org/pdf/2612.03816v1) gives a detailed trace construction from embeddings of unequal ranks. Barely changing the cutoff or asking for longer and longer visible critical orbits risks recovering exactly this construction.

**A common target with many square roots.** [Aguilera, Bagaria and Lücke, Definitions 4.3–4.4 and Lemma 4.5](https://arxiv.org/pdf/2411.11568) fix one map $f$ before the target structure is given. For each target a suitable root $r$ with $r^+(r)=f$ supplies the embedding. This is square root under application. [Cramer, Lemma 8 and Proposition 9](https://sites.math.rutgers.edu/~ssc127/papers/i0history.pdf) describes the Martin–Laver technique of requiring specified objects in the range, and its use in inverse limits. These are stronger rank-into-rank settings. The finite experiment below borrows their quantifier pattern. It does not assume that full square-root reflection follows from a huge cardinal.

**Other finite claims.** [Friedman, FOM 385](https://fomarchive.ugent.be/2010-January/014281.html) announces finite greedy clique principles equivalent over EFA to consistency of the separate huge scheme. The post explicitly warns that the arguments needed checking. I would use this as a priority lead only. [Foreman, *Smoke and mirrors*](https://doi.org/10.1016/j.aim.2009.05.006) gives equiconsistencies in infinite combinatorics on small cardinals. The underlying universes are still infinite.

## 3. A finite question suggested by square-root reflection

Use $A_n=\mathbb Z/2^n$ with $a*1=a+1$ and $a*(b*c)=(a*b)*(a*c)$. Write $Q(x)=x*x$ and let $p(r)$ be the period of row $r$, equivalently its first positive zero.

> Start at a nonzero $x$ in any $A_n$. Pick $r$ with $r*r=x$. Replace the table size by $p(r)$ and replace $x$ by $r\bmod p(r)$. Repeat.
>
> Can one make arbitrarily many moves starting with $(x*x)*(x*x)\ne0$?

Call this assertion $D_2$. More generally $D_h$ requires $Q^h(x)\ne0$ at the start, with $Q^0(x)=x$. The exponent $h$ stays fixed while the number of moves grows. I did not find this precise question in the papers searched.

**Why this particular update?** If $p(r)=2^m$, the map
$$
 L_r:A_m\hookrightarrow A_n,\qquad y\mapsto r*y
$$
is an injective homomorphism. Its well-definedness and injectivity follow from one increasing period ending at zero. Left distributivity gives the homomorphism equation. Its image is the subalgebra generated by $r+1$. The new marked point is exactly the preimage of the old one under this map. Consequently the survival condition is automatically preserved in both directions. Every step shrinks the table, since $r\ne0$.

This makes a chain of nested copies of tables inside the initial one. If the next root is $s$, then $L_r(s)$ is **another root of the original $x$**, because $Q(L_r(s))=L_r(Q(s))=x$. Later roots land inside all the previously selected copies. Thus we keep the same object in view while repeatedly changing the subalgebra in which we can explain it. A mere count of roots would discard this constraint.

**Example.** In $A_5$ start at 12. Row 2 has square 12 and period 8. Its positive columns begin $3,12,15,16,19,28,31,0$. The new state is 2 in $A_3$. Row 1 there has square 2 and period 4. We end at 1 in $A_2$. In the original table the two roots are 2 and $2*1=3$. The initial square is 16 and its square is zero. This is a two-step witness for $D_1$ at length two.

**Upper bound for every fixed $h$.** LT makes every prescribed finite list $1,Q(1),\dots,Q^{k+h}(1)$ nonzero together in some table. Indeed, on critical positions the sequence follows successive applications of row 1, as detailed below. LT lets each finite input to that row have an unsaturated output at a sufficiently high level, and projection preserves earlier unsaturated outputs. Start at $Q^k(1)$ and choose the preceding iterate as root at each move, reducing it in the current table. Projection respects $*$ and survival is preserved by the injection. This gives $k$ moves. Only the finite fragment of LT needed to see that orbit is used. Hu's trace proof also supplies it from $E(k+h+1)$.

**The easiest version is trivial.** In $A_n$ the row $r=2^{n-2}$ for $n\ge2$ has square $2^{n-1}$ and period $2^{n-1}$. To see this put $a=2^{n-2}$. At level $n-1$ row $a$ has entries $a+1,\ldots,2a$ in positive columns through its first zero. At level $n$, for $0<i<a$, row $a+i$ has period dividing $a$, since its period one level down is a power of two strictly below $a$ and can at most double. Thus the recursion gives $a*i=a+i$ through $i=a$. The period doubles because the old zero has lifted to $2a$. Starting at $2^{n-1}$ therefore gives $n-1$ moves, the maximum possible. The first extra square is a substantive change.

## 4. Lower bounds on witness size

Here is my reduction to [Dougherty, *Critical points in an algebra of elementary embeddings*](https://arxiv.org/pdf/math/9205202), Lemmas 2–6 and Corollary 8. These are growth bounds. A large-cardinal reflection lower bound remains open in this investigation.

Write $c(a)=v_2(a)$, with $c(0)=n$, and $J_a(t)=c(a*2^t)$. The standard table facts in Hu §3 are that $J_a$ fixes positions below $c(a)$, moves $c(a)$ when $a\ne0$, and increases strictly until reaching $n$. We have
$$
 c(a*b)=J_a(c(b)),\qquad J_{a*b}J_a=J_aJ_b .
$$
In particular $c(Q^i(a))=J_a^i(c(a))$. This follows by transporting the orbit through $J_a$ for the first square and then inducting. Positions below a projected table's ceiling are unchanged when lifted.

**Overlapping orbit segments.** For a $k$-move descent with $Q^h(x)\ne0$, reverse its order. In the original table there are
$$
 z_0<z_1<\cdots<z_{k+h}<n
$$
and, for each $0\le i<k$, a row whose critical orbit starts at $z_i$ and passes successively through $z_{i+1},\ldots,z_{i+h+1}$.

To see this, take the list of critical positions of $x,Qx,\ldots,Q^h x$ at each state. When the chosen root is $r$, the corresponding list in the next table starts with $c(r)$ and continues with the **first $h$ entries** of the old list. Indeed the new point is the projection of $r$, and its first $h$ squares are projections of $x,\ldots,Q^{h-1}x$. All survive. The unprojected row $r$ also hits the final entry of the old list. Thus each move prepends one point and supplies one entire segment. Lift its row index to the initial table by taking the same integer representative. All listed positions remain unsaturated. This lift differs from the nested image construction of §3.

* For $h=1$, consecutive triples give a tower-of-twos bound. Set $b_0=1$ and $b_{i+1}=2^{b_i}$. Then $n>b_k$. Start with the last triple as a one-edge chain based at $z_{k-1}$. Dougherty's Lemma 3 turns a length-$l$ chain with fixed base and the preceding triple into one of length $2^l$ based one position earlier. After $k-1$ such steps, Lemma 2 gives the final exponential by counting positions.
* For $h=2$, consecutive quadruples are precisely the hypothesis of Dougherty's Corollary 8 with $m=k+2$. Hence $n>g(k+2)$ in his notation. For $k\ge3$ this exceeds the Ackermann diagonal $F_\omega(k+1)$ in his convention. Already two moves require $n\ge257$ since $g(4)=256$. This concerns the **level**. The number of elements is $2^n$.

The finite transfer of the counting argument matters. Dougherty's lemmas duplicate chains by applying a row to all their points and replacing each witnessing row $b$ by $a*b$. The equation above transports each orbit segment. Every copied chain has a specified terminal image at or below the original last position. Strict increase up to that image prevents any saturation in the copy. Equivalently, one can work on the initial interval of positions through $z_{k+h}$, using each row only where its output stays in the interval. All the duplications, concatenations and counts in the lemmas are then finite. No elementary embeddings are needed at this step.

**Computation.** The companion C++ checker uses the recurrence
$$
 d_n(x)=\max_{Q(r)=x}\left(1+d_{\log_2 p(r)}(r\bmod p(r))\right)
 \quad(x\ne0),\qquad \max\varnothing=0.
$$
It computes all nonzero starts through $A_{20}$, storing one period per row.

| Level $n$ | Maximum moves from $x\ne0$ | From $Qx\ne0$ | From $Q^2x\ne0$ |
|---|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 2 | 1 | 0 | 0 |
| 3–4 | $n-1$ | 1 | 0 |
| 5–20 | $n-1$ | 2 | 1 |

An empty class of starts is scored zero. The computation verifies only these finite cases. The two-move lower bound for $D_2$ is analytic.

**Main open test.** Can the changing row witnesses in the overlapping quadruples be synchronized on a much longer orbit? A positive reduction $D_2\Rightarrow\mathrm{LT}$ would identify another formulation of the same benchmark. Alternatively, an upper bound from a genuinely weaker theory would make this a candidate for intermediate strength. The local quadruples alone give no right to concatenate their different rows into a single row. The additional information is the actual congruence $r_{i+1}*r_{i+1}\equiv r_i\bmod p(r_i)$ retained along the descent, indexing roots in chronological order. Any better lower bound should exploit it.

## 5. Extenders and ordinary structural reflection

[Bagaria and Lücke, *Patterns of Structural Reflection*](https://www.math.uni-hamburg.de/home/luecke/publications/patterns.pdf) give a useful division. Ordinary structural reflection for $\Sigma_2$ classes with small parameters first occurs at a supercompact, and for $\Sigma_3$ at an extendible. The product version for $\Sigma_2$ first occurs at a strong cardinal. Its local form for all sets of structures inside $V_\delta$ characterizes a Woodin $\delta$ (Theorems 1.2, 1.4, 1.22, 1.28). In the product version a single homomorphism reads many earlier structures at once. This suggests looking at which witnesses in a product survive its image.

**First obstruction.** At a common cutoff, if each generator sends its critical point to or above the ceiling, then its application square is the identity trace. Van Name calls such elements involutive. In the permutative LD-monoid setting, Definition 2.63 and Proposition 2.64 show that these elements are closed under application, and for them
$$
 a\circ b=\begin{cases}a&c(a)\le c(b),\\a*b&c(a)>c(b).\end{cases}
$$
In the first case $a*b$ is the identity by the action on critical points. Thus adding application to composition contributes no new nonidentity elements here. Adjacent factors with nondecreasing critical points reduce to the first one. With $d$ generators of distinct critical points, the decreasing words give at most $2^d$ elements including the identity. This extends the earlier composition-only obstruction **where the LD-monoid laws hold**. It does not assert that arbitrary extender traces support such an application.

**Second obstruction, stronger than the principal ultrafilter observation.** [Wilson, Definition 2.2 and Lemma 2.6](https://arxiv.org/pdf/1907.00284) reconstructs an elementary embedding from homomorphisms of algebras of relations with bounded projection and a well-foundedness predicate. Even the unary operation
$$
 B_X(A)=\{x\in X:\exists z\in x\ (z\in A)\}
$$
already imposes severe rigidity on finite transitive bases. Suppose $X,Y$ are finite transitive sets and a unital Boolean homomorphism $h:\mathcal P(X)\to\mathcal P(Y)$ commutes with $B$. Write $h(A)=p^{-1}(A)$ by evaluating on atoms. Comparing $B$ on singleton tests gives
$$
 p(y)=\{p(z):z\in y\}.
$$
Induction on rank gives $p(y)=y$, so $Y\subseteq X$ and $h$ is restriction. Even closing a small unary test family under all Boolean operations and $B$ eventually gives the full algebra on finite $X$. A point is specified by which lower-rank singleton types it sees, together with the requirement that it sees nothing else. Start with $\varnothing$, recognized by having no children, and induct on rank.

**Where to search next for a genuinely different example.** Keep Wilson's bounded projection on a growing family of relations, with the index of the next projection selected by an actual previous witness. Test whether preservation can be made to generate its own new relations before Boolean closure distinguishes every point. The calculation above rules out an exact, fully closed unary algebra on finite transitive bases. A finite approximation will need to explain intrinsically why only some tests are available. Adding arbitrary levels or a list of closure axioms would reproduce the drawback of the earlier graph experiments. I found no published calibration of such a process at strong or Woodin strength.
