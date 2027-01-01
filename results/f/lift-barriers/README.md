> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-lift-barriers/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# What bounded lifts can and cannot prove for F

29 December 2026 · [Previous common-parameter theorem](../common-parameter/README.md) · [The inclusion](../bounded-reflection/agreement.md) · [Definition and interpretation status](../normality/README.md)

**The common parameter at stationarily many lengths for the original maps is still open.** The positive results strengthen coherence. The negative results show why the extra structure of the original maps matters. These are paper proofs in ZFC from the embedding hypotheses, conditional for Full-Domain Triples on the proposed interpretation. They do not establish the huge lower bound or include new Lean verification.

Write $W(r,a)$ for weak reflection of every weakly stationary subset of $\mathcal P_r(a)$ to a subset of $a$ of order type $r$. A counterexample is a weakly stationary family without such a reflecting point. An old predicate means a member of $B_a$ on which a covering $H:B_a\to B_b$ acts with the prescribed higher truth. Write $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$.

## 1. The main obstruction

Start with a supercompact $a$ admitting $P_*(a,b)$ for unboundedly many $b$. [Minimal heights, §§5–6](minimal.md) gives **one normal measure $\mu$ on $a$** projecting from supercompactness at every height. For every set $z$, for $\mu$-almost every $r<a$:

* $r$ is supercompact and $W(r,a)$ **fails**.
* There is a fixed $y\in V_a$ and there are arbitrarily high $\sigma$ with cofinal elementary maps $k:V_a\to V_\sigma$ of critical point $r$, sending $r$ to $a$ and $y$ to $z$. Their derived normal measure $\nu$ on $r$ can be fixed, with $k(\nu)=\mu$.
* For every counterexample $B$ at $(r,a)$, for $\nu$-almost every $q<r$ one can fix a counterexample $P$ at $(q,r)$ and a set $J$ in every normal measure on $r$. For each $\beta<r$, one full elementary $g_\beta:V_r\to V_a$ of critical point $q$ sending $q$ to $r$ admits full elementary lifts $V_{\delta+1}\to V_{a+1}$ taking $\delta$ to $a$ and $P\cap V_\delta$ to $B$ **simultaneously for every $\delta\in J$ through $\beta$**. On a smaller set large for the specified supercompactness projections these extend through the next cardinal and commute. At all lengths in $J$, even beyond $\beta$, there are unmarked $\Sigma_1$-elementary lifts on correct hereditary-size structures.

Nevertheless no increasing $e:r\to a$ carries $P$ pointwise into $B$. With varying preimages no one $g$ has fully elementary correct lifts hitting $B$ on a stationary set. The original lower choices $P=C_q$, $B=k(\vec C)(r)$ are allowed.

The key is to minimize the cofinal target height subject to a condition on all bounded restrictions. If $W(r,a)$ held, the open factor would see $W(a,\sigma)$. Weak exactness there would give a smaller cofinal target. The $\Sigma_1$ condition is preserved in passing from the collapse to the true universe. The stronger unmarked condition from [the previous theorem](../common-parameter/full.md) has not been preserved. Nor have the new maps been shown to act on the old predicates.

[Prescribed preimages](obstruction.md) keeps the full unmarked lifts at all the lengths, but changes the families. They reflect everywhere and yet admit no positive inclusion with the prescribed critical data. The two obstructions have different hypotheses. Combining their strongest clauses into a single example remains open.

## 2. What the original maps provide

[Commuting comparisons](coherent.md) fixes the entire system of source maps $v_{\delta\gamma}$ and permits **any prescribed** target system $t_{\xi\eta}$ as there. Each bounded part can be realized by one full open map $g$, with
$$
                g(v_{\delta\gamma})=t_{g(\delta),g(\gamma)}.
$$
One can also impose unmarked full lifts at every length. If the transition equations hold on an unbounded set with the same $g$, the images of a propagated counterexample are automatically equal. There is no need to prescribe the final image. [Higher ranks](height.md) moves the target to arbitrary heights, keeping the source system and the sequence of open maps fixed through a proper class of targets.

[A sufficient condition](system.md) asks only for the single-successor-rank transitions of **one** of the systems at $a$ with maps to the endpoint. If the lengths and transitions on any unbounded thinning have an old code, then $W(r,a)$ holds. The proof also permits an external chain in an old partially ordered set when its image has an upper bound. No old code for the maps into the endpoint is required.

## 3. A test with ordinary normal measures

[Decisions](decisions.md) constructs one old family $A_y\subseteq a$ for $y\in\mathcal P_r(a)$. For any normal $\mu$ on $a$, each list of fewer than $a$ decisions $A_y\in\mu$ can be matched exactly by $H(A_y)\in\tau$ for one normal $\tau$ on $b$. Under failure, every lower positive family is weakly stationary and every upper positive family is weakly nonstationary. For the long projections the two answers differ almost everywhere for **every** normal fine measure on $\mathcal P_r(a)$.

One concrete direction is to use the fixed measure from the *original* covering subclass in [minimal §6](minimal.md), and seek compatibility on these particular decisions. The fixed measure given by the minimizers cannot simply be identified with one from the covering subclass. Even a positive resolution of $W$ here would address the list-of-length-$a$ step. The [simultaneous normality problem](../selector-lists/reflection.md) for hugeness is a further step.
