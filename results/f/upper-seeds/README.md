> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-upper-seeds/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 5 links remapped. Not peer reviewed.

# Full-Domain Triples and normality at the cofinal image

29 December 2026 · [Previous question](../comparison-codes/README.md) · [Embedding assumptions](../rank-and-extensions/factor.md) · [Scope for F](../normality/README.md)

**One fine measure handles all selectors defined from the covering images and parameters of rank below $\sigma=\sup h\,''a$. A single selector using the graph of $h|a$ at rank $\sigma$ tests the remaining reflection assertion exactly.** There is also a test comparing two coverings. In the event of failure, one fixed old predicate separates $b$ many coverings through its upper images, even with all the lower decisions held fixed.

These are ZFC paper arguments under the indicated hypotheses. Application to F is conditional on the proposed interpretation of $T_*$. There is no new formal verification. Weak reflection, the old unbounded subset sought previously, and the huge lower bound remain open.

## Setup

Use $P_*(a,b)$ with $a$ supercompact. Write $H:B_a\to B_b$ for a covering, $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$. A predicate on $V_t$ is old if it belongs to $B_t$. For the distinguished measure $\lambda$ in the later notes assume also the unbounded supply of coverings used in [Chains](../comparison-codes/chains.md).

Write $W(p,t)$ for the assertion that every weakly stationary family in $\mathcal P_p(t)$ reflects weakly on some subset of $t$ of order type $p$. Weak stationarity means meeting each closure test given by a function on finite subsets with values in the underlying set. Higher truth gives $W(r,a)\iff W(a,b)$. Even a proof of this step leaves [the problem of simultaneous normality](../selector-lists/reflection.md) for hugeness.

## The upper measure

1. [Profiles, §§1–3](profiles.md) gives a full fine $a$-complete ultrafilter $W$ on the subsets of $b$ of order type $a$. It realizes the moved distributions of all old bounded functions simultaneously. In particular it retains the moved tower, and every selector defined over $V_{s(b)}$ from $b,B_b$, finitely many $H$-images and parameters in $V_\sigma$ is constant modulo $W$.
2. [Profiles, §§4–5](profiles.md) constructs an old upper selector $p_h$. It records the first failed demand on a candidate reflecting set. If $W(r,a)$ holds, $p_h=0$ almost everywhere. Otherwise for each $\gamma<a$ separately, $\gamma<p_h(t)<t\cap a$ almost everywhere. In the latter case **every** such $W$ projects normally to each $\theta$ with $a\le\theta<\sigma$ and fails normality at $\sigma$. The selector witnesses failure using just $t\cap\sigma$.
3. [Comparison, §§1–3](comparison.md) fixes old lower tests $A^i_y$ for a covering $H_i$, indexed by $y\in\mathcal P_{r_i}(a)$. For $\sigma_i<\sigma_j$ it suffices that the two measures $W_i,W_j$ both accept $H_i(A^i_y)$ for a weakly stationary family of $y$. Under failure one can fix $r$, all old seed decisions, the entire lower tower and one $A_y$ along $b$ increasing heights, with $H_i(A_y)\in W_i$ and $H_i(A_y)\notin W_j$ whenever $i<j$.
4. [Comparison, §§4–5](comparison.md) averages the measures to get normality on every bounded projection and constancy for every old selector bounded modulo the average. This still leaves selectors depending on the entire input. The distinction persists in a version for the fixed transitive lift.
5. [Recovering the index](cut.md) strengthens the averaging result. For any normal $\pi$ on $b$, one can choose the components so that a single selector $q(t)$ recovers their index almost everywhere. Its distribution is $\pi$. Cutting at $q(t)$ yields a **fully normal** measure on $\mathcal P_a(b)$ with the same bounded projections. The price is that the points now have order type less than $a$. The construction permits one arbitrary external predicate on $V_b$ in the range of the associated successor-rank embedding.

## The earlier guessing question

* [Measures](measures.md) allows one old representative below a sufficiently long projection to preserve all sections of an old local table at once, even at external indices. The rank bound for comparisons using old representatives improves to $\beta^\omega$, with $\beta$ the supremum of old coded order types.
* [Guesses](guesses.md) constructs a single old sequence anticipating **every** predicate on $V_a$ on a measure-one set, varying the measure below the same distinguished $\lambda$ while keeping the answers to one prescribed old list. A nonold predicate cannot have an old unbounded set of correct guesses, by union. The variation for the least-counterexample recipe changes the tie-breaking well-order. This leaves open extraction for the original fixed sequence and measure.
* [Two coverings](multiple.md) gives a single old upper function distinguishing comparison measures and recovers the derived normal measure of a second covering hitting that function.

## Next question

For fixed $i$, each positive test $H_i(A^i_y)$ sees only an intersection with some $h_i(\alpha)<\sigma_i$. Can the original covering hypotheses force a higher covering to keep enough of these **moved** decisions to meet every closure test on $\mathcal P_{r_i}(a)$? Agreement before moving the tests does not resolve this question. The comparison theorem gives an explicit way to check a proposed construction, without requiring agreement of the complete projected towers.
