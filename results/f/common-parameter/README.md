> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-common-parameter/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped; working-process wording restated. Not peer reviewed.

# A common parameter for bounded sets of partial lifts

29 December 2026 · [Question from the previous note][L] · [Original inclusion][A] · [Definition of F and scope of the interpretation][N]

**Still open.** We have not obtained stationary recurrence of a counterexample for a single open map. In the construction below even unbounded recurrence would suffice. These are ZFC paper arguments under the embedding hypotheses from the previous notes. The use of those hypotheses for Full-Domain Triples is conditional on the proposed interpretation. There is no new Lean verification or proof of the huge lower bound.

## 1. Strongest result for the inclusion

Use one fixed covering $H:B_a\to B_b$ with $a$ supercompact and $h=H|V_a$, $r=\operatorname{crit}(h)$, $h(r)=a$. Let $\nu$ be the normal measure derived at $r$ from $h$. Write $W(r,a)$ for weak stationary reflection on $\mathcal P_r(a)$ to a point of order type $r$. A counterexample means a weakly stationary set that reflects at no such point.

Suppose $W(r,a)$ fails. Fix any counterexample $B$ at $(r,a)$. By [full §§5–6](full.md), for $\nu$-almost every $q<r$ there is one counterexample $P$ at $(q,r)$ and one set $J$ in every normal measure on $r$ such that the following holds.

For every $\beta<r$ there is a single elementary $g:V_r\to V_a$ with critical point $q$ and $g(q)=r$. For every $\delta\in J$ there is an elementary
$$
                u_\delta:V_{\delta+1}\to V_{a+1},\qquad
                u_\delta|V_\delta=g|V_\delta,\qquad u_\delta(\delta)=a .
$$
Write $B_\delta=u_\delta(P\cap V_\delta)$. All the $B_\delta$ are counterexamples at $(r,a)$, and
$$
                        B_\delta=B\qquad(\delta\in J,\ \delta\le\beta).
$$
Thus the same **prescribed** parameter is hit at all these lengths with the same open map and compatible preimages. The dependence $g=g_\beta$ remains. On a subset of $J$ large for every projection measure specified in [full §1](full.md), one gets the much longer rank maps $V_{\delta^+}\to V_{a^+}$, through the next cardinal, and comparison maps between the source ranks. Restricting these longer maps to hereditary-size structures and then taking small submodels gives lifts of the original form.

**The original preimages can be retained.** Use $B=h(\vec C)(r)$ for the actual lower choices from [A]. Then in the theorem take $P=C_q$ for $\nu$-almost every $q$. Indeed at index $r$ in the proof inside $M$, the required source predicate is $B$ and $i(\vec C)(r)=B$. Thus one may impose this equality before transferring. One can also require $g\,''r$ to belong to a prescribed old seed-large set, by intersecting the admissible graphs with this old requirement before using the prefix argument.

The point of fixing the preimages is that if $B_\delta=B$ for unboundedly many $\delta$ **with one $g$**, then for every $y\in P$ take a successful $\delta$ above its rank. We have
$$
                       g\,''y=g(y)=u_\delta(y)\in B,
$$
since $|y|<q$. This is the desired inclusion for the original choices. Pulling each test back along $g$ gives the contradiction to nonreflection. This argument does not require the set of successful lengths to meet all clubs.

## 2. Where the argument stops

For fixed $g$, the varying $B_\gamma$ agree on every earlier regular rank $V_{g(\delta)}$ once $\gamma>\delta$ in $J$. Their common limit on $V_\lambda$, for $\lambda=\sup g\,''r$, reflects on the cofinal set $g\,''r$. No bounded subset of $\lambda$ of order type $r$ reflects it. The limit thus cannot be the restriction of a counterexample at $(r,a)$. Passing to that limit alone loses the property needed for the contradiction.

The proof of the bounded result uses a cofinal map into the open factor of $h$. Every bounded restriction lies in the factor model and extends there to a full map satisfying the unmarked requirements. A coherent sequence of all those restrictions would be cofinal in a cardinal the model sees as regular. This is why that particular sequence cannot be the missing map.


## 3. Supporting arguments

* [Full ranks](full.md) proves the result above. The longer lift comes from putting the entire map on a successor-cardinal rank into a supercompactness ultrapower. The result for all normal measures instead averages many possible next values of an open map.
* [Coherent measures](coherent.md) gives club and growth requirements on the lengths while keeping an arbitrary parameter fixed. It shows that no external pointwise bound on finite inputs can cover a choice of excluding tests on an old seed-large set of points.
* [Regular ranks](regular.md) gives fully elementary, short-sequence-closed domains for a fixed open map and compares their images on earlier ranks. Section 6 exhibits a fixed map hitting all finite parts of a countable old list, even hitting every bounded restriction of its code, that cannot hit the whole code at unboundedly many lengths.
* [Paired diagrams](paired.md) uses the same elementary source model, enumeration, marked element and bounded diagrams when varying the open map and when varying the counterexample. On the fixed-parameter side all images can be read off from a single enumeration of the target model.
* [Avoidance](avoidance.md) shows that bounded systems allow all their counterexample images to avoid any specified list of fewer than $a$ candidates, while preserving any prescribed bounded restrictions. Counting the number of available stages does not force recurrence.

One next test is whether a *new* open map can be obtained from the paired diagrams by restricting the number of possible ordinal values. At the inaccessible weakly compact $r$, fewer than $r$ possible values per coordinate, simultaneously for realizations through unboundedly many bounds, would give a branch through the resulting narrow tree. The trees must retain enough data to pass to the limit. For the original inclusion, keeping just the increasing ordinal actions and their positive membership tests suffices. The existing coherent systems allow unboundedly many values at selected coordinates.

[L]: ../agreement-branches/lifts.md
[A]: ../bounded-reflection/agreement.md
[N]: ../normality/README.md
