> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement-branches/comparison.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# What happens if the critical image is unspecified?

Use $r<a$ inaccessible, $r$ supercompact up to $a$, as in [exactness](exactness.md). The distinction between weak $1$-exactness and weak *parametric* $1$-exactness has a useful interpretation at these very endpoints.

## 1. The alternative

**Proposition.** Suppose $r$ is weakly $1$-exact for $a$. Then $W(r,a)$ holds or there is a huge cardinal with target strictly below $r$.

Use [Bagaria–Lücke, corrected Definition 1.6][BL]. Take as input the ordinal $r$ itself. Obtain a transitive $\Pi_1(V_{r+1})$-upwards correct $K$ containing $V_r\cup\{r\}$ and an elementary
$$
       j:K\to H_{\lambda'},\qquad j(r)=a,\qquad r\in\operatorname{ran}(j)
$$
with $\lambda'>a$. We have $j(\rho)=r$ for some $\rho<r$. Thus $q=\operatorname{crit}(j)\le\rho$.

If $q=\rho$, the reverse proof in [hull §1](hull.md) applies. Indeed $H_{\lambda'}$ decides $W(r,a)$ correctly because all individual predicates and tests have hereditary size $\le a$. Failure there gives an internally weakly stationary counterexample on $\mathcal P_q(r)$ in $K$. Upwards correctness makes it externally weakly stationary, and $j\,''r$ reflects its image, a contradiction.

If $q<\rho$, put $t=j(q)<r$. Then $q$ is huge with target $t$. This is the critical-point argument used for longer sequences in [BL, Proposition 9.3(ii)][BL]. Here are details in the present case. The domain contains every set needed to measure
$$
                    I=\{x\subseteq t:\operatorname{otp}(x)=q\}
$$
including all subsets of $I$, sequences of fewer than $q$ of them and selector functions on $I$. Indeed these sets have rank below $r$. The seed $j\,''t$ belongs to $H_{\lambda'}$ and is in $j(I)$ because its order type is $t=j(q)$. Testing at it defines a fine $q$-complete ultrafilter on all subsets of $I$. For a selector $f$ the value $j(f)(j\,''t)$ equals some $j(\alpha)$ for $\alpha<t$, giving a constant fiber. This gives normality. In the ultrapower $i$ by this measure the identity seed is exactly $i\,''t$, by fineness and selector normality. Its order type yields $i(q)=t$, and the measure is countably complete since $q$ is uncountable by elementarity and correctness below $r$. The seed recovers $t$-sequences of representatives' values by evaluation at the enumerated image indices. This is hugeness.

Consequently, **if there is no huge cardinal with target below $r$**, then at the fixed pair $(r,a)$ the following are equivalent.

* $W(r,a)$.
* Weak parametric $1$-exactness.
* Weak $1$-exactness.
* Parameter-free $\Pi_1$-ESR$(r,a)$, for unrestricted classes of structures.

The first equivalence is [the theorem](exactness.md). The next is the proposition and the immediate implication from the definition. The last is [BL, Corollary 5.5][BL] with the empty set as fixed parameter. This is not an assertion that any unrestricted ESR pair gives a huge cardinal.

## 2. Consequence for the F maps

Use one of the earlier pairs $a<b$ with $P_*(a,b)$ at a supercompact $a$, and any covering map $H$ with open critical point $r$ and $H(r)=a$. Then
$$
                       W(r,a)\iff W(a,b).
$$
This uses just the higher truth comparison on the parameters $r,a$ and correctness about the test in the two ranks. By [the trace lemma][R], $r$ is supercompact up to $a$. Thus the parametric exactness question at $(r,a)$ has the same answer as at $(a,b)$. The answer on the lower side is independent of which critical point for this fixed pair is used. If no huge cardinal has target below $a$, the corresponding two *unrestricted* $\Pi_1$-ESR questions also have that same answer.

This separates the missing parameter from a feature already available. At $(a,b)$, if a particular weakly stationary family is in $B_b$, take a preimage under a covering $H$. The preimage is weakly stationary by higher truth in the full ranks. The pullback argument of [exactness §2](exactness.md) works on $H\,''a$ since the preimage witnesses have size below the critical point. In fact it suffices that the family be definable over the designated higher rank from $b,B_b$ and finitely many members of $B_b$, by predicate closure. The new theorem requires arbitrary inputs in $V_{b+1}$ or the single correct collapse in [hull](hull.md). The fixed old family covers neither requirement by this argument.

[BL]: https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf
[R]: ../selector-lists/reflection.md
