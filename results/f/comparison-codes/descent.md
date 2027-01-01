> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/descent.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Descending at an accumulation point of the comparison lengths

Use [Omission, §§1–3](omission.md). Let $Q$ code a commuting system on an unbounded set $T\subseteq a$ of inaccessibles, with elementary endpoint maps $f_\eta:S_\eta\to S_a$ of critical point $\eta$ sending $\eta$ to $a$, where $S_u=V_{u+1}$. Thus
$$
    t_{\eta\zeta}=f_\zeta^{-1}f_\eta,\qquad
    L_Q=\bigcup_{\eta\in T}\operatorname{ran}(f_\eta)\prec S_a .
$$
Write $\beta(L)$ for the supremum of order types coded in $L$ as in Omission. We use two facts proved there. A system whose code belongs to $L_Q$ has strictly smaller $\beta$, and if $Q$ is old then $L_Q\subseteq B_a$.

## 1. Transferring an initial segment

Suppose $\xi\in T$ and $T\cap\xi$ is unbounded in $\xi$. Use finite tags so restricting to $V_\xi$ gives the code $Q|\xi$ for the system strictly below $\xi$. Define a new predicate on $V_a$ by
$$
                         Q_\xi=f_\xi(Q|\xi).
$$

**Proposition.** This is the code of a system at $a$ with elementary endpoint maps. It agrees with $Q$ on all lengths and transitions below $\xi$, and its endpoint maps there are the original $f_\eta$. Moreover
$$
 \bigcup_{\eta\in T\cap\xi}\operatorname{ran}(f_\eta)
              \subseteq L_{Q_\xi}\subsetneq L_Q,\qquad
             Q_\xi\in L_Q,\quad \beta(L_{Q_\xi})<\beta(L_Q).
$$
If $T\cap\xi$ is stationary in $\xi$, the new system has stationary lengths.

**Proof.** At $\xi$ the system $Q|\xi$ already has endpoint maps $t_{\eta\xi}$ for $\eta\in T\cap\xi$. Each of their values is given by the union of the corresponding later transition values below $\xi$. Thus the single relation enumerating sections in Omission defines all these values over $S_\xi$ from the code. The assertion that the code gives commuting elementary maps strictly below the endpoint is first order there, since all the smaller structures and satisfaction tests belong to the open rank. Unboundedness and stationarity of the lengths can also be tested there, since every club is available.

To justify elementarity at the endpoint, fix a formula $\varphi$ individually. In $S_\xi$ one can assert for all earlier lengths $\eta$ and all tuples from $S_\eta$ that $\varphi$ holds in $S_\eta$ exactly when $\varphi$ holds of the corresponding sections in the ambient structure. This uses the formula itself on the ambient side. It holds by the maps $t_{\eta\xi}$. Transfer by $f_\xi$ and repeat for each formula. This gives elementary endpoint maps for $Q_\xi$ without invoking a truth predicate for the ambient structure. The maps fix the open rank at their source and send the source height to $a$, by the same transfer.

The initial and transferred codes agree below $\xi$ by pointwise fixation. For an earlier index and argument $(\eta,X)$ both are fixed by $f_\xi$, so the new section there is
$$
                        f_\xi(t_{\eta\xi}(X))=f_\eta(X).
$$
Every section at any index of $Q_\xi$ belongs to $L_Q$ by separation there, using $Q_\xi\in L_Q$ and parameters in $V_a$. The strict rank inequality follows from Omission, and gives strict inclusion. $\square$

## 2. Consequences for choosing a system

Write $I=\{\xi\in T:\sup(T\cap\xi)=\xi\}$. For $\xi<\zeta$ in $I$, $Q_\xi\in\operatorname{ran}(f_\xi)\subseteq L_{Q_\zeta}$. In particular
$$
           \beta(L_{Q_\xi})<\beta(L_{Q_\zeta})<\beta(L_Q).
$$
If $I$ is unbounded, the systems $Q_\xi$ have increasing limits whose union is $L_Q$, so the displayed ranks are cofinal in $\beta(L_Q)$ and $\operatorname{cf}(\beta(L_Q))=a$. Any prescribed fewer than $a$ members of $L_Q$ occur together in one of these smaller limits. The same holds for fewer than $a$ prescribed earlier maps, which are retained pointwise as maps. Oldness of $Q$ implies oldness of every $Q_\xi$.

For stationary lengths one must distinguish accumulation from stationary reflection. If $T$ belongs to a normal measure $\mu$ on $a$, then
$$
                \{\xi\in T:T\cap\xi\text{ stationary in }\xi\}\in\mu .
$$
Evaluate at $a$ in the normal ultrapower, which has the correct clubs and sees the stationarity of $T$. Thus in this case the smaller systems can also be taken stationary, cofinally through the same ranks. We have not preserved membership of their lengths in a normal measure.

For example, fix a list of fewer than $a$ required elements of the limit, and minimize $\beta$ among stationary systems with endpoint maps meeting this requirement, if any exist. One may also require oldness throughout if such a system exists. Above a bound capturing the list, the minimizing set of lengths has **no** $\xi$ in itself at which it reflects stationarily. In particular it belongs to no normal measure on $a$. Minimizing among merely unbounded systems with endpoint maps instead leaves no points of $I$ above that bound. The descent supplies no implication that a non-old system has an old descendant.

## 3. What the limit can see about its lengths

Every unbounded $A\subseteq a$ in $L_Q$ has $A\cap\xi$ unbounded in $\xi$ for **all sufficiently late** $\xi\in T$. Indeed put $A$ in one range. All later ranges contain it, and its preimage there is $A\cap\xi$ by fixation. Transfer unboundedness downwards. Thus every club in $L_Q$ contains a tail of $T$.

It follows that **no unbounded subset of $T$ belongs to $L_Q$**. Otherwise $T\cap\xi$ would be unbounded in every sufficiently late $\xi\in T$, contradicted by taking a successor in the increasing enumeration of $T$. In particular if the endpoint ranges collectively contain all old subsets of $a$, then no unbounded subset of the lengths is old. This strengthens the obstruction for systems prescribed to cover the old family in [Omission](omission.md). In this case the obstruction is already present in the lengths alone.

