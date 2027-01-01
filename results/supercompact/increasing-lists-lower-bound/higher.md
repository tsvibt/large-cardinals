> **Provenance.** Imported 2026-12-31. Source: branch cardinals/deletion-supercompact, commit 4cc61ff2e11b, path jobs/2026-12-31-deletion-supercompact/higher.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A gap test for extending the lower bound

31 December 2026 · Paper argument. This uses the ZFC rank scheme in [choice.md](choice.md) conditionally on its hypotheses.

Suppose $j:V_{\sigma+\omega}\to V_{\sigma'+\omega}$ has critical point $\kappa$ and $j(\kappa)>\sigma$. For every $\kappa<\gamma<\sigma$, the restriction to $V_\gamma$ witnesses the assertion $E(\kappa,\gamma)$ that there is an elementary embedding from $V_\gamma$ to some $V_\beta$ with critical point $\kappa$ sent above $\gamma$.

* If $\kappa<\delta\le\sigma$ and $V_\delta\prec_{\Sigma_2}V$, then $V_\delta$ sees $E(\kappa,\gamma)$ for **every** $\kappa<\gamma<\delta$. Indeed $E$ is $\Sigma_2$. Existentially supply the ranks with their hierarchy sequences, the map, the satisfaction tables and the auxiliary finite string and assignment sets. Correct power sets require a universal unbounded test. The recursion tests are bounded once the relevant sets are supplied. At a $\Sigma_2$-correct ordinal the hierarchy is actual and finite overhead is available. Thus if $V_\delta$ satisfies ZFC we have an actual rank model of extendibility. Without that additional requirement this argument by itself only gives the reflected embedding assertions. The next paragraph gives a different sufficient condition.
* Even without correctness, it suffices that $\kappa<\delta\le\sigma$ be strong through $\sigma'+\omega$, meaning there is $i:V\to M$ with critical point $\delta$, $i(\delta)>\sigma'+\omega$ and $V_{\sigma'+\omega}\subseteq M$. For each $\gamma$ as above below $\delta$, the restriction of $j$ belongs to $M$ and both ranks are actual there. Hence $M$ sees an $E$ witness with target height below $i(\delta)$. Reflect by $i$ fixing $\kappa,\gamma$. We get an actual witness of target height below $\delta$, so $V_\delta$ models ZFC with $\kappa$ extendible. In particular a globally supercompact cardinal in this interval suffices. The local supercompacts in $V_\sigma$ do not supply the indicated strength.


A specific unresolved step in the finite proof is to make one of the intermediate critical points genuinely supercompact in the common ambient rank. Write $S<R<T<U$ for columns as in [the earlier rank scheme](../../unf/copying-jumps/UNF-higher.md), and $m=c_S,n=c_R$. At the comparison with $J=f(S,U,q+1)$ we have $m<n<Jm$, with the height at $Jm$ correct in the common ambient rank to any preassigned finite complexity. It would suffice to prove W at the height of $n$ in the interpretation at $Jm$ while retaining a still later point below the source height. Correctness at $Jm$ would transfer W to the ambient universe, and the small collapse would yield the global supercompact in the gap.

The direct attempt to splice these columns fails. Coherence gives
$$
 A(f(R,U,q))<e(R,U)n<e(R,U)e(S,R)m=Jm.
$$
Indeed $n$ lies below the first moved image of the incoming arrow from $S$ to $R$ in the standard construction. Thus a jump with critical point $Jm$ fixes the domain and first moved image of the incoming $R$ arrow. Copying the arrow by that jump cannot raise its domain past $U$. An overlapping array argument would have to replace this incoming arrow or avoid this domain requirement. No such construction is proved here.
