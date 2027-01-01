> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-answer-set/outer.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Generic capture in outer models

The omission test of [Hulls §3](hulls.md) also restricts attempts to supply the generic by forcing. One stationary set of ground cuts suffices to obstruct all the indicated captures. Even a generic added by forcing has ground initial segments, since its conditions belong to the fixed ground poset.

Work first in the ground universe $V$. Use $a<b$, $N=N_b$, $P=P_b$, the enumeration $e:b\to N$ and the collapses $c_\gamma:E_\gamma\cong N_\gamma^*$ of [Hulls §1](hulls.md). Fix a family $\langle C_i:i<b\rangle$ as in Hulls §3, with repetitions allowed. No $N[G]$ in $V$ has a nonreflecting superset of any $C_i$ on $\mathcal P_a(b)$. Under $\neg W(a,b)$ we may take all answers for a fixed admissible trace and all choices of lower families.

Let $S$ consist of the inaccessible cuts satisfying Hulls (1) and (4). Thus for $\gamma\in S$, $i<\gamma$, and **every ground** $N_\gamma^*$-generic $g$ on $c_\gamma(P)$, any member of $N_\gamma^*[g]$ between $C_i\cap\mathcal P_a(\gamma)$ and $\mathcal P_a(\gamma)$ reflects weakly at a point of order type $a$. This $S$ is stationary in $V$ and belongs to every ground normal measure on $b$.

## 1. Preservation of a single stationary set suffices

Let $U$ be an outer model with the same ordinals, in which $b$ remains a regular cardinal and $S$ is stationary. All ground objects above, including the forcing and the models, stay fixed.

**Theorem.** For any $N$-generic $G\subseteq P$ in $U$, any $i<b$ and any $A\in N[G]$ with $C_i\subseteq A$ and $N[G]\models A\subseteq\mathcal P_a(b)$, the model $N[G]$ sees a weak reflecting point for $A$. In fact there is a ground point $x\in[b]^{\operatorname{otp}=a}$ where $A\cap\mathcal P_a(x)^V$ belongs to $V$ and is weakly stationary there in $V$. In particular, when $C_i$ is a ground nonreflecting answer, $C_i\notin N[G]$.

**Proof.** Take a name $\tau\in N$ for $A$. In $U$ take a club of $\gamma<b$ above $i$ and the index of $\tau$ on which every dense set $D\in E_\gamma$ of $P$ belonging to $N$ is met by $G\cap E_\gamma$. For this close under the function on indices choosing, at each such $D$, the index of a condition in $G\cap D$. Here density is computed in $N$. Take $\gamma$ also in $S$.

Every condition in $E_\gamma\cap P$ has length below $\gamma$, by elementarity and $E_\gamma\cap b=\gamma$. Take $p\in G$ of length at least $\gamma$, using the dense length requirement in $N$. Then
$$
                  G\cap E_\gamma
                    =\{q\in E_\gamma\cap P:p\le q\}\in V.
$$
This uses the end-extension order and $p\in P^V$. In particular the argument needs no general preservation of $\gamma$-sequences. Its collapse $g=c_\gamma\,''(G\cap E_\gamma)$ is a ground filter, since the conditions form a chain. It is generic over $N_\gamma^*$ by the club requirement and elementarity of the inverse collapse. That inverse collapse lifts to an elementary map
$$
                 N_\gamma^*[g]\longrightarrow N[G]
$$
taking $a,\gamma,c_\gamma(\tau)^g$ to $a,b,A$, respectively. It fixes the ground $V_\gamma$ pointwise. All the small subsets of $\gamma$ from $V$ lie in $V_\gamma$ by regularity, and the transitive lower extension in $V$ computes their space correctly. Consequently
$$
                c_\gamma(\tau)^g=A\cap\mathcal P_a(\gamma)^V.
$$
This ground set contains $C_i\cap\mathcal P_a(\gamma)^V$. By the choice of $S$ it reflects in $V$ at some $x\subseteq\gamma$ of order type $a$. The lower extension sees this too, since $x$ and every individual test on $x$ are in the ground $V_\gamma$. The lift fixes $x$ and carries this reflection assertion to $N[G]$. The same $x$ gives the ground trace in the theorem. $\square$

This rules out even a superset with excluding **ground** tests on every ground point. It also rules out external nonreflecting supersets when the outer model has no new bounded subsets of $b$, since then the ground reflection computation on $x$ persists. If arbitrary new bounded tests are allowed, the assertion about reflection in $N[G]$ and the assertion about the ground trace are the conclusions proved here. Exact capture of a ground nonreflecting answer is excluded without that extra preservation hypothesis.

In particular $b$-cc forcing cannot supply such a generic, since it preserves stationarity at the regular cardinal $b$. The same obstruction applies if a ground normal measure on $b$ extends to a normal measure on $b$ in $U$. Thus an outer model with $b$ still regular which first captures one of the ground nonreflecting answers must add a club disjoint from $S$.

## 2. A direct argument for closed forcing

There is also a direct argument independent of the hulls. Suppose a forcing $Q$ is $<b$-closed in $V$ and a condition forces that a name $\dot G$ is an $N$-generic whose extension contains a nonreflecting superset of a ground $C_i$. We may work with internal nonreflection in $N[\dot G]$. This also suffices for external nonreflection here because $Q$ adds no bounded subsets of $b$ and the small extension contains the ground $V_b$.

Strengthen the condition to fix $i$, a $P$-name $\tau\in N$ for the superset, and $p\in P$ forced to be in $\dot G$ which forces over $N$ that $\tau$ is a nonreflecting subset of $\mathcal P_a(b)$. Such a $p$ is supplied by the truth lemma inside the outer universe. The forcing relation for the fixed ground model is absolute.

In $V$ list the dense sets of $P$ in $N$ together with the sets
$$
               D_u=\{q\in P:q\Vdash_N\check u\in\tau\}
                         \qquad (u\in C_i).
$$
The latter need not be dense. The strengthened condition forces $\dot G$ to meet every listed set by the truth lemma. There are at most $b$ requirements.

Recursively through the list strengthen the $Q$-condition and choose conditions of $P$ starting from $p$, each extending all the preceding ones, so that the next chosen condition is forced into $\dot G$ and meets the next requirement. For a dense set that is not open, it suffices to extend some condition in that set which is forced into $\dot G$. More explicitly, first strengthen in $Q$ to decide a witness in the required intersection. Then decide a member of $\dot G$ extending this witness and all the earlier chosen conditions. Such a member exists by the length requirements, since the earlier lengths form a ground list of length below $b$. At limits below $b$ take lower bounds in $Q$. There is no demand for a final lower bound.

The chosen $P$-conditions generate a ground generic meeting all the requirements and containing $p$. It realizes a nonreflecting superset of $C_i$ already in $V$, a contradiction. The same recursion for exact capture uses positive and negative membership requirements. No large cardinal property of $b$ beyond the size and regularity bounds used in the construction is needed for this argument.

Finally, if $V\subset U$ has the $b$-approximation property, then every such $G$ already belongs to $V$. For any ground $T\subseteq P$ of ground size less than $b$, the lengths in $T$ are bounded below $b$. One sufficiently long condition of $G$ determines $G\cap T$ in $V$, so approximation applies to $G\subseteq P$. This last observation does not use a stationary set.
