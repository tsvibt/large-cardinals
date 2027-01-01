> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-answer-set/tower.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# The coherent tower carries both models and preserves bounded truth

Assume $P_*(a,b)$ with $a$ supercompact. Use $X=N_a[g]$, $Y=N_b[G]$ and $D=W\cap Y$ of [Coherence](../normal-cut/coherence.md). Write $J:V\to Q$ for the direct limit of the proper projections $W|\theta$, $a\le\theta<b$. Let $\iota(t)$ be the least inaccessible strictly above $t$.

**Theorem.** The choice in Coherence can be made with all its conclusions and, simultaneously,
$$
 J(a)=b,\qquad J(X)=Y,\qquad J(B_a)=B_b,\qquad
 J(N_a)=N_b,\qquad J(g)=G.
$$
There is an elementary map
$$
        k:(V_{\iota(b)^Q})^Q\longrightarrow V_{\iota(b)}
$$
fixing $b$, $V_b$ pointwise and each member of $(H_{b^+})^Q$. In particular
$$
                    (H_{b^+})^Q\prec H_{b^+}.
$$
Here $(H_{b^+})^Q$ uses the successor computed in $Q$. We do not identify the two successor cardinals or the two least inaccessibles. The proof avoids using full satisfaction for $V_{s(b)}$ inside that rank. See also [Seed §§1–2](seed.md) for the parallel construction using the seed ultrapower of $Y$.

## 1. A set-sized requirement

At endpoints $p<t$ take a coherent system $\mathcal U=(U_\theta:p\le\theta<t)$ of normal fine $p$-complete measures on $\mathcal P_p(\theta)$. Assume $p,t$ inaccessible, $\iota(p)<t$ and $\iota(t)<s(t)$. Use all pairs $(\theta,f)$ where
$$
                f:\mathcal P_p(\theta)\longrightarrow V_{\iota(p)} .
$$
To compare two representatives, move both to their larger support $\rho$ by intersections and test equality or membership modulo $U_\rho$. Require that the quotient is well-founded and extensional. Let $T$ be its transitive collapse, and write $c(z)$ for the collapse value of a constant representative with value $z\in V_{\iota(p)}$.

Add the requirements
$$
 c(p)=t,\qquad \exists k:T\to V_{\iota(t)}\text{ elementary fixing }t
                     \text{ and fixing }V_t\text{ pointwise}.
$$
This includes $V_t\subseteq T$. Individual equations $c(z)=z'$ with specified arguments and values may be included. The representative family has size $t$ by inaccessibility. All the constructions, the map and satisfaction for its two set structures fit in $V_{s(t)}$. Well-foundedness of the quotient and all checks agree with the ambient universe. The least inaccessible bound is available at $t=a,b$ since each has unboundedly many inaccessibles below it and $V_t\prec V_{s(t)}$. At the lower endpoint $r$ used below, $\iota(r)<a$ follows from measurability of $a$.

If the full tower limit $J_{\mathcal U}:V\to Q_{\mathcal U}$ exists, $T$ is exactly
$$
       (V_{J_{\mathcal U}(\iota(p))})^{Q_{\mathcal U}},\qquad
       c(z)=J_{\mathcal U}(z).
$$
Indeed membership in the constant representative for $V_{\iota(p)}$ says that a representative takes values in this rank almost everywhere. Changing it elsewhere yields one of the displayed functions. Transitivity of the rank gives all predecessors as well. If $c(p)=t$, the displayed height is $\iota(t)^{Q_{\mathcal U}}$.

## 2. The lower witness

As in Coherence §2 choose the source generic $g$ first. When selecting the original covering $H$ with open map $h:V_a\to V_b$, require it to hit
$$
                   (X,B_a,N_a,g)=h(Z,B^0,N^0,g^0).
$$
The tuple belongs to $V_b$ since it has hereditary size at most $a$. Write $r=\operatorname{crit}(h)$, so $h(r)=a$. The preimages have hereditary size at most $r$ by elementarity and hence are in $V_{\iota(r)}$. Use the auxiliary lift $l_0$ of Coherence and its seed at $h\,''a$. Its trace on $X$ has proper projections
$$
            U_\theta=\{A\subseteq\mathcal P_r(\theta):
                        h\,''\theta\in h(A)\}\qquad(r\le\theta<a).
$$
Every full extension of this trace keeps these projections. Indeed the test by intersection with $\theta$ belongs to $X$ for every indicated $A$.

For this system the evaluations
$$
                (\theta,f)\longmapsto h(f)(h\,''\theta)
$$
give an elementary image of the quotient in $V_{\iota(a)}$. Here $h(\iota(r))=\iota(a)$ by correctness of the open ranks. At a common support, membership and equality follow by the seed test. For any formula the same test uses truth in $V_{\iota(r)}$ on the pointwise values of the representatives. Its image uses truth in $V_{\iota(a)}$. When an existential formula holds at the evaluations, choose witnesses pointwise at the lower support with a default elsewhere. This proves elementarity of the range $K$ by the witness criterion. In particular the quotient is well-founded and extensional, with inverse collapse $k:T\to K$.

The range contains $a=h(r)$ and all ordinals $\alpha<a$, using $\operatorname{otp}(h\,''\theta\cap h(\alpha))$ for $\theta>\alpha$. It is closed under sequences of length $\xi<a$. Move a list of representatives to one support $\theta>\xi$, apply $h$ to the list of functions, and read the indices in $h\,''\xi$ in their increasing order, evaluating at $h\,''\theta$. The latter seed belongs to $K$ by the identity representative and $h\,''\xi$ is obtained by intersection with $h(\xi)$. All lists used downstairs belong to $V_a$ by regularity. This proves the closure inside the elementary range. Consequently $V_a\subseteq K$ by induction on rank, using that each set of rank below $a$ has size less than $a$. The collapse fixes $a$ and $V_a$ pointwise.

The range contains $X,B_a,N_a,g$ by the four constant representatives. Each has hereditary size at most $a$. Whenever $z\in K$ has this bound, an enumeration in $K$ of the transitive closure of $\{z\}$ by $a$ puts that whole transitive closure inside $K$, since $a\subseteq K$. Thus these four objects are fixed by collapse. This proves the additional lower equations
$$
               c(Z)=X,\quad c(B^0)=B_a,\quad
               c(N^0)=N_a,\quad c(g^0)=g .
$$

## 3. Transfer and correctness

In the existence statement of Coherence §3, include §1 and the four equations of §2 for the proper projections of the witnessing full measure. The lower assertions have just been verified for the same source generic and seed extension used there. The parameters on the left are the four bounded preimages. On the right, $N_t$ is defined from $t,B_t$ as in [Lifting](../normality/lifting.md), and the generic and its extension are the **quantified witnesses** of that existence statement. In particular we do not pass $g$ or $X$ as old parameters at $a$.

Higher truth along the same $H$ gives the upper assertion. The four left arguments become $X,B_a,N_a,g$. The right values become the new witnesses $Y,B_b,N_b,G$. The direct limit of the upper proper projections is well-founded by Coherence §4 using the full normal cut. Section 1 identifies $c$ with the restriction of $J$ and gives the equations and elementary map.

For $z\in(H_{b^+})^Q$, a surjection in $Q$ from $b$ onto the transitive closure of $\{z\}$ belongs to the domain rank of $k$. Since $k$ fixes every ordinal through $b$, the image of that transitive closure is pointwise the range of $k$ on it. Induction on membership gives $k(z)=z$. Relativize elementarity to hereditary size at most $b$ to obtain the elementary inclusion. In particular every $Q$-subset of $V_b$ is fixed since $|V_b|^Q=b$.

The restriction $J|X:X\to Y$ itself belongs to $Y$. Indeed $X\in V_b$, the values lie in $Y$, and the graph is obtained from fewer than $b$ elements of $Y$ by its short closure. This map has critical point $a$. It is distinct from the covering lifts of Coherence (1), whose critical points move to $a$.

## 4. Consequences for the answer set

For any vector $\vec C$ as in [Answers](../normal-cut/answers.md), the answer computed using this trace is
$$
                              C=J(\vec C)(a).
$$
For $u\in\mathcal P_a(b)$ choose $a<\theta<b$ above its supremum. Its test uses only $z=t\cap\theta$, the ordinal $z\cap a$ and the positions $\operatorname{otp}(z\cap\xi)$ for $\xi\in u$. Evaluate that bounded test in the limit at $J\,''\theta$. The base index is $a$ and the positions recover $u$ because $J(u)=J\,''u$. This proves the formula.

Thus $C\in(H_{b^+})^Q$. Weak stationarity of $C$ in $Q$ follows by elementarity from the chosen vector and the concentration of the base distribution on inaccessible indices. It now holds **externally** by the elementary inclusion, since every test on $b$ has hereditary size at most $b$. If the lower vector is chosen large in every normal fine complete measure at its respective pair, the corresponding universal assertion also transfers externally. For this use the elementary map on the larger rank, which contains all measures and the tests for them on each side. It fixes the parameter $C$.

Likewise the existence of an $N_b$-generic $G'$ with $C\in N_b[G']$ has the same answer in $Q$ and $V$, using the fixed parameters $C,N_b,B_b,b$. One may test genericity and name evaluation in the two inaccessible ranks. This agreement does not give a positive answer. In particular $Y\in Q$ and $C\in Q$ leave open the required membership of $C$ in a generic model.

## 5. A proper elementary inclusion common to the generic ultrapowers

Take any $N_b$-generic $G'$ and witness $W_{G'}$ to admissibility of this same old trace $D^0$. Put $Y'=N_b[G']$ and use
$$
            i':Y'\longrightarrow Z'=\operatorname{Ult}(Y',W_{G'}\cap Y')
$$
as in [Seed §1](seed.md). Then
$$
    (H_{b^+})^Q\prec (H_{b^+})^{Z'},\qquad
    (H_{b^+})^Q\in (H_{b^+})^{Z'} .
$$
In particular the inclusion is proper. Both the full tower of proper projections and $D^0$ belong to $(H_{b^+})^{Z'}$.

To see this, $[\mathrm{id}]=i'\,''b$ and $i'(a)=b$. For any transitive set $E\in Y'$ of size $b$ in $Y'$, take a bijection $w:b\to E$ there. The pointwise image $i'(w)\,''[\mathrm{id}]=i'\,''E$ belongs to $Z'$. The inverse of its transitive collapse is $i'|E$, which therefore belongs to $Z'$ too. Apply this to $V_b$ and $B_b$, both transitive and of the required size. In particular $V_b^{Z'}=V_b$. Evaluating the images of old predicates at $[\mathrm{id}]$ gives $D^0$ inside $Z'$. Each proper projection $U_\theta=W|\theta$ is recovered there by
$$
           A\in U_\theta\quad\Longleftrightarrow\quad
                     i'\,''\theta\in i'(A)
             \qquad(A\subseteq\mathcal P_a(\theta)).
$$
Indeed these tests by bounded intersection are old and common to every witness. This recovers the whole sequence in $Z'$. It and $D^0$ have hereditary size at most $b$ there, using $|V_b|=b$ and the recovered bijection type of $B_b$ via $[\mathrm{id}]$. More explicitly $B_b$ is a family of subsets of $V_b$ of size $b$ in $Z'$ by collapsing $i'\,''B_b$ and using the enumeration indexed by the order type of $[\mathrm{id}]$.

All individual representatives of §1 at $(a,b)$ lie in $V_b$. The quotient and its collapse $T$ can thus be computed in $Z'$, where $T$ has cardinality $b$. The comparison
$$
           T\longrightarrow (V_{i'(\iota(a))})^{Z'},\qquad
           [\theta,f]\longmapsto i'(f)(i'\,''\theta)
$$
is elementary by the bounded seed calculation of §2, since $Y'$ computes $V_{\iota(a)}$ correctly. As there, it fixes $b$ and all smaller ordinals. Therefore it fixes $(H_{b^+})^Q$ pointwise. The target height is $\iota(b)^{Z'}$ by elementarity. Relativizing the comparison to hereditary size at most $b$ yields the asserted elementary inclusion. Its left side is definable from $T,b$ in $Z'$ by set satisfaction, giving the membership assertion as well.

This distinction matters for capture. Reconstructing the proper projections in a **seed ultrapower** is automatic here. Recovering them in the chosen generic model $Y$ itself is ruled out by [Answers §4](../normal-cut/answers.md).

## 6. Two maps into the chosen seed ultrapower

Now use $i:Y\to Z$ for the chosen trace $D$. The comparison of §5 sends $J(z)$ to $i(z)$ for $z\in V_{\iota(a)}$, fixing $J(z)$ for $z\in H_{a^+}$. Thus $u=J|X=i|X$ belongs to $Y$. Put
$$
                       v=i(u):Y\longrightarrow Z .
$$
This map belongs to $Z$ and is elementary. For each fixed formula, $Y$ satisfies that truth in $X$ on a tuple agrees with the formula on its $u$-image in the ambient model. Apply $i$ to this statement, using $i(X)=Y$. We obtain
$$
             \operatorname{crit}(v)=b,\qquad v(b)=i(b),\qquad
             v(i(x))=i(i(x))\quad(x\in X).
$$
In particular $v$ and $i$ agree on $B_b,G,P_b$ as individual arguments. Exactly the arguments in $u\,''X$ give agreement. Indeed $i(y)\in\operatorname{ran}(v)=i(\operatorname{ran}(u))$ implies $y\in\operatorname{ran}(u)$.

For the ground models, $i(N_a)=N_b$ while $v(N_a)=N_a$. Neither $i(N_b)$ nor $v(N_b)$ is a set evaluation, since $N_b$ has the height of $Y$ and is not an element of $Y$. On their common domain $N_b\subseteq Y$ the two restrictions agree exactly on $u\,''N_a$, since $u(x)\in N_b$ iff $x\in N_a$ for $x\in X$. In particular $v|N_b=i(u|N_a)$ is a set in $Z$.

Finally put $\nu=\{A\subseteq a:a\in J(A)\}$. The normal measure on $b$ derived from $v$ on the algebra of $Y$ is the restriction of the actual normal measure $k(J(\nu))$. Indeed $\nu\in V_b$ and $Y$ computes $\nu\cap X$ on subsets of $a$ by testing $a\in u(A)$. Applying $i$ gives the $v$-test on subsets of $b$ in $Y$ as membership in $i(\nu)$. Each such subset is in $(H_{b^+})^Q$ because $Y=J(X)$ has hereditary size $b$ there. Both comparisons, from §5 into $Z$ and from §3 into the ambient rank, fix it and carry $J(\nu)$ to $i(\nu)$ and $k(J(\nu))$, respectively. This proves the restriction claim.
