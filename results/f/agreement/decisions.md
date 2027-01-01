> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement/decisions.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Pulling back bounded positive decisions

Work with [agreement](../bounded-reflection/agreement.md), including its rule for $\vec C$, and put
$$
  D_x=\{e_x\,''y:y\in C_{q_x}\}\qquad (x\in E).
$$
This gives a restriction on a forcing proof of failure, and a sufficient condition for the inclusion. I do not obtain the sufficient condition for the full successor collapse.

## 1. Old relations on positive demands

Say that a relation is old if it belongs to $X$. For any old downward closed
$$
  R\subseteq [\mathcal P_r(a)]^{<a}
  \qquad\text{with}\qquad [C]^{<a}\subseteq R,
$$
we have
$$
  \{x\in E:[D_x]^{<r}\subseteq R\}\in U_0.                     \tag{1}
$$
Indeed $j(D)(S)=\{j(y):y\in C\}$. A subfamily of size $<a$ is $j\,''d$ for some $d\in [C]^{<a}$. Now $d\in V_a$ and $j\,''d\subseteq j(d)\in j(R)$. This suffices by downward closure. All the target subfamilies are present by the rank bound. For a list of $<a$ such relations use the intersection, old by short sequence closure. This conclusion concerns simultaneous feasibility in each relation separately.

There is also a version with labels. Suppose $L\subseteq\mathcal P_r(a)\times a$ and a graph $K$ on $L$ are old. Suppose that for each $y\in C$ we can choose $i_y<a$ so the vertices $(y,i_y)$ form a clique. The choice can be external. Then for $U_0$-many $x\in E$ there is a choice $i_z\in x$ for $z\in D_x$ forming an $L$-clique in $K$. At $S$ take the vertices $(j(y),j(i_y))$. The choice function on the target belongs to $V_b$. The existential assertion transfers. This argument also allows an arbitrary old extra requirement on each single vertex provided the actual choices satisfy it.

## 2. Applying the test to forcing

Consider an intermediate ground $M$ and extension $M[G]$ with unchanged $V_a$, and $\mathcal P(V_a)^M\subseteq X$, as for the direct limit with the family $B_a$ in [truth §4](../columns-and-reflection/F-truth-above-the-image.md). It is enough that the objects of bounded rank used here, including $C$, are present in the extension, and that further forcing leaves them and all local reflection tests unchanged. Take $\dot C$ naming $C$ and suppose $p_0\in G$ forces that $\dot C$ has no weak reflection at any $x\in I$. Strengthen $p_0$ in $G$ to force that the open rank at $a$ is unchanged, using the truth lemma. This is the case to rule out under $\neg W(r,a)$. No map on the whole forcing is assumed.

For $p\in G$ below $p_0$ let
$$
 R_p=\{d\in [\mathcal P_r(a)]^{<a}:\exists u\le p\,
                               u\Vdash\check d\subseteq\dot C\}.
$$
All bounded demands are in $V_a$. By Separation with the forcing relation in $M$, $R_p$ is old, even if the rank of $p$ or $\dot C$ is high. By the truth lemma and directedness, $[C]^{<a}\subseteq R_p$. But for every $x\in E$ we have $D_x\notin R_p$. Indeed $D_x$ reflects on $x$ by the enumeration argument of agreement §3, and this assertion uses only $V_a$ and is preserved. Hence by (1), in every such cone, $U_0$-many $x$ give a demand of size exactly $r$ that is impossible although all its subfamilies of size $<r$ are possible. Here $|D_x|\le r$ by inaccessibility of $r$. Mere closure of the forcing under descending sequences need not give closure of this projected relation.

## 3. When labels suffice

Suppose that in $M$ we have a partial family of conditions
$$
        (p_{y,i}:(y,i)\in L),\qquad L\subseteq\mathcal P_r(a)\times a,
$$
all below $p_0$, with $p_{y,i}\Vdash\check y\in\dot C$. Require that every subfamily indexed by a set of vertices of size $<a$ with pairwise compatible conditions has a common extension in $M$. This holds for partial functions of size $<a$ ordered by extension when the union remains a condition. In a choiceless ground one must check this size assertion, or use conditions that are initial segments of sequences, where the union is bounded by regularity.

**Claim.** Such a family cannot cover the positives, in the sense that for every $y\in C$ some $p_{y,i}\in G$.

Indeed $L$ and the pairwise compatibility graph belong to $\mathcal P(V_a)^M$. If the family covers, use generic directedness and the labelled test in §1. For some $x\in E$ obtain a clique with one vertex for each $z\in D_x$. This bounded set of vertices lies in $V_a$, hence in $M$. A common extension forces $\check D_x\subseteq\dot C$, a contradiction. The covering condition can even be relaxed to the existence of a pairwise compatible choice, without membership in $G$.

Thus an old indexed list of at most $a$ possible deciding conditions per positive, with the stated union property, would suffice for the agreement conclusion. An enumeration of all conditions in a later extension gives no such result. The compatibility graph for that enumeration would need to be old. The problem left by this method is to retain the old graph while accommodating decisions involving high-rank collapse values.

## 4. Predicate labels

For the maps of [lifting §1](../normality/lifting.md), the labels $i$ may instead range over $B_a$. One needs $L$ and $K$ in $X$, or merely definitions of both over $V_{s(a)}$ using $a,B_a$ and finitely many parameters in $B_a$. In the latter case use the higher truth comparison with $H:B_a\to B_b$ directly. Omit the requirement $i_z\in x$ and use the target labels $H(i_y)$. The whole labelled target clique is in $V_{s(b)}$, and $S$ witnesses the transferred existence of a reflecting demand with a clique. For this version one may omit (2) of agreement §2 from the definition of $E$, avoiding the use of $w$ as a parameter. The reflection argument only needs $q_x$ to exist and be inaccessible.

In the forcing application when the family of conditions indexed by these labels belongs to $M$, the resulting source clique of size $r$ is still in $M$. Enumerate it in the ambient universe and use short sequence coding in $B_a=\mathcal P(V_a)^M$ for its labels, and $V_a$ for the list of underlying demands. Thus the same union argument applies. An arbitrary ground relation on $B_a$ is of higher type than a subset of $V_a$, so membership of the compatibility graph in $X$ or the indicated definability requires a separate proof.
