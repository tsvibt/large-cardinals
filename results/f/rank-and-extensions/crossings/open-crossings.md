> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/open-crossings.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Crossing edges without consecutive pairs

28 December 2026 · Paper proof · [Noncrossing histories][N] · [Single maps][I]

## 1. Result

Use $D^-(\kappa,\lambda,\nu)$ and the notation of [N §§1–3][N]. The graphs below are on all marks **except** a terminal extra mark. Each required edge $(a,b)$ gets all later third marks $c$, together with the full-domain test at every still later mark. We construct the rank histories themselves, with the same families, bounds and elementary substructures as in [N]. Thus [I §3.1][I] gives the corresponding finite table.

The following operation may be interleaved with the earlier operations of adjoining the outer edge and concatenating at a common endpoint.

**Copy an earlier source.** Suppose the graph $G$ on $0,\ldots,m$ is constructible and $0<j<m$. Suppose there is an increasing path from $j$ to $m$ in $G$. Append $m+1$ with just the new edge $(j,m+1)$, retaining all of $G$. One can also omit any edges afterwards.

For instance take a triangle on $0,1,2$. Copy source 1 and then adjoin the outer edge. This realizes **all** edges on $0,1,2,3$ except $(2,3)$. Edges $(0,2),(1,3)$ cross. Applying the operation repeatedly at 1, and adjoining outer edges, gives two arbitrarily long fans with quadratically many crossings. Sections 4–7 give **arbitrarily many pairwise crossing edges** by reserving later sources.

These constructions give restricted rank configurations. In particular the two fans do not give all consecutive edges. The [path obstruction](crossing.md) explains why one cannot add those edges to a crossing in this rank method at the least endpoint.

## 2. Universal extension at a specified vertex

The induction property of constructibility for $G$ is exactly [N (4)][N], with the same parameters $p$ encoding earlier histories and prescriptions for the edges into the first vertex. The witnesses are eventually available in every cut at sufficiently high threshold. We recall some details to keep track of varying cuts.

A cut has a graph $U:V_R\to V_D$ from a $D^-$ witness with critical point $\kappa$ and images $\lambda,\nu$, where $V_R\prec V_\nu$. Both ranks satisfy ZFC. The cut also comes with a smaller restriction $H:V_{R_0}\to V_{D_0}$ having $V_{R_0}\prec V_\nu$, with $H\in V_D$ and $\lambda<R_0<R<\nu<D_0<D$. Write $\mu$ for the derived measure at $\kappa$ and $W=U(\mu)$ for the normal measure at $\lambda$. By [N §2][N] the following hold.

* Any bounded set of requests $P_w(\kappa,\lambda,\nu)$ for $w<\lambda$ is satisfied in every sufficiently high cut. Here $P_w$ asks for cofinal source heights at a fixed value of the image of $w$.
* For any fixed formula true at $\kappa$ in $V_D$, with other parameters in the range of $U$, the formula is true at $W$-almost all $z<\lambda$ there. This follows by taking the preimage of the parameters in the proof of [N (2)][N].
* For $p\in V_\lambda$ and any fixed formula $\phi$,
$$
 \{z<\lambda:V_\nu\models\phi(z,\lambda,p)\}\in W
 \quad\Longleftrightarrow\quad V_D\models\phi(\lambda,\nu,p).        \tag{1}
$$
* Once witnesses have been obtained in a least-target cut at a threshold, they persist in all cuts at larger thresholds, provided the relevant tests are upward absolute. In particular existing histories persist.

Fix a graph $G$ and a distinguished position $j$. At a variable point $z$ let $q\in V_z$ specify the history **strictly before** position $j$, together with any required edges to later vertices. Let $\chi(z,\lambda,q)$ say there is a history with this prefix and with $z$ at $j$, realizing $G$ on its specified vertices, with **all** those vertices below a terminal mark $\lambda$. The preceding history up to and including the last vertex of $G$ must have rank below $\lambda$. This is the usual history test with a fixed finite graph and exact prefix. The terminal mark has no incoming edges.

For every sufficiently high cut, for $W$-almost all $z$, the following holds in $V_D$ for every such $q\in V_z$.

> If $V_\nu\models\chi(z,\lambda,q)$ then one can extend the specified prefix, with $z$ still at $j$, realizing $G$ followed by $\lambda,\nu$, with edge $(z,\lambda)$ added. The history through $\lambda$ belongs to $V_\nu$.

To see this, first prove the universal implication at $\kappa$. For each of at most $\kappa$ parameters with true antecedent choose a witness in $V_\nu$. Choose an old unbounded supply of $t<\lambda$ with $P_0(t,\lambda,\nu)$ from a least-target cut, as in [N §4][N]. For each witness choose such a $t$ above **all** vertices of $G$ and all common image values at $\lambda$. Raise $\ell_\lambda$ above $t$, reselect the maps at $\lambda$, and raise $h_\lambda$ above their image suprema. Bound the resulting $\kappa$ many requests $P_{h_\lambda}(\kappa,\lambda,\nu)$ by regularity and increase the cut threshold.

In each such cut the new edge has the required family. For all older edges use [N §4][N] with critical point $t$. Thin each old family at $\lambda$ to a common substructure bound in $t$, then take its image as a set by a map for $(t,\lambda,\nu)$ with sufficiently high source. All the old vertices are fixed, and the new substructure bound at $\lambda$ is below $t<\ell_\lambda$. This gives the required families at $\nu$, where the final two cutoffs may now be selected. Transfer the whole universal implication from $\kappa$ by the second rule above. The witness chosen at $z$ may change the vertices strictly after $z$.

## 3. Bringing a specified source into the measure

Assume $G$ constructible as in §1. In a sufficiently high cut fix $p$ with the true antecedent of [N (4)][N]. Choose an old history for $G$ with positions $0,\ldots,m$ running from $\kappa$ to $\lambda$, followed by $\nu$. Write $x$ for its vertex at position $j$.

First $V_D$ sees a family with cofinal sources for $(x,\lambda,\nu)$. For a direct edge this is a stored family. For a longer path $x=x_0<x_1<\cdots<x_l=\lambda$ use the following induction. Start with the family for $(x_0,x_1,x_2)$. For $1\le i<l$ take a map for $(x_i,x_{i+1},x_{i+2})$ with source high enough to contain the previously obtained family for $(x_0,x_i,x_{i+1})$, where $x_{l+1}=\nu$. Its image is a family for $(x_0,x_{i+1},x_{i+2})$ with cofinal sources. At each nonfinal step all the new data fit inside the rank of the next mark. Indeed the new family belongs to the target rank of a chosen map and the stored history bounds its target below the next mark. At the first step the same bound holds for the stored starting family. Only cofinality of sources is needed along this auxiliary path.

Apply (1) to the last two stages $\lambda,\nu$ of the original history, using the retained prefix before $\lambda$ and the incoming edges into $\lambda$ as parameter. This gives in $V_\nu$ a history for $G$ with its last vertex replaced by $y<\lambda$, terminal mark $\lambda$ and all earlier vertices, including $x$, unchanged. Write $q$ for the prefix strictly before $x$ and its prescriptions. It has rank below $x$. Thus $V_\nu\models\chi(x,\lambda,q)$.

Choose $k:V_r\to V_s$ from the cofinal family for $(x,\lambda,\nu)$ with $r$ above the rank of this entire witness and its parameters. The history test is upward absolute on existing witnesses, and holds in $V_r$ since the families and graphs lie there, all individual tests are absolute, and the auxiliary substructures can be taken there by rank. Equivalently one can restrict $k$ to a source elementary in $V_\nu$ above the witness ranks, choosing this source first and then taking $r$ still higher. With $k(q)=q$ we get $V_s\models\chi(\lambda,\nu,q)$ and hence the same in $V_D$.

Apply (1) **again**, this time at position $j$. We get $W$-many $z$ with $V_\nu\models\chi(z,\lambda,q)$. Intersect with §2 and the tail where $q\in V_z$. This proves the required history, keeping the old prefix through the first point $\kappa$. Since this worked for each applicable $p$ and for every sufficiently high cut, the induction property is preserved.

## 4. Reserving later vertices

Now fix an integer $n\ge 1$. The main additional theorem is that under $D^-$ we can realize the graph with $n$ ordered sources followed by $n$ ordered targets, with an edge from each source to the corresponding target. All $\binom n2$ pairs of these edges cross. We can include the consecutive edges **among the sources** and keep the history property [N (4)][N]. This is stronger than merely adjoining disjoint copies of a graph with one crossing.

For convenience prepend an extra vertex at position 0. Use positions $1,\ldots,n$ for the sources, $n+1,\ldots,2n$ for the targets. Put $G_0$ equal to the consecutive path on $0,\ldots,n$, and let $G_i$ be $G_{i-1}$ with position $n+i$ appended and edge $(i,n+i)$ added. We will prove constructibility for $G_n$. The extra vertex can be dropped from the final rank witness.

We explain the additional transfer rule and the way to iterate it. Within a cut let $T=U(T_*)$, where $T_*$ is a relation on tuples of some fixed finite length from $\kappa$. Then $T$ is a relation on tuples from $\lambda$, and both parameters belong to $V_R$. For $p\in V_\lambda$ we have
$$
 \{z<\lambda:V_\nu\models\phi(z,\lambda,p,T)\}\in W
 \quad\Longleftrightarrow\quad V_D\models\phi(\lambda,\nu,p,U(T)).    \tag{2}
$$
For $p\in V_\kappa$ let $B_p=\{z<\kappa:V_\lambda\models\phi(z,\kappa,p,T_*)\}$. By $U$, $B_p\in\mu$ iff $V_\nu\models\phi(\kappa,\lambda,p,T)$. Since $V_R\prec V_\nu$, this is equivalent to the same formula in $V_R$. Transfer this universal equivalence over $p\in V_\kappa$ by $U$, treating $T_*,T$ as separate parameters.

For stage $i=1,\ldots,n$ use $\chi_i(z,\lambda,q,T)$ as in §2 with $G=G_{i-1}$ and $j=i$. Impose the additional condition that the tuple of vertices at $i+1,\ldots,n$ belongs to $T$. The parameter $q$ includes the history strictly before $i$ and any edge prescriptions. As before the last vertex of $G_{i-1}$ is **below** $\lambda$, which is the terminal mark here. A successful augmentation is a history for $G_i$ followed by $\nu$, with $\lambda$ at $n+i$, $z$ at $i$, the same earlier prefix and the tuple at $i+1,\ldots,n$ still in $T$. The history through $\lambda$ must be in $V_\nu$.

The universal augmentation assertion of §2 works with this additional condition, even with a relation $T$ varying from cut to cut, under two hypotheses.

* $T$ is in the range of the cut embedding.
* The relations increase by inclusion as the height of the full target rank increases.

Indeed for each possible $q\in V_\kappa$ whose antecedent can ever hold, select a witness at the **least** target height at which it holds. This same witness, with all later reserved positions kept, works in the antecedent in every cut where that $q$ applies. As in §2, choose the old supply point $t$ and adjust the two terminal bounds for each chosen witness. Uniformly bound the at most $\kappa$ resulting requests. The proof of §2 works unchanged, and the assertion transfers because $T$ is a parameter in the range. It also works if the relations are taken in a fixed finite number of nested cuts, increasing with the target of the outermost cut, and the augmentation conclusion is required in a specified inner cut. For this version the selected antecedent is always an assertion over $V_\nu$ about the tuple's membership in $T$, and the old supply and all new $P_{h_\lambda}$ requests are available in the inner cut at sufficiently high threshold. No nested cut must contain a previous embedding.

## 5. Finite records for future projections

We construct a relation $B_i(\lambda,\nu)$ on increasing tuples $(x_i,\ldots,x_n)$ below $\lambda$ for $i=n,\ldots,1$. The empty tuple belongs to $B_{n+1}$. These are fixed first-order definitions computed in the ambient ZFC universe, or in a full ZFC rank containing $\nu$. The interpretation may increase with the rank. The point is to retain the data needed for a later projection without requiring the same embedding to work in successive steps.

A tuple belongs to $B_i$ if the following **set witnesses** exist.

* A full ZFC rank $V_b$ with $b>\nu$, a normal measure $W'$ on $\lambda$, a relation $T$ on $(n-i)$-tuples from $\lambda$ and $T'$ on such tuples from $\nu$. Require $(x_{i+1},\ldots,x_n)\in T$ and $T\subseteq B_{i+1}(\lambda,\nu)$, the latter computed in the ambient universe.
* A map $k:V_r\to V_s$ for $(x_i,\lambda,\nu)$ with $s<b$, $V_r\prec V_\nu$ and $k(T)=T'$.
* The equivalence (2) for $\phi=\chi_i$ and all $p\in V_\lambda$, using $W',V_b,T,T'$ instead of $W,V_D,T,U(T)$. Also require the equivalence (1) with $W',V_b$ for the ordinary two-stage history formula of [N §3][N] used to project the last two vertices. For clarity, this says that for every coded prefix $p\in V_\lambda$ with prescribed incoming edges, a history extending it by $\lambda,\nu$ in $V_b$ with history through $\lambda$ in $V_\nu$ exists iff $W'$-many $y$ admit that extension by $y,\lambda$ in $V_\nu$ with history through $y$ in $V_\lambda$.
* For $W'$-many $z<\lambda$, for every $q\in V_z$, if $V_\nu\models\chi_i(z,\lambda,q,T)$, then there is a successful augmentation in $V_b$ with that $z,q,T$.

All the tests on specified set witnesses are absolute between full ZFC ranks containing them except possibly the inclusion in $B_{i+1}$. That occurrence is positive, so by induction the relations $B_i$ increase by inclusion. For uniformity in $n$, replace the recursion in the syntax by a single finite-depth record. A record includes, for each member of $T$, a record at the next stage for that tuple. At the bottom no record is needed for the empty tuple. Collection and Choice supply the family of subrecords whenever the individual ones exist. This gives one formula with finite codes for the graphs and stage, using set satisfaction for the displayed tests. In particular upward absoluteness is immediate for this implementation.

**How one record is used.** Suppose a history for $G_{i-1}$ followed by terminal $\lambda$ exists in $V_\nu$, with the tuple $(x_i,\ldots,x_n)$ in $B_i$ and the history before $\lambda$ in $V_\lambda$. Take the record just specified and the actual prefix $q\in V_{x_i}$. Thus $V_\nu\models\chi_i(x_i,\lambda,q,T)$. By $V_r\prec V_\nu$ this holds in $V_r$ and transfers via $k$ to $V_s\models\chi_i(\lambda,\nu,q,T')$, since $k(q)=q$. The existential history assertion persists in $V_b$. Use the recorded equivalence (2) and universal augmentation. They yield a history in $V_b$ for $G_i$ through $\lambda,\nu$, with the same earlier prefix and the remaining tuple in $T$, hence in $B_{i+1}$. If $i<n$ use the recorded equivalence (1) to replace $\lambda,\nu$ by $y,\lambda$ in $V_\nu$ while retaining the preceding vertices. Since all remaining distinguished positions are among the sources, none is lost. This gives exactly the input to the next stage.

## 6. The records exist

Take three nested restrictions of a single $D^-$ map, by the construction of [N §2][N] with three elementary cut points instead of two. Denote the outer map by $U:V_R\to V_D$, the middle by $H:V_{R_0}\to V_{D_0}$ and the inner by $H_-:V_{R_-}\to V_{D_-}$. Thus
$$
 \lambda<R_-<R_0<R<\nu<D_-<D_0<D,\qquad
 V_{R_-},V_{R_0},V_R\prec V_\nu .
$$
The middle map has its own smaller restriction, so the usual two-cut argument gives all bounded requests there as the threshold rises. The normal measures $\mu,W$ are the same for $U,H$ by agreement on the small ranks.

For each $i$ set
$$
                    T_i=B_{i+1}^{V_D}(\lambda,\nu).
$$
This relation is $U(T_{i,*})$, where $T_{i,*}=B_{i+1}^{V_R}(\kappa,\lambda)$ by the uniform definition. It is also $H(T_{i,*})$ since $T_{i,*}$ has rank below $R_0$. Both it and $H(T_i)$ are in the range of $H$. Although $T_i$ is calculated using the outer target, as a set it belongs to $V_{R_-}$ by rank.

Work now in the middle cut. By §4, for sufficiently high threshold, for every $i$ the universal augmentation test with $T_i$ holds for $W$-many $z$ with the augmentation in $V_{D_0}$. The monotonicity needed in §4 holds by the positivity in §5. Both projection tests hold by (1) and (2) for $H$ with $T_i'=H(T_i)$. Finally for $W$-many $x<\lambda$ there is a map $k$ for $(x,\lambda,\nu)$ in $V_{D_0}$ with $V_r\prec V_\nu$ and $k(T_i)=T_i'$. This holds at $\kappa$ by taking $H_-$, and the other parameters are in the range of $H$, so apply the second rule of §2 inside the middle cut.

For every such $x$ and every tuple $\vec y\in T_i$ whose first entry is above $x$ if nonempty, the tuple $(x,\vec y)$ is therefore in $B_i^{V_D}(\lambda,\nu)$. Indeed use $b=D_0$, $W'=W$, $T=T_i$ and $T'=T_i'$. All these data are in $V_D$ and satisfy exactly the recorded conditions, including the inclusion $T_i\subseteq B_{i+1}^{V_D}$. This does not require computing $B_{i+1}$ in the smaller target. Intersecting the finitely many measure-one sets of allowed $x$, we obtain $X\in W$ such that **every increasing $n$-tuple from $X$ belongs to $B_1^{V_D}$**.

## 7. Starting and finishing the construction

Use a sufficiently high cut as in §6, also high enough for the two-point path induction of [N §§4–5][N]. Given an earlier parameter $p$ as in [N (4)][N] with true antecedent at $\kappa$, start the ordinary consecutive-edge construction. At each step require the new vertex to be in $X$. This is possible since the choice at each step is made from a $W$-large set. More explicitly, start with the history through $\kappa,\lambda,\nu$ with edge $(\kappa,\lambda)$. Project the last two stages by (1), intersect with $X$ and the set of points with the universal two-point path extension property from [N (5)][N], and use that extension to obtain a new history through $\lambda,\nu$. Retain the new vertex at the next step. On the last step use just (1) and $X$. This yields a history for $G_0$ followed by terminal $\lambda$ in $V_\nu$, whose sources form an increasing tuple in $B_1^{V_D}$.

Apply §5 successively in $V_D$. At stage $i$ the selected source may be changed, but every preceding vertex is fixed, and the entire prescribed graph on the new positions is retained. The last output is a history for $G_n$ through $\lambda,\nu$ in $V_D$ with the initial parameter unchanged. This proves [N (4)][N] for $G_n$ and the pairwise-crossing assertion. The construction works with finitely many graph codes at once. Using uniformity and regularity as in [N §5.3][N], the thresholds for all finite lengths can be bounded together below $\lambda$.

Thus the obstruction in [the path calculation](crossing.md) concerns paths between the targets of crossing edges. Even an unbounded number of pairwise crossings is possible when those paths are absent in the present example. No recovery of the missing consecutive pairs or full F follows here.

[N]: ../noncrossing.md
[I]: ../../variable-prefixes/single-maps.md

