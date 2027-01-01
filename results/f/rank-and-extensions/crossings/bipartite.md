> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/bipartite.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Complete bipartite graphs from one $D^-$ triple

28 December 2026 · Continuation of [crossing edges](open-crossings.md) · [Initial construction][N]

## 1. Statement

Fix $D^-(\kappa,\lambda,\nu)$ as in [N §1][N]. For any positive finite $n,m$ we obtain ordered sources $x_1<\cdots<x_n$ followed by ordered targets $y_1<\cdots<y_m$, followed by an extra terminal mark. We obtain the rank configuration for

* every edge $(x_i,y_j)$,
* every consecutive edge among the sources.

Each edge requires maps at **all** later third marks and hence full-domain tests at every still later bound. In particular this includes the oriented complete bipartite graph in this order. There are no requested edges from one target to another. When $n,m\ge2$, adding even one edge between targets would create the obstruction of [crossing.md §3](crossing.md) at a least endpoint of $D^-$. Thus the distinction between the two types of vertices is essential.

The proof supplies the universal history property [N (4)][N] with a prepended vertex $x_0=\kappa$ and the edge $(x_0,x_1)$. The assertion with no prepended vertex follows by forgetting it in the resulting array. We keep $y_m=\lambda$ and the extra mark $\nu$. All three statements concern this particular ordering.

**Idea.** Before adjoining one new target, choose its sources in increasing order, allowing the remainder of the history to change. Then add their edges in *reverse* order. A record used to make the first choice specifies a smaller rank where the next choices can be made. The last source is handled by the old step of raising the endpoint. Earlier sources need only an implication between two existence assertions at the same endpoint.

## 2. History tests

Use the histories and rules (1)–(2) of [open-crossings.md §§2–4](open-crossings.md). To avoid confusion with the original map $j$, label the new target by $d=1,\ldots,m$. Let $G_0$ be the path on $0,\ldots,n$. Let $G_d$ append to $G_{d-1}$ a target with all $n$ edges into it from positions $1,\ldots,n$. The preceding parameter of [N (4)][N], when used, is part of the history. In all tests the $n$-tuple means the vertices at positions $1,\ldots,n$, excluding the prepended vertex. Arbitrary earlier histories and prescribed edges into the prepended vertex are allowed as in [N (4)][N].

For position $i$ let $q$ specify the whole history strictly before that position, and the edge prescriptions. At $z=x_i$ it belongs to $V_z$ by the cutoff requirement. In the following formulas $T,R$ are relations on **whole** $n$-tuples of sources.

* $\chi_{d,i}(z,\xi,q,T)$ asks for a history on $G_{d-1}$ followed by terminal $\xi$, with the indicated prefix $q$, $x_i=z$, the source tuple in $T$, and the history before $\xi$ in $V_\xi$.
* $\rho_{d,i}(z,\lambda,\nu,q,R)$ asks for a history on $G_{d-1}$ followed by $\lambda,\nu$, with the same prefix and $x_i=z$, and the source tuple in $R$. The new edges into $\lambda$ are from exactly the positions $i,\ldots,n$. The part through $\lambda$ must be in $V_\nu$. Use $\rho_{d,i+1}$ **with $x_i=z$ still fixed** to mean the version with incoming edges only from positions $i+1,\ldots,n$. Below we write this latter test as $\rho^-_{d,i}$ to keep track of the fixed position.

All these tests are existential in a history and are absolute upwards on existing witnesses. In particular $\chi$ has a terminal mark, whereas $\rho$ puts a further endpoint above the new target, so the incoming edges to the new target have content.

## 3. Records with a smaller rank for the remaining choices

Order the pairs $(d,i)$ lexicographically. Write $B_{d,i}(\lambda,\nu)$ for a relation on increasing $n$-tuples below $\lambda$, defined backwards in this order. Let $B_{m+1,1}$ be all such tuples. At $(d,i)$ set
$$
         B_{\rm next}=
         \begin{cases}
           B_{d,i+1}&i<n,\\
           B_{d+1,1}&i=n.
         \end{cases}
$$
In a ZFC universe containing $\lambda,\nu$, a tuple $\vec x$ belongs to $B_{d,i}$ if the following witnesses exist.

1. A full ZFC rank $V_b$ with $b>\nu$, a normal measure $W'$ on $\lambda$, and relations
$$
                T=B_{\rm next}^{V_b}(\lambda,\nu),\qquad
                R=B_{d+1,1}^{V_b}(\lambda,\nu).
$$
   Require $\vec x\in T$. In particular $T=R$ at $i=n$.
2. A map $k:V_r\to V_s$ for $(x_i,\lambda,\nu)$ with $V_r\prec V_\nu$ and $s<b$. Put $T'=k(T)$.
3. The ordinary projection equivalence (1) of [open-crossings.md](open-crossings.md) for the last-two-stage history formula, with $V_b,W'$ in place of the target rank and measure. Require also, for every $q\in V_\lambda$,
$$
 \{z<\lambda: V_\nu\models\chi_{d,i}(z,\lambda,q,T)\}\in W'
   \quad\Longleftrightarrow\quad
 V_b\models\chi_{d,i}(\lambda,\nu,q,T').                              \tag{1}
$$
4. For $W'$-many $z<\lambda$ and all suitable $q\in V_z$ require the following implications, according to the position.
$$
 \begin{array}{ll}
 i=n:&
 V_\nu\models\chi_{d,n}(z,\lambda,q,T)
 \ \Longrightarrow\
 V_b\models\rho_{d,n}(z,\lambda,\nu,q,R),\\
 i<n:&
 V_b\models\rho^-_{d,i}(z,\lambda,\nu,q,R)
 \ \Longrightarrow\
 V_b\models\rho_{d,i}(z,\lambda,\nu,q,R).
 \end{array}                                                        \tag{2}
$$

The superscripts $V_b$ in item 1 are important. The tests of one record are absolute on its data since the later relations are computed in a *specified set rank*. Thus the $B$ relations increase with the ambient rank. For a uniform formula with variable $n,m$ one can evaluate all later relations in the set ranks of height at most $b$ by finite backward recursion. At a given stage compute the relation for each such rank containing the endpoints and satisfying ZFC, using the already computed relations for all smaller candidate ranks. Satisfaction for the fixed history formulas is set satisfaction. This is a set calculation with absolute, uniquely determined answers. The definition in the ambient universe is existential over the first record followed by that bounded calculation. This avoids a variable-length satisfaction test for the ambient universe.

## 4. Using the records

We show by reverse induction on $i$ for a given $d$ that in any ambient full ZFC rank containing the data, a history for $G_{d-1}$ followed by $\lambda$ in $V_\nu$, with tuple in $B_{d,i}$, can be replaced by a history for $G_{d-1}$ followed by $\lambda,\nu$ with all edges from positions $i,\ldots,n$ to $\lambda$. Keep the prefix strictly before position $i$. The new tuple belongs to the ambient $B_{d+1,1}$. As always the history before a terminal mark has rank below it. We additionally obtain this output in the particular $V_b$ from the input record, with the new tuple belonging to $R$ there.

Take a record and the actual prefix $q\in V_{x_i}$. Since $T\in V_r$ by rank, $V_r\prec V_\nu$ gives $\chi_{d,i}(x_i,\lambda,q,T)$ in $V_r$. Apply $k$, which fixes $q$, and pass from $V_s$ to $V_b$ on the existing witness. This gives the right side of (1). Intersect its left side with the set in (2) and the tail on which $q\in V_z$. Take such a $z$ and a witnessing history in $V_\nu$. The position $i$ now has value $z$ and the full tuple belongs to $T$.

For $i=n$, (2) immediately gives the result. Otherwise apply the induction hypothesis at $i+1$ **inside $V_b$** to that witnessing history. Its tuple belongs to $B_{d,i+1}^{V_b}$ by the definition of $T$. This preserves the history before $i+1$, including $z$ at position $i$, and gives all the later incoming edges and a source tuple in $R$. We have exactly the antecedent $\rho^-_{d,i}$ of (2). Apply it, allowing the later positions to change again. The result has all the desired edges and its tuple still belongs to $R$. Upward persistence gives the ambient assertion.

At $i=1$ all the desired edges have been added. If $d<m$, use the ordinary projection in the first record to replace $\lambda,\nu$ by a smaller target and terminal $\lambda$ in $V_\nu$. Keep every vertex before those two stages. The source tuple is unchanged and belongs to the ambient $B_{d+1,1}$, so we may repeat. Only the step at position 1 for each target needs the ordinary projection test. These inductions can include all relativizations to smaller full ZFC ranks in their induction assertions, as in [the array proof][K].

## 5. Producing the records

Choose a single $D^-$ map $j$ with enough nested elementary cuts as in [open-crossings.md §6](open-crossings.md). Use indices $0,\ldots,L+1$ where $L=nm$. Thus
$$
 U_a=j|V_{R_a}:V_{R_a}\to V_{D_a},\qquad
 \lambda<R_0<\cdots<R_{L+1}<r_j<\nu<D_0<\cdots<D_{L+1},
 \quad V_{R_a}\prec V_\nu .
$$
All the cut maps have the same derived measure at $\kappa$ and the same image $W$ at $\lambda$. Take all original cut points in $\lambda$ above a threshold specified below. Each $U_a$, $a\ge1$, has a smaller restriction available, giving the bounded input requests of [N (1)][N].

For stage $(d,i)$ numbered $u=(d-1)n+i$ take $a=L+1-u$. We will use $V_{D_{a+1}}$ as the ambient rank and $b=D_a$ in its records. Thus the next stage uses exactly the present record's smaller rank as ambient rank. Take $T,R$ computed in $V_{D_a}$ as in item 1. Both are in the range of $U_a$ by the uniform definitions, since $\lambda,\nu$ are the images of $\kappa,\lambda$. Both are also elements of $V_{R_0}$ by rank. Put $T'=U_a(T)$.

**The universal implications.** We check (2) at $z=\kappa$ in $V_{D_a}$, uniformly over $q\in V_\kappa$, for every sufficiently high cut. It then holds at $W$-many $z$ by the second rule in [open-crossings.md §2](open-crossings.md). Its parameters $\lambda,\nu,T,R$ and finite codes lie in the range of $U_a$. The $\kappa$ in the check is the variable position being moved. It does not occur as a separate fixed parameter.

* For $i=n$ this is exactly the augmented-history argument of [open-crossings.md §§2,4](open-crossings.md), now with a condition on the whole tuple. At $\kappa$ choose a witness at the least possible height $D_a$ where the antecedent holds for that $q$. Membership of the tuple in $T=R$ persists by §3. Choose a supply point above all old vertices and all common image values at $\lambda$, from a fixed least-target cut with $P_0$ as in [N §4][N]. Raise the two bounds at $\lambda$ and reselect representatives there. This leaves the source tuple unchanged. Use the supply map to obtain the families at $\nu$ for all the old edges, and add the edge from $\kappa$ by requesting $P_{h_\lambda}(\kappa,\lambda,\nu)$. The at most $\kappa$ requests fit below one threshold by regularity of $\lambda$.
* For $i<n$ the antecedent is already a history **through $\nu$**. It is monotone with $D_a$ since existing histories persist and $R$ increases. Again choose a witness at the least possible such height per applicable $q$. Keep its $h_\lambda$ unchanged. Bound all the requests $P_{h_\lambda}(\kappa,\lambda,\nu)$ together and add this one edge at $\lambda$ when the threshold is high enough. Only the final cutoffs and chosen representatives at $\nu$ need to change. All previously chosen incoming edges and membership in $R$ persist.

For the least-height choices, consider all possible nested cuts of the indicated length above the original supply threshold, with the stage index fixed. At any cut where that parameter is applicable the previously chosen witness is available, by minimality and upward persistence. These choices use no recursion on future threshold values. There are only finitely many stages.

**The projections and maps.** Both projection equivalences hold for $W,V_{D_a}$ by [open-crossings.md (1)–(2)](open-crossings.md) applied to $U_a$. For $W$-many $x<\lambda$ there is a map $k$ as in item 2 at $x$ with $k(T)=T'$. At $\kappa$ the witness is $U_{a-1}$, which agrees with $U_a$ on $T$ and belongs to $V_{D_a}$. The parameters $T,T'$ are in the range of $U_a$, so the same measure rule applies.

Intersect the finitely many measure-one sets of these $x$ to get $X\in W$. **Every increasing $n$-tuple from $X$ belongs to $B_{1,1}^{V_{D_{L+1}}}$.** Indeed work backwards through the $L$ stages. At each stage the tuple belongs to $T$ by the next stage, with the final stage automatic. All the required witnesses, including $b=D_a$, lie in $V_{D_{a+1}}$. The conditions in item 4 have just been proved for the required $W$-large sets, independently of the particular tuple.

## 6. Starting the induction

Use the consecutive path construction of [open-crossings.md §7](open-crossings.md) with $X$ in the outer cut, requiring each of the $n$ newly chosen sources to belong to $X$. This yields the initial path followed by terminal $\lambda$ in $V_\nu$, with tuple in $B_{1,1}$ in the outer rank. Section 4 now adjoins all $m$ targets. The prefix through position 0, including the original prescription from [N (4)][N], survives every step. All thresholds depend on the finite sizes and the fixed $D^-$ triple, and can be bounded together by regularity. For clarity, the universal statement about **every** sufficiently high original two-point cut follows by choosing its threshold above a finite list of elementary cut points in $V_\lambda$, themselves above the threshold just obtained. Insert these as earlier cuts of the same $j$, keeping the given outermost point unchanged. Their images are still below the original source since the original outermost point has this property. The same refinement applies to the three nested restrictions of [open-crossings.md §6](open-crossings.md). Thus no restriction to a special subsequence of the outer cuts is needed.

The rank construction converts to the corresponding finite tables by [N §6][N] restricted to the requested pairs.

This is a paper argument. The two uses of the smaller rank in §4 and the dependence of $T,R$ on $D_a$ in §5 are the main points for independent checking. No claim about unrestricted F follows.

[N]: ../noncrossing.md
[K]: ../spectrum.md
