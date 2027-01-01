> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/chains.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Directedness below the covering measure, with and without old codes

This strengthens [Mitchell predecessors](mitchell.md). All orders concern actual normal nonprincipal measures. Write $p\triangleleft q$ when $p\in\operatorname{Ult}(V,q)$ and the two measures are on the same cardinal. Write
$$
 A_F(q)=\{X\subseteq t:\{\xi<t:X\cap\xi\in F(\xi)\}\in q\}
$$
for a sequence $F:t\to V_t$ of local normal measures on a $q$-large set, with arbitrary defaults. This is $[F]_q$ in the transitive collapse. The operation is undefined if the domain condition fails. See [§4 of the preceding note](mitchell.md#4-why-the-descent-does-not-automatically-repeat) for the representation of all predecessors and well-foundedness.

## 1. An upper bound below the top

Take the distinguished measure $\lambda$ of [Mitchell predecessors, §1](mitchell.md). Thus $a$ is supercompact, and the original coverings with $h(\nu_h)=\lambda$ collectively hit every set. Here $h:V_a\to V_b$ is the open part, $\xi=\operatorname{crit}(h)$, $h(\xi)=a$, and $\nu_h$ is derived at $\xi$. The argument applies to the embedding hypotheses there. We use no assumption about $W$.

**Theorem.** Given at most $a$ sequences $F_i:a\to V_a$ with $p_i=A_{F_i}(\lambda)$ defined, there is one $m\triangleleft\lambda$ with
$$
                       A_{F_i}(m)=p_i\qquad\text{for every }i.          \tag{1}
$$
In particular the predecessors of $\lambda$ are $a^+$-directed, and the upper bound is strict above every listed predecessor. We may require simultaneously that $m$

* project from supercompactness at every height,
* agree with $\lambda$ on any prescribed family of at most $a$ subsets of $a$, and
* have the same first-order type as $\lambda$ over $V_a\cup\{a,d\}$ in $V_{s(a)}$ for any prescribed $d\subseteq V_a$.

One can code all the sequences, a designated predicate family $B_a$ and the prescribed tests together into $d$.

**Proof.** Include the enumeration of the $F_i$ among the objects hit in [Mitchell predecessors, §§1 and 3](mitchell.md). As there, choose coverings $h_\xi$ on a $\lambda$-large set, write $n_\xi=\nu_{h_\xi}$ and take $m=[\xi\mapsto n_\xi]_\lambda$. This gives the three additional conclusions. It remains to check (1). For any fixed $i$, at almost every $\xi$ we have $i<\xi$ and $F_i$ in the range of $h_\xi$. Its preimage is **exactly** $F_i|\xi$ since all values of the preimage are in $V_\xi$ and are fixed. The condition that $A_{F_i}(\lambda)$ is defined transfers down to $n_\xi$. For any $X\subseteq\xi$,
$$
\begin{aligned}
 X\in A_{F_i|\xi}(n_\xi)
 &\iff \xi\in h_\xi(\{\rho<\xi:X\cap\rho\in F_i(\rho)\})\\
 &\iff h_\xi(X)\cap\xi\in F_i(\xi)\\
 &\iff X\in F_i(\xi).
\end{aligned}
$$
All the displayed tests at $\xi$ are absolute, and $F_i(\xi)$ is a normal measure there on a large set. Thus $A_{F_i|\xi}(n_\xi)=F_i(\xi)$. In the normal ultrapower by $\lambda$, the representatives $\xi\mapsto F_i|\xi$ and $\xi\mapsto F_i(\xi)$ give $F_i$ and $p_i$, respectively. Łoś gives (1), which is absolute since this ultrapower contains all subsets of $a$. $\square$

If the $F_i$ and **their outputs** were all retained as parameters, (1) would follow immediately by transfer of their defining equations. The outputs can have size $2^a$, so retaining their graphs in a single subset of $V_a$ is not justified. The local calculation avoids that problem.

**Corollary.** Below $\lambda$ there are measures $(m_\alpha:\alpha<a^+)$ and sequences $F_\alpha$ with
$$
        A_{F_\alpha}(\lambda)=m_\alpha=A_{F_\alpha}(m_\beta)
                                     \qquad(\alpha<\beta<a^+).
$$
All $m_\alpha$ can meet the three additional conditions for the same fixed data. At stage $\beta$ apply the theorem to the at most $a$ previous representatives and take a representative of the result below $\lambda$. This constructs an actual increasing chain, even through limit indices. In particular, for a given covering the entire chain can agree on every old subset of $a$ and hence on every answer $B_{m_\alpha}=B_\lambda$ in [the decision test][D]. The class of coverings hitting all sets is only used at the fixed top.

## 2. Old representatives and a separating test

Now fix an old family $B_a$ as in [the setup][O]. For an old code of $F:a\to V_a$ define $X_F\subseteq a$ recursively by
$$
                 \xi\in X_F\quad\Longleftrightarrow\quad
                              X_F\cap\xi\notin F(\xi).
$$
Use the empty set for invalid values. The recursion is definable in $V_{s(a)}$ from the code, hence $X_F$ is old. For **every** $q$ for which $A_F(q)$ is defined,
$$
                      X_F\in A_F(q)\quad\Longleftrightarrow\quad X_F\notin q.
                                                                    \tag{2}
$$
Thus even a single step with an old representative must change some old decision. In particular none of the steps of the corollary admitting agreement on all old subsets can have an old representative. This applies without any type assumption.

The distinction is that one old list of $a$ tests need not enumerate all old tests. The next construction preserves **one such entire list**, with old representatives throughout.


## 3. A single old array for the increasing chain

For this part let $\lambda$ be **any** projection of supercompactness with closure at least $|V_{s(a)+\omega}|$. In particular the distinguished measure qualifies. Fix an old list $\vec X=(X_j:j<a)$ of subsets of $a$, coded by the relation $j,\alpha\mapsto[\alpha\in X_j]$. Put
$$
                         P=\{j<a:X_j\in\lambda\}.
$$
We allow $P$ to be new. Let $\prec$ well-order a subset $I$ of $a$. First suppose its code is old.

**Theorem.** There is an old array $F_i(\xi)$ for $i,\xi<a$ with the following properties. For $i\in I$, $m_i=A_{F_i}(\lambda)$ is defined, agrees with $\lambda$ on the whole list, and projects from supercompactness at each height below $s(a)$. For $k\prec i$,
$$
                             A_{F_k}(m_i)=m_k.                      \tag{3}
$$
In fact the **same** array works for every such $\lambda$ simultaneously. One may even take the well-order to be defined over $V_{s(a)}$ by a fixed formula from $a,P$ and finitely many old predicates, without using $B_a$ itself as an additional parameter. In this version the order can vary with $\lambda$.

**Construction.** Use an old well-order $w$ of $V_a$ for making local choices. For an inaccessible $\xi<a$ with $s(\xi)<a$ use
$$
     X^\xi_j=X_j\cap\xi \ (j<\xi),\qquad
     P^\xi=\{j<\xi:\xi\in X_j\}.
$$
Use the restriction of the given order to $\xi$ in the old case. In the definable case use the same formula in $V_{s(\xi)}$ at $\xi,P^\xi$ with all old predicate parameters restricted to $V_\xi$. Skip the stage if the result fails to be a well-order of a subset of $\xi$. Use empty defaults at skipped stages, for absent indices, and for failed choices.

Proceed in increasing order of $\xi$. Within stage $\xi$ visit the local indices in the indicated well-order. At index $i$ take the $w$-first normal measure $n$ on $\xi$ satisfying

1. $n$ projects from supercompactness at all heights in $[\xi,s(\xi))$,
2. $X^\xi_j\in n\iff j\in P^\xi$ for all $j<\xi$,
3. for each local predecessor $k$ of $i$, $F_k(\xi)$ is a normal measure on $\xi$ and $A_{F_k|\xi}(n)$ is defined and equals $F_k(\xi)$.

All the vertical restrictions $F_k|\xi$ have already been assigned. Each right side $F_k(\xi)$ in item 3 was assigned earlier within the current stage. All candidate measures belong to $V_a$, and the recursion, with its bounded satisfaction checks, defines the tagged array over $V_{s(a)}$ from the old data. Thus the array is old. In particular the actual $P$ is never used in this recursion.

**Verification.** Take a supercompactness ultrapower $j:V\to N$ projecting to $\lambda$ with the indicated closure. At stage $a$ of the moved recursion all tests through $V_{s(a)}$ are correct. The data are $\vec X,P$ and the intended order, since $a\in j(X_l)$ iff $X_l\in\lambda$ and $j(X_l)\cap a=X_l$ for $l<a$. In the definable case use $j(d)\cap V_a=d$ for each predicate parameter $d$. We have $\lambda\in N$ and $N$ sees all its required projections below $s(a)$.

Induct along $\prec$ at this one stage. **The original $\lambda$ itself is always a candidate.** It satisfies items 1 and 2. For each earlier $k$, $j(F_k)|a=F_k$ since the individual bounded values are fixed, and the earlier success gives
$$
                       j(F_k)(a)=A_{F_k}(\lambda).
$$
For clarity, if $j(F_k)(a)$ is a normal measure, then $F_k$ is a sequence of local normal measures almost everywhere by projection. Testing $X\subseteq a$ at $j(X)\cap a=X$ gives the displayed equality. This proves item 3 for $\lambda$ without requiring that the earlier chosen measures equal $\lambda$. The moved recursion therefore succeeds at $i$. Its value $j(F_i)(a)$ is $m_i=A_{F_i}(\lambda)$ by the same calculation, and the three conditions on that value give all the conclusions. $\square$

For example the order can have type $a$, $a+1$, $a\cdot a$, or the type of **any** well-order of a subset of $V_a$ with an old code, using an old bijection of $a$ with $V_a$ to change the domain. For such a bijection order the elements first by rank and then by $w$ within each rank. Every proper initial segment has size below $a$. No old well-order of type $a^+$ on such a domain exists. The theorem does not claim the output measures themselves belong to $B_a$.

## 4. Consequences for the particular decisions

Take $\vec X$ to list the $A_y$ of [Decisions][D] using an old enumeration of $\mathcal P_r(a)$. Thus $P$ codes $B_\lambda$. Even when the latter is a counterexample, all the members in §3 give the **identical** counterexample. Moreover, within any one chain $X_{F_i}$ separates $m_i$ from every later member and from $\lambda$ by (2) and (3). No single old list can include all the old tests that distinguish these measures.

There is also a rank bound. On the normal measures giving this same answer, use just the relation
$$
             p\mathrel{R}q \quad\Longleftrightarrow\quad
                      p=A_F(q)\text{ for some old code of }F.
$$
It is well-founded as a subrelation of $\triangleleft$. The predecessors reachable below any given measure by finitely many steps number at most $a$, since there are only $a$ old codes. Thus $\operatorname{rank}_R(\lambda)<a^+$. By §3 this rank is at least the supremum of the types of all well-orders of subsets of $a$ definable there from $P$ and finitely many old predicates. In particular it is at least $\beta(B_a)$ in the notation of [Omission](omission.md). The supremum bound does not require a single code for the set of all those orders.

These results separate preserving the particular list of decisions from preserving the whole old family. They do not put the predicate $P$ in $B_a$, nor identify its decisions with those on the upper endpoint.

[D]: ../lift-barriers/decisions.md
[O]: ../rank-and-extensions/factor.md


## 5. At the upper endpoint, each cutoff persists through a chain of length $b^+$

Here is a direct application to the original comparison question. Work with the distinguished $\lambda$ of §1 and the fixed covering $H:B_a\to B_b$ of [the comparison argument, §§6–10](edges.md). The covering need not have given rise to $\lambda$. Recall $z_\delta=h\,''\delta$, the old sequence $D_\eta$ at $a$ and its moved sequence $D'_\theta$ at $b$. Put
$$
       X=B_\lambda,\qquad
       Y_\delta=\{\theta<b:z_\delta\in D'_\theta\}\qquad(\delta<a).
$$
Each $Y_\delta$ is old at $b$ since $z_\delta\in V_b$.

**Theorem.** Fix a normal measure $\mu$ on $a$. If $W(r,a)$ fails, then for a set $T\in\lambda$ and each $\xi\in T$ there is a normal measure $\tau_\xi$ on $b$ with a strictly increasing Mitchell chain $(p_{\xi,\alpha}:\alpha<b^+)$ below it, agreeing with $\tau_\xi$ on **all** old subsets of $b$. For $\mu$-almost every $\delta<a$ one has simultaneously
$$
  Y_\delta\in p_{\xi,\alpha}
       \quad\Longleftrightarrow\quad Y_\delta\in\tau_\xi
       \quad\Longleftrightarrow\quad \delta\le\xi
         \qquad(\xi\in T,\ \alpha<b^+).                               \tag{4}
$$
Each chain may additionally agree with its top on any prescribed $b$ further tests. The agreement is within each column, indexed by $\xi$.

**Proof.** For a normal measure $q$ on $t$, let $\Psi(t,q)$ assert the following. For any at most $t$ representatives $F_i$ with all $A_{F_i}(q)$ defined, and any list of at most $t$ subsets of $t$, there is some $m\triangleleft q$ agreeing with $q$ on that list and satisfying $A_{F_i}(m)=A_{F_i}(q)$ for all the given representatives. Using the formula for $A_F$ to express $\triangleleft$, this assertion is absolute to $V_{t^+}$ for inaccessible $t$. The tests quantify over individual lists and individual normal measures, all of rank less than $t^+$. The long chain itself need not belong to this rank. By §1, $\Psi(a,\lambda)$ holds.

Take a sufficiently closed supercompactness ultrapower projecting to $\lambda$. At $a$ in it, $\lambda$ witnesses that some normal measure $q$ satisfies $\Psi(a,q)$ and realizes the decisions $X$ for the sequence $D$. In the moved formulation the lower sequence is the restriction of the moved $D$ to length $a$, which equals $D$, and the required answer is the restriction of the moved $X$ to $V_a$, which equals $X$. The ultrapower has the true $V_{a^+}$ and contains $\lambda$. Thus for $\lambda$-almost every inaccessible $\xi>r$ there is a normal $n_\xi$ on $\xi$ with $\Psi(\xi,n_\xi)$ and
$$
                 y\in X\cap V_\xi
                  \iff \{\eta<\xi:y\in D_\eta\}\in n_\xi
                          \qquad(y\in\mathcal P_r(\xi)).
$$
These are simultaneous assertions at the individual lengths.

Take the comparisons $\widehat e_\xi:V_{\xi^+}\to V_{b^+}$ carrying $D|\xi$ to $D'$ as in [Comparisons, §10](edges.md). Intersect the available lengths with the preceding large set to obtain $T$. For $\tau_\xi=\widehat e_\xi(n_\xi)$ we get $\Psi(b,\tau_\xi)$ and
$$
      Y_\delta\in\tau_\xi
          \iff z_\delta\in\widehat e_\xi(X\cap V_\xi).
$$
The exact cutoff of [Comparisons, §8](edges.md) gives the last equivalence in (4). Finally, use $\Psi(b,\tau_\xi)$ recursively as in §1, always including the at most $b$ old subsets of $b$ in the tests. This gives the chain and (4). $\square$

In particular the sets of old decisions occurring in (4) have $a$ distinct values as $\xi$ varies. The almost-everywhere set of $\delta$ is unbounded, so one can recursively choose $\xi$'s in $T$ with a distinguishing $\delta$ between each earlier and later choice. Thus even a requirement of directedness of the predecessors in the precise form $\Psi$, together with arbitrarily many simultaneous tests up to size $b$ within each chain, leaves the cutoff issue in place under failure. We have not shown that the cutoff is possible under all the original hypotheses.

