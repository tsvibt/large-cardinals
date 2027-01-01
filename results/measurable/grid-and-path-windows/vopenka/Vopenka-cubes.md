> **Provenance.** Imported 2026-12-31. Source: branch cardinals/measurable-grid-and-path-windows, commit c7341864933b, path jobs/2026-12-28-measurable-grid/vopenka/Vopenka-cubes.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Vopěnka, simultaneous copies, and two barriers to finitization

28 December 2026 · Research scratch notes

There is an exact large-cardinal result here and a sharp distinction between two natural error allowances in its finite analogue. I do not have a finite principle meeting the strength requirement. The arguments below are on paper. I make no priority claim.

## 1. A family of copies with independently variable coordinates

Work at an inaccessible $\delta$. Use the usual Vopěnka cardinal assertion for $\delta$ structures in $V_\delta$ in a common language of size below $\delta$, with elementary embeddings. One can work with the usual fixed graph language by coding structures. For a purely relational variant, replace elementary embeddings by induced embeddings and allow all small relational languages, since we can add a predicate for each formula.

Here is an equivalent assertion. Take any sequence $(G_\xi)_{\xi<\delta}$ whose terms belong to $V_\delta$ in such a common language with strictly increasing cardinalities. Write $X_\xi$ for its carriers. Fix a positive finite $m$, cardinals $2\le r<\delta$ and $1\le q<\delta$.

There are $\alpha<\beta$ such that **for every** coloring $\chi:\mathcal P(X_\beta)\to q$ one can find

- distinct marks $u_1,\ldots,u_m\in X_\alpha$ and disjoint $r$-element sets $B_1,\ldots,B_m\subset X_\beta$,
- elementary embeddings $e_s:G_\alpha\to G_\beta$ for each $s\in\prod_i B_i$, with $e_s(u_i)=s_i$,
- a support $D_a\subseteq\{1,\ldots,m\}$ for each $a\in X_\alpha$,

satisfying both

$$
\chi(e_s[U])=\chi(e_t[U])\qquad(U\subseteq X_\alpha)
$$

and

$$
e_s(a)=e_t(b)\quad\Longleftrightarrow\quad
a=b\ \text{ and }\ s|D_a=t|D_a.
$$

The two stages are fixed before coloring. The marks and blocks can depend on the coloring. Fixing the blocks beforehand would let the coloring separate two possible images of a singleton mark.

**Proof.** First there is $\theta<\delta$ such that each ordered tuple of $m$ distinct elements of each $X_\beta$ with $\beta\ge\theta$ is the image under an embedding of a tuple from some $G_\alpha$ with $\alpha<\theta$. Otherwise recursively choose $\delta$ counterexamples, each with cutoff greater than the indices previously selected. Expand by the distinguished tuple as constants. An elementary embedding between two selected structures must go forward by size and would cover the later tuple, contradicting its choice.

Bound by one infinite $\mu<\delta$ the cardinal $r$, the number of possible sources with marks below $\theta$, the number of possible maps $\mathcal P(X_\alpha)\to q$ per source, and the number of possible binary relations on pairs of source carriers. Regularity and strong limit suffice. By finite simultaneous Erdős–Rado choose $\beta\ge\theta$ large enough to get homogeneity on a set of size at least $\mu^+$ for $\mu$ colors on the arities $1,\ldots,2m$. This only requires finitely many successive powersets and successors below $\delta$. Well-order the target.

Given $\chi$, choose a covering embedding $e_s$ for every increasing $m$-tuple $s$. Record the source, marks, and entire function $U\mapsto\chi(e_s[U])$. On tuples of lengths $m$ through $2m$, record also for each ordered pair of increasing $m$-subtuples $s,t$ the relation on their source carriers given by $e_s(a)=e_t(b)$. Each tuple needs only finitely many records. Homogeneity makes sources, marks, and functions constant and makes the relations depend only on the order and equality pattern of the two tuples.

Take $m$ successive disjoint blocks of at least $\max(3,r)$ points each. On their product the pattern is the vector of coordinatewise comparison signs. If $e_s(a)=e_t(b)$ holds for a pattern, realize that same pattern simultaneously for the three ordered pairs $(s',t'),(t',v'),(s',v')$ by choosing three points in the prescribed order or one point repeated in each block. The three equalities force $e_{t'}(a)=e_{t'}(b)$, so $a=b$.

For a fixed $a$, suppose equality holds for a pattern changing coordinate $i$. Choose $(s',t')$ and $(s',v')$ with that pattern and with $t',v'$ differing only at $i$. Then $e_{t'}(a)=e_{v'}(a)$. Homogeneity and symmetry show that changing just $i$ anywhere preserves the image of $a$. Remove all such coordinates to form $D_a$. Transitivity gives the required equivalence. Thin the blocks to $r$.

Conversely even a single embedding suffices. A family of size $\delta$ with bounded carrier cardinalities repeats an isomorphism type by strong limit. Otherwise it has a subsequence of length $\delta$ with strictly increasing sizes by regularity. $\square$

This proof uses Vopěnka only for the assertion about covering tuples. Everything after that step is ordinary partition calculus. Hence the independently variable coordinates and even the equality of all pullback colors are poor candidates for the source of a finite lower bound. The same proof applies to plain induced embeddings given the corresponding starting reflection assertion.

## 2. Finite graphs with errors, positive side

Suppose $G_i$ are arbitrary finite simple graphs of orders $n_i\to\infty$. For every $\varepsilon>0$ there is an $i$ and a graph $H$ on the very same vertices obtained by changing at most $\varepsilon n_i^2$ unordered pairs. For every finite $r,q\ge1$ there are arbitrarily large $j>i$ such that for every coloring $\chi:\mathcal P(VG_j)\to q$ there are disjoint $r$-element blocks $B_a$ in $G_j$, **one for each** $a\in VG_i$, such that every transversal is an induced copy of $H$ and all the copies have identical pullback color functions on subsets.

**Proof in ZFC.** Let $\mathcal H$ be the class of finite graphs $F$ for which the limsup over $j$ of the fraction of injections $VF\to VG_j$ that are induced embeddings is positive. This is hereditary by restriction of a uniform random injection. By hereditary induced removal, eventually $G_i$ is within $\varepsilon n_i^2$ pairs of $\mathcal H$. Otherwise a bounded-size forbidden induced graph has positive density on infinitely many of these indices, by the removal theorem and the finite number of bounded-size graph types. This contradicts the definition of $\mathcal H$.

Choose an approximant $H\in\mathcal H$ and put $h=|VH|$. On arbitrarily large targets of order $N$, at least $dN^h$ maps are induced embeddings for some fixed $d>0$. Whatever the coloring, a fraction at least $d/q^{2^h}$ of all maps share one profile and are induced embeddings. A subset of $[N]^h$ of fixed positive density contains a Cartesian product of $h$ sets each of size $r$ for sufficiently large $N$. Indeed, at density $p$, at least $p/2$ of the prefixes of length $h-1$ have at least $pN/2$ completions. Counting $r$-subsets of completions gives some common $r$-set on a positive fraction of prefixes. Induct on $h$. The blocks must be disjoint because every resulting map is injective. $\square$

For a finite arithmetic version take fixed computable size control $i\le n_i\le g(i)$, fixed finite $r,q$, and positive rational $\varepsilon$. Require a single good pair among the first $N$ graphs. A bad sequence of every length would give an infinite bad sequence by finitely branching compactness after labeling carriers by initial segments. This version has a ZFC proof even with all old coordinates free to vary. No inference about a much weaker base theory is needed.

## 3. Finite graphs with errors, negative side

For **any** $b(n)=o(n^2)$, $b\ge0$, and fixed $0<c\le1$, there is a sequence of strictly increasing orders with the following property. Even if one keeps only an arbitrary $c$ fraction or more of the old vertices and is allowed to erase $b(n_i)$ edges, there is never an embedding into a later graph. This holds for ordinary subgraph embeddings, with no color requirement and only one desired copy.

**Proof.** At step $i$ choose a graph $L$ of order $m$ with girth greater than $n_{i-1}$ and independence number less than $cm/4$, starting with $n_0=3$. For completeness, in the random graph on $M$ points with edge probability $d/M$ the union bound
$$
2^M\exp\left(-\frac dM\binom{\lceil cM/8\rceil}{2}\right)
$$
makes an independent set of size $\lceil cM/8\rceil$ unlikely for sufficiently large fixed $d$ and then large $M$. The expected number of cycles of lengths $3$ through $n_{i-1}$ is bounded by $\sum_{\ell=3}^{n_{i-1}}d^\ell/(2\ell)$. Simultaneously avoid such independent sets and have fewer than $M/2$ short cycles. Delete one vertex per short cycle. At least $M/2$ vertices remain and the independence bound follows.

Replace each vertex of $L$ by an independent cell of $t$ twins, each edge by a complete bipartite graph. Choose $t$ large enough that $n_i=mt>n_{i-1}$ and $b(mt)<c^2t^2/16$. Every set of at least $cmt$ retained vertices under every two-coloring has at least $c^2t^2/16$ monochromatic edges. Indeed the larger color has at least $cmt/2$ vertices, so at least $cm/4$ cells each contain at least $ct/4$ vertices of that color. Two such cells must be adjacent in $L$. Thus the allowed erasures cannot make the retained graph bipartite.

Yet any later graph restricted to at most $n_i$ vertices is bipartite. An odd cycle would project to an odd closed walk of length at most $n_i$ in the later base, hence to an odd cycle of length at most $n_i$. This contradicts its girth. $\square$

For instance $b(n)=n^2/\log_2(n+2)$ permits primitive recursive upper size control for fixed rational $c$. The bound on $M$ can be exponential in the previous order, and taking $t>2^{16m^2/c^2}$ suffices. This construction concerns size bounds allowing very rapid growth. It does not refute a separate problem that prescribes slow growth.

Together §§2–3 locate a sharp boundary for this family of repairs. An arbitrarily small fixed fraction of pair errors allows even the simultaneous conclusion, while any vanishing fraction defeats even the one-copy conclusion on unrestricted sequences.

## 4. Triangular arrays, a separate obstruction

Color pairs $u<v$ of natural numbers with a fixed finite palette $A(u,v)$. For every $k\ge1$ there are $s_0<\cdots<s_k$ and a strictly increasing injection $e:[0,s_{k-1}]\to[0,s_k]$ taking $s_i$ to $s_{i+1}$ and satisfying
$$
A(u,s_i)=A(e(u),s_{i+1})\qquad(u<s_i,\ i<k).
$$
One can impose any fixed lower bound on $s_0$. This looks like reflection with an entire old domain tested against several consecutive marks. It follows from better-quasi-ordering.

For each increasing $k$-tuple of marks, write a word indexed by all integers from zero through its last mark. The letter at $u$ gives for each mark $v$ the color if $u<v$, and separate symbols for equality and being above the mark. The alphabet is finite. Finite words under subsequence are better-quasi-ordered, so this map on the barrier $[\omega]^k$ has a good pair of overlapping $k$-tuples $(s_0,\ldots,s_{k-1})$, $(s_1,\ldots,s_k)$. The subsequence injection works. The finite version follows by compactness.

Two simple extensions are false.

- Require preservation at every moved column. Color by the two bits $u=0$ and $v=u+1$. Any positive moved column forces $e(0)=0$, and then the least moved column has a fixed predecessor, impossible.
- Permit triples with two arbitrary predecessors at each marked column $s$. Color pairs of predecessors by adjacency in a cycle of length $s$ on $[0,s)$. For $s_0\ge3$ even positive preservation would embed the shorter cycle into the longer one.

There is a related warning about choosing nicer finite objects to repair the graph assertion. Suppose objects with $m$ distinct ordered marks are better-quasi-ordered under embeddings preserving those marks. For any sequence of objects of size at least $m$, some $i<j$ has the property that **every** marked tuple of object $j$ is covered by an embedding from object $i$. Otherwise choose a missed tuple at $j$ for each pair $(i,j)$. Better-quasi-ordering on the barrier of pairs gives a marked embedding from the choice at $(i,j)$ to the choice at $(j,k)$, contradicting the latter being missed. Merely being well-quasi-ordered unmarked is inadequate, as seen by increasing paths and their two endpoints.

## 5. Assessment and sources

The finite statements use arbitrary finite inputs and direct combinatorial tests. None requires presenting a coded model or a satisfaction predicate. The colored copies have a clear large-cardinal counterpart, but the finite proofs and counterexamples rule out these versions as candidates for a Vopěnka-strength lower bound. I have no reduction to a large-cardinal consistency assertion or to a lower-bound benchmark. A next test could impose a fixed $\varepsilon n_i$ edit bound **at each vertex** with no discarded vertices. Average error only yields this after removing a small exceptional set. The negative construction has low relative degree when its base grows. I have no strength evidence for this variant.

For a small example of §2 take $G_i$ a single edge, $H=G_i$, and $G_j$ a four-cycle. At $r=2,q=1$ the two opposite pairs of the cycle serve as blocks. In §4 if the color records only adjacency of consecutive integers, the shift $e(u)=u+1$ works at consecutive marks.

**Five checks.** The finite witnesses are vertex choices or a single injection with literal color comparisons. They supply no closure or truth machinery. The array is simplest, and the graph statement can be stripped to a single copy without colors. The closest methods I found already handle the positive cases, so priority of their formulations is secondary and left open. The cardinal proof locates the strength in covering all possible marked targets, but the finite repairs lose it. This fails the fourth test. For the fifth test, one orbit is just the ordered list of marks with a subsequence map. The graph copies have no composition rule at all. I found no Laver iteration, and the ZFC upper proofs dispose of these positive cases without any assumption about LT. This is not a formal separation over a weak comparison theory.

Background and prior art used for comparison or in the proofs include the following.

- [Brooke-Taylor, *Indestructibility of Vopěnka’s Principle*](https://arxiv.org/pdf/1003.4707), for the set-sized Vopěnka setting.
- [Friedman, FOM 251](https://fomarchive.ugent.be/2005-August/009023.html), an announcement on graph formulations. The proof in §1 can use elementary embeddings throughout.
- [Lambie-Hanson, *Higher-dimensional Delta-systems*](https://arxiv.org/abs/2006.01086), for related intersection patterns. The elementary sign argument above is included in full.
- The Alon–Shapira hereditary induced removal lemma, as stated in [*Testing versus estimation of graph properties, revisited*](https://onlinelibrary.wiley.com/doi/10.1002/rsa.21221), for §2.
- [Marcone, survey on well and better quasi orders](https://users.dimi.uniud.it/~alberto.marcone/wqobqo.pdf) and [Nash-Williams, *On better-quasi-ordering transfinite sequences*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/on-betterquasiordering-transfinite-sequences/47CF0E3F5F2BFC7E16DCD1076C37E391), for the barrier argument.

