> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/Normal-forms.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: open, except for one claim. The claim in section 4 that ZFC with one Vopěnka cardinal proves UNF is checked by a second reader (Claude, claude-opus-5-6), assuming a published theorem of Hamkins. Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-unf-upper-vopenka-summary.md](../../../reviews/2026-12-31-claude-unf-upper-vopenka-summary.md), for that claim only.

# Copying jumps with unique normal forms

28 December 2026 · Paper proof, no Lean verification

**Question.** In a finite system of jumps, undo a jump whenever possible. Can the final answer be independent of the choices, with arbitrarily many possible final answers and a full supply of jumps between successive ones?

The normal forms themselves determine where jumps must be available. No marks, dictionary, predicates or formulas are supplied. This is my preferred candidate from the [frozen parameter investigation](Comparisons.md). The upper bound uses one Vopěnka cardinal. The [first lower-bound draft](UNF-reflection.md) gives uniform Π⁰₂ reflection for PA. The [set interpretation](UNF-sets.md) proposes uniform Π⁰₂ reflection for ZFC + “Ord is essentially subtle”. The [rank embedding argument](UNF-embeddings.md) adds any fixed finite number of measurables, or weakly supercompact cardinals without Choice. The [unbounded image argument](UNF-higher.md) obtains the graph formulation of Weak Vopěnka in ZF. The [measure argument](UNF-measures.md) and [extender argument](UNF-extenders.md) propose a proper class of cardinals of maximal Mitchell order in ZFC. The [core model argument](UNF-core.md) proposes a further increase to reflection for ZFC with a Woodin cardinal and hence ZFC + Weak Vopěnka, subject to verification of the inner model theory. The newer [two-collapse argument](UNF-squares.md) proposes reflection for ZFC with proper classes of Woodin and strong cardinals independently of that core model argument. The [supercompact reduction](UNF-supercompact.md) requires a covering hypothesis that remains open. The gap to the upper bound remains open.

## 1. Complete statement

Take a finite chain. A jump $f$ is a labeled strictly increasing map on a prefix ending at $A_f$, with $B_f=f(A_f)$. Its first moved point $c_f$ must exist and satisfy $f(c_f)>A_f$. Labels may carry identical maps.

For each $f,g$ with $B_g<A_f$ there is a product $h=f*g$, also a jump, satisfying

$$
(c_h,A_h,B_h)=(f(c_g),f(A_g),f(B_g)),\qquad h(f(x))=f(g(x))\quad(x\le A_g).
$$

Use exactly these products. For fixed $f$ they are injective in $g$, with $f*g=g$ when $B_g<c_f$. Require

$$
f*(g*r)=(f*g)*(f*r)\qquad(B_r<A_g,\ B_g<A_f).
$$

An **undo step** takes $f(x)$ to $x$ whenever $f(x)>x$. A point admitting no undo step is a **root**.

**For every positive integer $n$, is there such a finite system satisfying all three conditions?**

1. Every point reduces to a unique root.
2. There are at least $n$ roots.
3. For consecutive roots $b<d$, every point $a<b$ is $c_f$ for some $f$ with $A_f=b$ and $B_f<d$.

All undo sequences terminate because they decrease. Condition 1 concerns the final point, allowing different intermediate paths. The question is arithmetical, with a direct $\Pi^0_2$ formulation by enumerating finite systems. No computable upper bound on the shortest witnesses is asserted here.

## 2. How a fixed outside point led to this

In [the cube theorem](Comparisons.md#2-exact-cube-theorem) a single point of a later algebra can record any desired subset of earlier coordinates. In particular, if all relations on a finite prefix must be preserved as given, even the successor relation can prevent any jump. Instead prescribe the bits on the **roots** and ask for an extension to the intervening points which is unchanged by every jump, including every mixed product.

The following are equivalent, without any supply condition.

* Every point reduces to a unique root.
* Every two-coloring of the roots extends to a coloring of the chain constant on all jump edges.
* Every relation of any fixed positive arity on the roots has an extension invariant under applying a jump to any one coordinate in its domain.

Indeed, for unique normal forms pull the relation back along the map sending each point to its final root. Conversely, two different roots reached from the same point can be assigned different bits. For higher arity one can test a single coordinate. The extension with coordinatewise invariance is unique. In graph language every connected component of the undirected jump graph contains just one root.

This also gives an actual frozen point. In any sufficiently tall solution, stop at a positive root $v$ with five subsequent roots. Assign arbitrary bits to the roots below $v$. Extend by reduction and encode the resulting subset of $[0,v)$ by the single point from [§3](Comparisons.md#3-a-bounded-number-of-marks-supplies-the-cube). Every jump ending below $v$ preserves its incidence test with the same point and list held fixed. Ten subsequent roots suffice for arbitrary binary relations by the same argument. To ensure the coding point itself lies strictly above the tested segment even for the empty relation, use an extra unused coordinate as a permanent 1 or choose the seed above the test segment.

The limitation is precise. The extension is constant on products of components, so arbitrary information on the roots is available, while the intervening points are constrained. There is no inference here that this supplies all predicates needed for a Vopěnka reversal.

## 3. A sharp four-root example

Use the chain $0,\ldots,13$. Begin with the following five lists of values, each starting at argument 0.

$$
(2,3),\quad (6,7,8,9,10),\quad (0,5,6,11,12),\quad
(0,1,8,9,10),\quad (0,1,2,9,10).
$$

Close under the square rule, filling unspecified positions with the least values compatible with strict increase, working from left to right. Here this works and adds just four lists,

$$
(0,1,2,3,4,5,8,9),\quad (2,9),\quad
(6,7,8,9,10,11),\quad(8,9).
$$

In order, the normal forms are

$$
0,1,0,1,4,1,0,1,0,1,4,1,4,13.
$$

For instance 8 reduces in one step to any of $0,2,6$, and all paths end at 0. The roots are $0,1,4,13$. The [checker](comparisons.py) checks every applicable product and all three requirements. In the old 13-label example with the same marks, 5 can reduce directly to both 0 and 1. Uniqueness makes a difference even at this size.

The nine-label example has no eligible left-distributivity triple. For a check with genuine triple interactions, use $(2,3),(0,1,2,5,6),(0,7,8,15,16),(8,9,10,11,12),(0,1,10,11,12)$ on the chain through 17. The same rule gives 12 labels, 18 products, seven eligible triples and the roots $0,1,4,17$.

**Optimal last root.** Write the first four roots as $0<b<d<t$. A critical-zero jump at $b$ forces $d\ge 2b+2$. If $b\ge 2$, then $t\ge 2d+2\ge 14$. For $b=1$, take $g$ of critical point 0 at 1 ending below $d$, and $f$ of critical point 1 at $d$ ending below $t$. Write $s=f(1)\ge d+1$. The product $h=f*g$ has domain endpoint $s$. The square gives $h(0)=f(g(0))\ge s+1$, so $h(s)\ge 2s+1$. Since $h(s)=f(B_g)<B_f<t$, we have $t\ge 2s+3\ge 13$. This lower bound uses only copying.

## 4. Upper bound from a Vopěnka cardinal

The new ingredient relative to [the uncolored proof](Vopenka-greedy-words.md#11-other-perspectives) is to separate the chosen roots **before** closing under application. We need arbitrarily many disjoint classes of possible critical points, each still available after imposing any fixed predicate on the rank embeddings.

### Obtaining the colors

Work at the least Vopěnka cardinal $\delta$. For $A\subseteq V_\delta$ let $E(A)$ consist of the $(<\delta,A)$-extendible critical points. At each such $\kappa$ and each $\kappa<\lambda<\delta$ there is an elementary embedding from the rank $V_\lambda$ with predicate $A$ into a higher rank below $\delta$ with the same predicate, moving $\kappa$ above $\lambda$. By [Hamkins, Theorem 8](https://arxiv.org/pdf/1606.03778#page=7), each $E(A)$ is stationary.

The sets containing some $E(A)$ form a proper $\delta$-complete filter containing the tails. To intersect fewer than $\delta$ many requirements, code the predicates with ordinal tags and also name a bound on all tags, forcing the critical point above them. One can take a larger source height to read all the codes and then restrict the embedding to the requested rank and its image. To force a bound, for example, include its singleton as a separately tagged predicate. The named ordinal is fixed and the critical image is above the source height.

The least Vopěnka cardinal is nonmeasurable. Otherwise take a normal measure ultrapower $j:V\to M$ at $\delta$. The transitive target contains $V_\delta$ and is closed under $\delta$-sequences from $V$, hence agrees on families of $\delta$ structures in $V_\delta$ and on the small embeddings witnessing Vopěnkaness. Thus $M$ sees $\delta$ Vopěnka below $j(\delta)$, contradicting elementarity of leastness.

Consequently every filter-positive set can be split into two positive pieces. Otherwise restricting the filter to that set would give a nonprincipal $\delta$-complete ultrafilter. Repeating finitely, partition $\delta$ into $n$ positive cells. Write $C$ for this finite coloring. Every cell meets each $E(A)$ unboundedly, even when $A$ includes the coloring itself.

### Generating the finite system

Let $E_0$ be the inaccessibles below $\delta$, and let $E_{i+1}$ consist of critical points extendible for the predicates $C,E_0,\ldots,E_i$. These sets decrease and meet each cell unboundedly. Critical points here are inaccessible, for example by deriving a measure from an embedding of sufficiently high rank.

Pick $n$ successive marks, one at a time in $E_n$, using a different color each time. Take each above every point and endpoint so far. At the first mark just select the point. At the last just add the point. At each intermediate mark $b$ with zero-based index $i$, for every selected $a<b$ take a rank embedding with critical point $a$ moving it above $b$, restricting to

$$
f:V_{b+\omega}\longrightarrow V_{B_f+\omega},\qquad B_f=f(b).
$$

Require it to preserve $C,E_0,\ldots,E_{n-i}$. Before the step the old points belong to $E_{n-i+1}$. Use graphs as labels. Close the arrows under $f*g=f(g)$ when $B_g<A_f$. Include all domains, endpoints and critical points, and close the selected points under evaluation of the maps through their domain endpoints. The new points belong to $E_{n-i}$.

For clarity, the domain and image endpoints here are inaccessible. A smaller graph with $B_g<A_f$ and the set structures needed to check elementarity of that graph fit below $A_f$. Applying $f$ therefore preserves the required rank-embedding property for the predicates still being retained. This gives the square, injectivity and left distributivity. Graphs entirely below the critical point are fixed. In particular **every generated arrow preserves $C$**. The finite closure and cutoff argument is given below.

Every selected point other than a mark has an undo path to a mark. For generator data this holds because critical points and domains are already selected, and $B_f=f(A_f)$. Data of a product are obtained by evaluating its left factor on data of the right factor. Every remaining new point is obtained by evaluation as well. Fixed evaluations create no new point, and moved evaluations supply undo steps. Induct on the construction.

Each connected component therefore contains a mark, and color preservation prevents any component containing two marks. A mark cannot reduce to a smaller point, since that would lead to a strictly smaller mark of the same color. Thus the marks are exactly the roots, and reduction has unique normal forms. The cutoff guarantees that every point below a working mark was already present when the corresponding jumps were chosen. Restrict to the selected finite chain and renumber. All requirements follow.

### Finiteness and cutoff details

For a finite family of generators, in its product closure each genuine new child $h=f*g\ne g$ satisfies $A_f<B_h<B_f$. Indeed $B_g$ must be moved. In a forest assigning each new label one left parent from an earlier generation, no branch can be infinite. If the closure were infinite, some copier would have infinitely many distinct children. Choose $t$ least among the domain endpoints of all copiers admitting infinitely many distinct genuine children, whether assigned in this forest or not.

Any label with $B<t$ has a derivation using only copiers of domain $<t$. In a shortest term look on the left spine for a copier $p$ with $A_p\ge t$, choosing the one nearest the root. The term then has form $((p*g)*r_1)*\cdots*r_s$. For $s=0$ the small output forces $p*g=g$. Otherwise $A_{p*g}=p(A_g)<t$, so $A_g<c_p$. Every subsequent right argument ends below the preceding domain and is fixed by $p$. By left distributivity slide $p$ out to the root, one step at a time. At each step the required inner application is legal since that preceding domain is fixed, and the next domain stays below $c_p$. The small final endpoint forces $p$ to fix the inner term, contradicting minimality. If the spine contains no high copier, its right arguments have endpoints below $t$ and the same reasoning applies by induction. In particular, when every generator has $B<t$ or $A\ge t$, only generators with $B<t$ are needed for a small output.

The closure using only small-domain copiers is finite by finite branching, minimality of $t$ and descent of endpoints. Hence there are only finitely many possible right arguments for the proposed infinitely branching copier. This proves finiteness. Point closure is also finite. On a strictly increasing evaluation path a map cannot move a point twice since its first move leaves its domain.

At a new mark $t$ the old generators all end below $t$ and the new ones have domain $t$. Thus every label ending below $t$ is old. Also if $A_f<t$ and $f(x)<t$, some old arrow with the same domain gives that value. Use the same slide on a high copier along the left spine. Once the expression is $p*r$, we have $A_r=A_f<c_p$, so $(p*r)(x)=p(r(x))=r(x)$ when the result is below $t$. Repeat on the shorter term. In the absence of a high copier the leftmost generator and the right arguments are old. A high-domain arrow can produce a low value only by fixing the input. Applied to product data and point closure these observations prove that no new point below $t$ appears.

## 5. Strength audit

* **Delete product closure.** A direct finite construction appends separate consecutive copies of the suffix $[a,b]$ after each working root $b$, one for each $a<b$. Use the identity below $a$, then that copy, and append a new root after all copies. Every new nonroot has a unique immediate predecessor. Thus confluence and the supply of jumps alone are easy.
* **Delete unique normal forms.** The uncolored question still has the rapid growth argument in [§3](Comparisons.md#3-a-bounded-number-of-marks-supplies-the-cube). The four-root examples distinguish the conditions on given tables. They do not separate the two existence principles.
* **Current gap.** The graph records a canonical partition, which suffices to extend arbitrary information on roots. A relation obtained by pulling back along the partition can also lose too much information. In particular the induced action on the roots after normalization is the identity. The cube result alone cannot give a Vopěnka reversal. A useful next target is to construct unique normal forms uniformly from uncolored solutions, or to exhibit an obstruction that persists after allowing larger uncolored solutions.

The comparison literature includes [Laver on application](https://arxiv.org/abs/math/9204204), [Dougherty on critical points](https://arxiv.org/abs/math/9503204) and [Friedman on embedding axioms](https://fomarchive.ugent.be/2005-August/009023.html). I have no priority claim. The candidate meets the structural aim more directly than the greedy formulation. The proposed set-theoretic lower bound uses the copying and distributivity laws even with arbitrary marks. It leaves the additional strength of unique normal forms unresolved.

