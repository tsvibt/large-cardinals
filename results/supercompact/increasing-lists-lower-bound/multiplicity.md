> **Provenance.** Imported 2026-12-31. Source: branch cardinals/deletion-supercompact, commit 4cc61ff2e11b, path jobs/2026-12-31-deletion-supercompact/multiplicity.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A weaker sufficient hypothesis on the jump labels

31 December 2026 · Paper argument

Here is a robustness check on the use of D. Keep the ordinary labeled jump laws and long marked supply of [geometry.md](geometry.md), including the laws on products. Replace endpoint injectivity by this condition for one **fixed** positive integer $l$ throughout the arbitrarily long systems.

> At most $l$ real jumps have any prescribed triple $(B(g),c(g),g(c(g)))$.

Then the full joint lower bound in [README.md](README.md) still follows. This allows unbounded multiplicity at a single endpoint as the critical point or its image varies. One can weaken the hypothesis further by only imposing the bound for jumps having one additional prescribed evaluation $g(d)=e$ with $c(g)<d<A(g)$. More precisely, require for **each** tuple $(b,c,c',d,e)$ with $c<d$ that at most $l$ jumps satisfy
$$
 B(g)=b,\quad c(g)=c,\quad g(c)=c',\quad d<A(g),\quad g(d)=e .
$$
We prove this last version. All inverse images and evaluations are in the original chain. For fixed $l$ the multiplicity assertion is available in the calculus by a clash on $l+1$ witnesses, since positive pairwise denials of equality imply literal distinctness at identity. No inference from mere external finiteness of the tables is used.

## Ordering finite sets of maps

Use [cover.md](cover.md) with its cuts and parameters. In the formula $L$ there retain the particular jump as a variable and write $L_g(f)$ for the graph condition with $d$ such that $g(d)=n$. For fixed $g$ it specifies at most one partial function by strict increase and extensionality. For a key
$$
                  (b,c,c',d),\qquad n<b,\qquad c,c',d<b,
$$
let $H(b,c,c',d)$ consist of all partial functions $f\in\mathcal A$ given by $L_g(f)$ for a jump satisfying the multiplicity display above with $e=n$. Here and below we require $c<d$. This defines an actual subset of $\mathcal A$ by external separation. It has at most $l$ members since any $l+1$ different functions would require $l+1$ different jumps. This argument makes only finitely many choices.

We want a well-orderable collection of such nonempty sets $H$. The following expands the minimum argument in [maps.md](maps.md). At the last coordinate use the predicate
$$
 P_3(d;b,c,c',p)\iff H(b,c,c',d)\ne\varnothing\ \land\
                                    H(b,c,c',d)\in X,
$$
including the displayed key inequalities, where $p=(n,\kappa,\gamma,X)$ and $X$ is represented below $n$. The notation for $H$ stands for its defining equivalence with an existentially quantified set. Next form $P_2(c';b,c,p)$ by existentially quantifying $d<b$ satisfying Basic and $P_3$. Form $P_1(c;b,p)$ in the same manner from $P_2$ by quantifying $c'<b$ satisfying Basic, and $P_0(b;p)$ by quantifying $c<b$ satisfying Basic. All these are fixed ambient formulas.

Require Basic on all four coordinates and a common $t>b$ satisfying all four $\mathrm{Strong}_{P_i}(t)$. Call this the key condition. It has no dependence on $X$. By external separation from $\mathcal P(\mathcal A)$ form the set $\mathcal H$ of all nonempty $H$ with a key satisfying this condition. For any nonempty $X\subseteq\mathcal H$ there is a lexicographically least qualifying key for a member of $X$.

Indeed choose the least first coordinate by the minimum proof for $P_0$ with the strengthened ceiling test. Any smaller Basic witness for $P_0$ can reuse that ceiling. Fix a witnessing ceiling for the least first coordinate. For each remaining coordinate in turn use the corresponding predicate with the preceding coordinates as parameters. They are all below the fixed ceiling. The same bad-row proof gives a minimum among Basic solutions below $b$, since the ceiling remains available for all smaller candidates. This proves the claim in four finite steps. For singleton $X$ assign the least key, then order $\mathcal H$ by these keys using external separation on its square. Different sets cannot have the same least key. The general case of $X$ proves well-ordering.

## The actual comparison

Run the strengthened counterexample of [cover.md, §3](cover.md) with $\mathcal H$ in place of $\mathcal F$ and an element missed by every function in $\bigcup\mathcal H$. Transport the defining formula and include Basic at both original lower cuts $m,n$ among the single-cut consequences carried in both assignments. The private array again provides Basic at $B(g)$ and all four Strong tests at the larger upper cut. The other key coordinates for the actual comparison jump are
$$
               c=m_0,\qquad c'=m_1,\qquad d=n_0,\qquad e=n_1 .
$$
These have the required Basic tests by the transported single-cut facts. The graph through the supposedly missed pair belongs to the corresponding high set $H$, and that set belongs to the high $\mathcal H$ by its defining formula. This contradicts the omission just as before. Thus all functions in the union together cover the target rank.

## Choice after the same collapse

Enumerate the well-ordered family $\mathcal H$ by an ordinal. For each index and each $x\in V_\kappa$ collect the values at $x$ of the functions in that finite set which are defined there. The result is a set of at most $l$ elements. After making the old $V_\kappa$ countable this yields, for each old rank, a cover by finite sets indexed by a well-order. No choice of orders within these sets has yet been made.

Here is the required pure-set argument. Fix one old rank $V_\gamma^V$ and **one** such indexed cover of the whole rank. Give each member its first covering index. Define a well-order of the rank recursively, appending each new rank layer after all lower layers. Within a layer order first by covering index. At a given index use the lexicographic order of the subsets of the lower layers, decided by the least member of the symmetric difference in the already constructed order. Distinct sets differ by extensionality, and all their members are in lower layers. This is a linear order within each finite group and hence a well-order there. At limits take the union of the preceding end extensions. The recursion uses the one cover, so no sequence of choices is needed. This well-orders the old rank in the extension.

Use the name argument of [choice.md, §2](choice.md) to conclude Choice for the extension. The remaining preservation arguments there are unchanged. In particular one does not need to postulate Choice for families of pairs. This extension does not establish the multiplicity hypothesis for general UNF. A bound allowed to grow arbitrarily with the size of a trial would not justify the fixed finite clash used at the start.
