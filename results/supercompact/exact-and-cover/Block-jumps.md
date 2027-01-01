> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/Block-jumps.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for two upper bounds for Blocks in section 2, which are checked by a second reader (Claude, claude-opus-5-6): ZFC with "for every n some cardinal satisfies H_n" proves Blocks; and ZFC with one Vopěnka cardinal proves Blocks, assuming a published theorem of Hamkins. Everything about Cuts stays draft. Changes at import: 4 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-bj-upper-vopenka-summary.md](../../../reviews/2026-12-31-claude-bj-upper-vopenka-summary.md), for those two bounds only.

# Copying jumps in blocks

29 December 2026 · Algebraic alternative · Paper argument for review

The only operation here is copying one jump by another. It avoids the arbitrary test permitted in the two greedy approaches. The upper hypothesis is **stronger** than one supercompact. The obstruction appears even before the first mixed products. I would keep this as a comparison with the project's UNF investigation.

## 1. The rule

Use the following finite partial algebra on a finite chain. Each label $f$ carries a strictly increasing map from the prefix ending at $A_f$ into the chain. Put $B_f=f(A_f)$. There is a first moved point $c_f$, and $f(c_f)>A_f$. Maps may have several labels.

Exactly when $B_g<A_f$ there is a product $f*g$. Require
$$
 (c,A,B)_{f*g}=f((c,A,B)_g),\qquad
 (f*g)(f(p))=f(g(p))\quad(p\le A_g).
$$
Use coordinatewise action on triples. Left multiplication is injective on its domain and fixes $g$ if $B_g<c_f$. Require left distributivity
$$
 f*(g*l)=(f*g)*(f*l)
 \qquad(B_l<A_g,\ B_g<A_f).
$$

**Play a block.** Begin with an increasing list $S[0],\ldots,S[h]$ starting at the least point. Use a succession of designated jumps whose domains end strictly above the current list and all earlier designated endpoints. Each jump acts on the entire current list, replacing it by its image.

1. The first jump of block one starts moving at $S[0]$. For each subsequent block its first jump starts moving at **the domain endpoint of the preceding block's first jump**.
2. Complete a block with $h$ further jumps. For $r=1,\ldots,h$ start moving at entry $r$ of the then current list.

**Question.** Can one play $h$ blocks for every $h\ge1$? Call this Blocks. There is an optional stronger rule, Cuts, in §3. The check is primitive recursive. For $h=1$ take $S=(0,1)$ on the chain through 9. Use the designated maps $(3,4,5)$ and $(0,1,2,3,7,8,9)$, both listed from input 0. The product of the second with the first has domain endpoint 2 and list $(3,7,8)$. No other products are required. The successive lists are $(3,4)$ and $(3,7)$.

The point is the placement of the next starting point. It lies *above* the previous source list but *below* the list produced by the previous block. This lets the new map fix that source yet raise the old domain. Removing the product rule leaves a direct finite construction. At each jump fix all earlier points below its prescribed start and send the remaining suffix of its domain to a fresh interval.

## 2. A sufficient hypothesis stated in terms of supercompactness measures

Write $H_1(\kappa)$ for supercompactness. Given $H_n$, put $D_n^\kappa=\{\alpha<\kappa:H_n(\alpha)\}$. Define $H_{n+1}(\kappa)$ by requiring, for each $\theta>\kappa$, a normal fine $\kappa$-complete ultrafilter $U$ on $P_\kappa\lambda$ and an ordinal $\eta$ such that
$$
 \theta<\eta,\qquad |V_{\eta+\omega}|\le\lambda,\qquad
 \eta\in j_U(D_n^\kappa).
$$
Use uncountable cardinals as candidates throughout. This is a working definition here. For comparison, [Lubarsky and Perlmutter on hypercompactness](https://www.math.fau.edu/people/faculty/lubarsky/on-extensions-of-supercompactness.pdf) ask about the original critical point in the target. Here we need a further cardinal above the whole old configuration. The recursion is first-order uniform. Compute the truth values for all finite indices at each cardinal by recursion on the cardinal. The step tests membership in the ultrapower image of a set of smaller cardinals, using only set parameters.

The uniform sufficient assumption is
$$
 \forall n\ge1\ \exists\kappa\ H_n(\kappa).
$$
This already entails many supercompact cardinals. Indeed $H_{n+1}(\kappa)$ makes $D_n^\kappa$ unbounded in $\kappa$, since any bound below $\kappa$ would be fixed. In the target, $\eta$ actually satisfies $H_n$ by elementarity of the defining recursion.

**Construction.** To get $h$ blocks choose a starting $H_{h+1}$ cardinal with at least $h$ larger supercompacts, possible using $H_{h+2}$. Make these the initial list in order. Work one embedding at a time, passing into its transitive target after every jump.

Suppose the new main critical point satisfies $H_{n+1}$ and all positive-index entries are supercompact in the current universe. Choose $\theta$ strictly above all earlier data and the list, and obtain $j,\eta,\lambda$ as above. Use $A=\eta$ for the new domain. In the target $M$ there is a genuine rank embedding
$$
 j\upharpoonright V_{A+\omega}:V^M_{A+\omega}\longrightarrow V^M_{j(A)+\omega}.
$$
In fact $M$ contains the old rank and the restricted graph by $\lambda$-sequence closure. The old rank has size at most $\lambda$, and the graph is a list of that many pairs of elements of $M$. Elementarity for the rank structures follows by relativization. The critical image exceeds $A$. Earlier graphs are retained as the very same graphs, since the new universe agrees through their ranks. Update the entries by $j$. The positive-index entries remain supercompact by elementarity, and $A$ now satisfies $H_n$ in $M$.

Use ordinary supercompactness for each subsequent jump of this block. Its critical point is the current positive-index entry. Choose a limit ordinal for the domain endpoint with room for the previous graphs as explained below. Take enough closure for the whole domain rank with $\omega$ extra levels. The remaining entries stay supercompact in the successive targets. All these jumps have critical point above $A$, so they fix $A$ and preserve $H_n(A)$ by elementarity. This supplies the next main jump. Iterate finitely.

All chosen domain and image endpoints are limit ordinals. Whenever $B_g<A_f$, a graph on $V_{A_g+\omega}$ into $V_{B_g+\omega}$ has rank at most $B_g+\omega+O(1)$. To guarantee room under products use endpoints divisible by $\omega^2$ throughout, choosing $\xi+\omega^2$ for an arbitrary edit above the preceding data. This property is absolute in the ranks used and is preserved by the ordinal maps. Thus $B_g+\omega+O(1)<A_f$. In particular evaluation of the graph, as well as the set structures needed for its elementarity, is available. At each stage the earlier ranks and all their graph conditions agree in the new target. The induction can be expressed in ZFC using set ultrapowers and finite sequences of rank embeddings. Equivalently, for a fixed finite construction work in the iterated transitive targets of the successive set ultrafilters.

In the last universe use $f*g=f(g)$ on actual graphs, with the indicated domain rule. This gives all the equations in §1. Close the finite family under products, then close the endpoint, critical and starting points under the maps. Here is why the result is finite.

* A genuinely new product $f*g\ne g$ has $A_f<B_{f*g}<B_f$. In a forest with left parent $f$ there is no infinite descending branch. If infinitely many labels were generated, some left factor would have infinitely many children. Take $t$ least among the domain endpoints of such copiers.
* Any output ending below $t$ has a derivation using only copiers with domain below $t$. In a shortest derivation follow the left spine to the first high copier $p$. If its product is the output, its right operand was fixed. Otherwise in $((p*g)*r_1)*\cdots*r_s$ the domain of $p*g$ is below $t$, so $A_g<c_p$. The first $r_1$ ends below that fixed domain and is fixed by $p$. Slide $p$ out by distributivity. At each following step the preceding domain is below $t$, hence again fixed, so the next operand is fixed. At the root the whole inner result was fixed, shortening the derivation. If there is no high copier on the spine, apply the same argument to the smaller right subterms, whose endpoints are below $t$.
* The subconstruction using only smaller copiers has finite branching by minimality and finite depth on each branch by descent of endpoints. Hence only finitely many right operands are available below $t$, a contradiction. Point closure is finite since a move sends a moved point beyond its whole domain and cannot move it again along an increasing path.

This is the finite closure argument of [the UNF note, §4](../../unf/copying-jumps/Normal-forms.md). Renumber the finite points in order. The starting list still begins at the least point because no designated critical point is smaller, and neither products nor evaluation can create smaller points.

**A familiar ceiling.** A Vopěnka cardinal $\delta$ suffices for the hypothesis inside $V_\delta$. Use [Hamkins, Theorem 8](https://arxiv.org/pdf/1606.03778#page=7) on predicate extendibility. The supercompacts are unbounded there, by deriving supercompactness measures from rank embeddings with sufficiently large source. Inductively name the unbounded set $D_n^\delta$ calculated in $V_\delta$. For a critical point $\kappa$ extendible for this predicate, choose $\eta$ from the predicate above the given bound, then $\lambda\ge|V_{\eta+\omega}|$, all below $\delta$. Take a predicate-preserving rank embedding $e$ moving $\kappa$ past a source containing $V_{\lambda+\omega}$ and the objects in the measure calculation. It has $\eta\in e(D_n^\kappa)$. Derive $U$ using $e''\lambda$. The factor from the derived ultrapower to the larger rank fixes ordinals through $\lambda$, since the order types of the intersections of the seed with $e(\xi)$ give each $\xi\le\lambda$ in its range. Thus $\eta\in j_U(D_n^\kappa)$. Only the ultrapower of the sufficiently large source rank is needed for that fact. Its calculation of membership agrees with the full one by bounding representatives by $\kappa$ for elements below $j_U(\kappa)$. There are unboundedly many such critical points. This gives the induction.

## 3. Cuts and the link to the lower-bound project

For **Cuts**, take the labels in the product closure of just the designated jumps. For each such $f$ and each designated domain endpoint $u$ with $c_f\le u\le A_f$, require a labelled restriction $g$ to the prefix through $u$. Require it to agree on points and on all products with right operands ending below $u$. Require the same after every common sequence of left multiplications for which both images exist, on the entire new domain of the shorter map. This last condition is finite, by reachability on pairs of labels. There is no demand to start the restriction rule again from the extra labels.

The upper proof still works. After the first product closure take the indicated restrictions of rank graphs to $V_{u+\omega}$, then close the enlarged finite list under products once more. Restrictions transport to actual restrictions by elementarity. The point closure can be postponed to the very end. The new jumps still have critical image strictly above their shortened domain.

Here is the reason for this variant. Regard each completed list as a column. Save each intermediate jump witnessing the start of the next column and, at each edit, replace the active witnesses $f$ by $g*f$, with $g$ the edit. At the next block use the new main map $J$ and the maps $J*f$ for all earlier incoming full witnesses. Their domains reach beyond the previous column, since the minimum incoming domain is exactly the preceding main domain. The edits fixed those domains. The new main map raises them all and fixes the earlier sources. Before edit $r$ the saved witnesses agree on the first $r$ entries with the final column and their endpoints are below its new entry $r$.

This is precisely the array construction in [UNF-reflection, §2](../../unf/copying-jumps/UNF-reflection.md). The coherence proof in [UNF-sets, §1](../../unf/copying-jumps/UNF-sets.md) uses the same edits. The special reserve jump in §5 of that note can be dispensed with for Cuts. In its notation $S<C<T<U$, keep $J:S\to U$ for the comparison itself. At the common query take $K$ to be the identity word. For the short arrow that must end before time $J(T_0)$, restrict $J$ at the main domain of the block immediately after $C$. This domain lies strictly between $C_h$ and $T_0$. The restriction carries the entire source record, ends before the query, and retains that property after transport. In [UNF-embeddings, §5](../../unf/copying-jumps/UNF-embeddings.md) the graph used as a parameter at that time must likewise be the restricted one. It acts identically on the required lower supports.

This is a proposed adaptation of the existing lower proof. I have not audited all later uses of the comparison, and claim no new reflection theorem here. In particular neither Blocks nor Cuts is asserted to imply UNF. The finite question asks for selected jumps, with no root confluence or general supply at every earlier point.

**Decision.** The interesting open step is to remove the demand that the next useful supercompact lie between the old list and the current domain inside the target. A supercompactness embedding alone puts its own critical image on the wrong side of that domain. A different attempt to keep taking external embeddings instead leaves mixed products whose source model need not contain the graph to be copied. Neither issue is settled. This is a separate lead above the target range.
