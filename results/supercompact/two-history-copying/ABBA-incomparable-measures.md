> **Provenance.** Imported 2026-12-31. Source: branch cardinals/two-history-copying, commit ca70cfa997c5, path jobs/2026-12-27-two-history-copying/ABBA-incomparable-measures.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped, one working word changed. Not peer reviewed.

# Breaking ABBA with two normal measures

Supercompactness program · 26 December 2026 · Proof draft  
Follow-up to *Two histories of one copied graph*, §6 · [Project criteria](../../../method/criteria.md)

## Result

**Relative to one supercompact, there is a forcing extension with two Mitchell-incomparable normal measures on the same supercompact $\kappa$ whose ordinary ultrapower maps satisfy**
$$
\boxed{ABBA(\kappa)<BABA(\kappa).}
$$
Here $uv(x)=u(v(x))$. Each letter is the actual well-founded ultrapower map of the ambient universe. We apply the rightmost letter first. No letter stands for a copy of a graph.

In fact all finite words, including the empty word, have distinct values at $\kappa$. There are two ways to see the order information.

* **Compare points.** Write the word as $B^{d_0}AB^{d_1}\cdots AB^{d_k}$. Its position is determined by the ordinary lexicographic order of $(k,d_0,\ldots,d_k)$. The two keys in the question are $(2,0,2,0)$ and $(2,1,1,0)$.
* **Test a copied graph.** A single copy of the ordinal graph of $B$ by $B$ fixes every point whose word begins in $A$ and moves every point whose word begins in $B$. The test works again after any known prefix. Section 5 explains how to realize it with two supercompactness images of a single source map.

For a normal pair on a measurable cardinal it suffices to start with a strictly Mitchell-increasing chain of normal measures of order type $\kappa$ on $\kappa$. The proof separates the algebra, which already works in the ground model for a nonnormal sum, from a known forcing theorem that makes both maps normal ultrapowers. It gives no assertion that an arbitrary supercompact already has such a normal pair.

## 1. The sum and the absorption it uses

Work in ZFC. Take a normal measure $D$ and normal measures $U_i$ on $\kappa$ for $i<\kappa$, with $D\triangleleft U_i$ and $U_i\triangleleft U_j$ whenever $i<j$. All normal measures here are nonprincipal and $\kappa$-complete when on $\kappa$. The relation $P\triangleleft Q$ means $P\in M_Q=\operatorname{Ult}(V,Q)$. The extra bottom element costs nothing since $1+\kappa=\kappa$.

Write $B=j_D$ and $L_i=j_{U_i}$. Take the sum $S$ on $\kappa\times\kappa$ given by
$$
 X\in S \ \Longleftrightarrow\quad
 \{i<\kappa:\{t<\kappa:(i,t)\in X\}\in U_i\}\in D .
$$
This is a $\kappa$-complete ultrafilter. Identify its domain with $\kappa$ by a bijection and put $A=j_S$. Define $F_x(i)=L_i(x)$ for an ordinal $x$. Then
$$
 \boxed{A(x)=[i\mapsto L_i(x)]_D=B(F_x)(\kappa).} \tag{1}
$$
Indeed a function on the product is sent to the $D$-class of the $U_i$-classes of its sections. For ordinals below the image of $x$, this identifies the order with the $D$-product of the ordinals $L_i(x)$. Every such choice of section classes has representatives by choice. The last equality uses normality of $D$.

On the orbit of $\kappa$ we will use
$$
 B L_j(x)=L_j(x),\qquad L_i L_j(x)=L_j(x)\quad(i<j). \tag{2}
$$
Here is a local proof that avoids any global finiteness theorem. Every normal ultrapower $e$ at $\nu<\kappa$ fixes $\kappa$ by inaccessibility. It commutes with every $\kappa$-complete ultrapower $J$ on $\kappa$. Indeed $J$ fixes the small measure and $M_J$ is closed under $\kappa$-sequences, so the internal small ultrapower agrees with the external one on $M_J$. For each argument in $M_J$ the functions on $\nu$ into its transitive closure are all available. Elementarity gives the commutation. Thus $e$ fixes every ordinal $x$ generated from $\kappa$ by our letters.

For $P\triangleleft Q$ on $\kappa$, represent $P$ in $M_Q$ by $\nu\mapsto P_\nu$ with $P_\nu$ normal on $\nu$ almost everywhere, using $[\mathrm{id}]_Q=\kappa$. The internal $P$-ultrapower fixes $j_Q(x)$ by Łoś, since $j_{P_\nu}(x)=x$ almost everywhere. Closure under $\kappa$-sequences gives exactly the external ordinal calculation. This proves (2). In particular the same argument at $x=\kappa$ works for **any** comparable normal pair.

## 2. Why one step past the sum matters

Let $x$ be an orbit point moved by $B$. Every $L_j$ moves $x$, since otherwise (2) would give $B(x)=x$. For $i<j$ and finite $n$ we have
$$
 B^n(x)<L_j(x),\qquad
 L_i B^n(x)<L_i L_j(x)=L_j(x). \tag{3}
$$
The first inequality follows by applying $B^n$ to $x<L_j(x)$ and using (2). In particular $F_x$ is strictly increasing, and $A(x)>L_i(x)$ for each $i$ by (1) and the tail above $i$.

The key is that **$B$ fixes every entry of $F_x$**. As $B$ fixes the indices below $\kappa$, we have $B(F_x)\upharpoonright\kappa=F_x$. Applying $B$ to this equation gives
$$
 B^2(F_x)\upharpoonright B(\kappa)=B(F_x).
$$
The two functions agree at $\kappa+1$, while the argument $B(\kappa)$ itself is beyond that agreement interval. Taking the $D$-product of (3) with $j=i+1$ gives the first step of the calculation.
$$
 \begin{aligned}
 A B^n(x)
   &< B(F_x)(\kappa+1)\\
   &= B^2(F_x)(\kappa+1)\\
   &< B^2(F_x)(B(\kappa))=B A(x).
 \end{aligned} \tag{4}
$$
The strict second comparison uses $\kappa+1<B(\kappa)$ and strict increase of $B^2(F_x)$. In the first comparison the index $\kappa+1$ is $[i\mapsto i+1]_D$. No interchange of two varying ultrapower limits is involved.

The case $n=0$ proves that $A(x)$ is moved by $B$. Also $B(x)$ is moved by $B$ by strict increase. Starting with $\kappa$, induction therefore makes (3) and (4) available at every word value. In particular, with $x=BA(\kappa)$ and $n=1$, (4) gives the desired strict inequality.

**Control.** With a constant inner measure $U$ above $D$, the sum acts on this orbit as $B j_U=j_U$. Its sequence $F_x$ is constant. Both strict comparisons in (4) lose their justification and the old absorption law returns. Varying the inner measure along a chain lets the copy of the sequence acquire new, ordered entries even though $B$ fixes each old entry.

## 3. All words and a one-letter observer

**Order proof.** Each letter strictly increases every orbit point. Among words with $k$ copies of $A$ and $n$ copies of $B$, moving each $B$ to the left increases the value by (4). Hence their values are at most
$$
 B^n A^k(\kappa)< A^{k+1}(\kappa),
$$
where the last step uses (3) and $A(x)>L_0(x)$. This orders words with different numbers of $A$'s.

For equal numbers of $A$'s cancel the common initial word by strict increase. If one word is exhausted the other has only $B$'s left. Otherwise compare a remaining word beginning with $A$ to one beginning with $B$. If both have $r\ge 1$ copies of $A$ left and the first has $m$ copies of $B$, its value is at most
$$
 A B^m A^{r-1}(\kappa)< B A^r(\kappa)
$$
by (4). The second word has at least this latter value, by deleting extra $B$'s. This proves the advertised lexicographic rule. Thus the two maps freely generate a monoid, and even evaluation just at the starting point is injective.

**Graph proof.** Use $\rho=(2^\kappa)^+$ and $g_i=i\upharpoonright\rho$ on ordinals for $i=A,B$. All the maps here fix $\rho$. For $\alpha<\rho$ the ordinal $J(\alpha)$ has cardinality at most $2^\kappa$ by counting functions, and $J$ is continuous at $\rho$ by cofinality. Define
$$
 C_i(u,v)=[G_u(g_i)(G_v(\kappa))>G_v(\kappa)]
$$
where $G_w$ denotes the ordinary word of embeddings. On the empty word $G_{\varnothing}$ is the identity. These are also the answers obtained by copying full graphs restricted to $V_\rho$ and testing only ordinal arguments. Evaluation, restriction to ordinals, order and the location of the first moved ordinal are preserved at the relevant bounded domains. We do not assume that a composite is elementary from $V$ into its final range.

Here is the complete rule when the point word extends a known prefix $p$ and the graph history is $pB$.

| Point history $v$ | $C_A(pB,v)$ | $C_B(pB,v)$ |
|---|---:|---:|
| $p$ | 0 | 0 |
| $pAq$ | 1 | 0 |
| $pBq$ | 1 | 1 |

Cancel $p$ from both histories by preservation of evaluation. Both copies by $B$ fix $\kappa$ because their first moved ordinal is $B(\kappa)$. Both move $B(y)$ for $y=G_q(\kappa)$ because both originals move $y$. At $A(y)$ equation (1) gives
$$
 B(g_i)(A(y))=[j\mapsto g_i(L_j(y))]_D .
$$
For $i=B$ this is $A(y)$ by (2). For $i=A$ it is larger since $A(L_j(y))\ge A(y)>L_j(y)$ for every $j$. This proves all entries. In particular
$$
 \boxed{C_B(B,ABBA)=0,\qquad C_B(B,BABA)=1.} \tag{5}
$$
The one-point tree remains the simplest possible one with both maps active. Both originals move $\kappa$, and every nonempty copy fixes $\kappa$.

## 4. Making both measures normal

Assume first $2^\kappa=\kappa^+$. The theorem numbers below refer to the linked arXiv version. In one extension by Woodin's fast function forcing at $\kappa$, apply [Hamkins, *The Lottery Preparation*, Fast Function Theorem 1.5 (Woodin), arXiv v1](https://arxiv.org/pdf/math/9808012#page=7) to $S$ and $D$. For each ground ultrapower $j$ on $\kappa$ choose a lift $j^*$ with $j^*(f)(\kappa)=[\mathrm{id}]$ for that particular ultrafilter. The same source generic $f$ is used in both cases. The target generics can differ. In the sum case use the identity seed after coding the product domain onto $\kappa$.

The point of prescribing the seed is that $\kappa$ now generates the entire lifted target. Ground names in the target are generated by the old seed, which is recovered from $\kappa$ and $j^*(f)$. Thus the factor from the ultrapower by the derived **normal** measure at $\kappa$ is onto. This last conclusion is part of Theorem 1.5. Merely projecting the original sum to its normal measure would not justify preserving its action.

The lifts agree on all ground arguments with their respective old maps. All ordinals and the sets $g_A,g_B$ are ground objects. Consequently every word value and every copied ordinal graph used in §3 is unchanged. This includes the action at points supplied by the other lift. If the new normal measures were comparable, absorption at $\kappa$ from §1 would give $AB(\kappa)=B(\kappa)$ or $BA(\kappa)=A(\kappa)$. Either equality contradicts §3.

For the chain-only consistency bound, one may first collapse the old size of $\mathcal P(\kappa)$ to $\kappa^+$ by partial functions of size $<\kappa^+$ from $\kappa^+$ to that size. The forcing adds no $\kappa$-sequences of ordinals. Thus all the ultrafilters on $\kappa$ used above remain measures with the same ordinal calculations. The images of ground ordinal graphs are also unchanged, since membership and evaluation use only functions on $\kappa$ into ground sets. Alternatively the representations of the earlier measures in the later ultrapowers are preserved, using that there are no new subsets of $\kappa$ or new functions on $\kappa$ into a ground set.

**Starting with one supercompact and retaining it.** If needed, first make supercompactness indestructible under $<\kappa$-directed closed forcing by the Laver preparation or [Hamkins's supercompact lottery preparation](https://arxiv.org/pdf/math/9808012#page=1), then perform the same collapse. A union gives a lower bound for any directed family of size $<\kappa$. Work in the resulting model before fast function forcing.

Use a [supercompact Laver function](https://arxiv.org/pdf/math/0211419) $\ell$. Given a sequence of previously selected normal measures of length $\xi<\kappa$, choose a supercompactness embedding $J$ with $J(\ell)(\kappa)$ equal to that sequence. Let $Q$ be the normal measure derived from $J$ at $\kappa$. In the factorization $J=k\circ j_Q$, the map $k$ fixes $\kappa$ and every subset of $\kappa$ in its domain. Both models have all subsets of $\kappa$ by closure. Consequently $k$ fixes each family of subsets of $\kappa$ in its domain as well, by testing membership on every subset. The preimage $j_Q(\ell)(\kappa)$ of the sequence therefore consists of exactly the previous measures. All of them belong to $M_Q$. Recursion gives the desired chain. Finally Fast Function Theorem 1.8 in *The Lottery Preparation* preserves supercompactness while Theorem 1.5 supplies the two normal lifts.

## 5. Optional transfer to two copies of one graph

The preceding argument already answers the normal-measure question. This section gives the extra realization in the [copy-tree setting](../finite-operations/supercompact-copy-trees.md). It uses the synchronization idea of *Two histories of one copied graph*, §5. The outer copiers and the two local normal measures have different jobs.

Write $W=V[f]$ for the last extension of §4 with $\kappa$ still supercompact. There is a set map $G$ on $V_{\kappa+\omega}^W$ and a pair of supercompactness embeddings
$$
 J_A,J_B:W\longrightarrow M,\qquad J_A(\kappa)=J_B(\kappa)=\delta
$$
agreeing on ordinals. In $M$, at some $\kappa<\mu<\delta$, the two maps $G_i=J_i(G)$ give **all** the word comparisons and the table of §3 at $\mu$. For the graph tests use $J_i(G\upharpoonright V_\kappa^W)$. These full maps may move ordinals below $\mu$.

### Selecting the pair

Let $R(\nu)$ mean that there is a pair of normal measures on $\nu$ with the order formula and three-row table of §3 at $\nu$, using $(2^\nu)^+$ for the ordinal restriction. This is a set property. We have $R(\kappa)$, so there are unboundedly many such $\nu<\kappa$. Indeed take a supercompactness target closed far enough to contain the witnesses and compute the relevant subsets and functions at $\kappa$ correctly. There $\kappa$ witnesses existence above any specified bound below $\kappa$, and reflection suffices.

In $W$ start at $b_0=0$. Take the least $\nu_\eta>b_\eta$ with $R(\nu_\eta)$, then the least inaccessible $\theta_\eta>\nu_\eta$, and put $b_{\eta+1}=\theta_\eta$. Take suprema at limits. This defines the locations independently of any choice of measures. Fix in $V$ a forcing name for an assignment of witnessing pairs to these locations. The preceding argument works in every fast function extension, so the maximum principle supplies a name.

Use [Fast Function Theorems 1.8 and 1.11 and the latter's proof](https://arxiv.org/pdf/math/9808012#page=11). Start with a supercompactness measure extending a ground one, concentrating on its ground domain. The small-value case of flexibility gives a lift with $J_A(f)(\kappa)=0$ and the same target. For $J_B$ use the same construction with the same auxiliary condition and tail and the value 1 instead. Equivalently switch 0 and 1 at the single coordinate $\kappa$ in the target generic. The switch is an automorphism since the closure-point tests are unchanged. It fixes the images of individual ground conditions. The two lifts agree on $V$, their targets are identical, and the seed is preserved. In the seed-hull argument for the second lift the first generic is recoverable by the same switch, since the hull contains $\kappa$.

Define one system in $W$. At boundary $b_\eta$ skip the location unless $f(b_\eta)$ is defined and equal to 0 or 1. Evaluate the assignment name with this one coordinate normalized to 0, in the same extension. Use 0 to select the first measure and 1 the second, according to the original bit at the boundary for $\nu_\eta$. The map $G$ is the restriction to $V_{\kappa+\omega}^W$ of the finite-support product of the selected measures, in increasing order of their cardinals.

In both target schedules $b_\kappa=\kappa$ by continuity. At this boundary the normalized generics agree and the assignment names agree because they are images of a ground object. Thus at $\mu=\nu_\kappa$ the two systems use opposite entries of **the same pair**. The first uses $A$ and the second uses $B$ in the order convention of §3. Earlier support is common and bounded by $\kappa$, and all later support lies above $\theta=\theta_\kappa$.

### Checking that the other coordinates do not alter the test

Here are the product details needed for this use. Representatives use finitely many coordinates, the earlier measures giving the outer quantifiers. Pass between finite supports by dummy variables. Finite products satisfy Łoś and the transition maps are elementary, hence so is the direct limit map. A descending countable sequence in the limit would involve a countable union of supports. Assign its coordinates in increasing order, keeping all countably many measure-one comparison conditions true on the remaining sections. Countable completeness allows each choice. Each comparison is finished after its last coordinate, which gives an actual infinite descent. Thus the collapse exists.

The product fixes $\kappa$ in the source. Each representative below its image has range bounded in $\kappa$ after modification on a null set, by finite support and regularity. For fixed $\alpha<\kappa$, coordinates above an inaccessible cutoff between $\alpha$ and $\kappa$ can be dropped from functions into $\alpha$ by completeness, starting at the last coordinate. There are fewer than $\kappa$ remaining representatives by inaccessibility of $\kappa$. Hence the image of $\alpha$ is below $\kappa$, proving the claim. This also justifies the stated rank restriction, whose target is the corresponding rank in the transitive collapse.

Work now in $M$. Write $H$ for the earlier product and $L_A,L_B$ for the local normal maps at $\mu$ in this paragraph. All fix $\theta$, and $H$ fixes $\mu$ by smallness. On ordinals, subsets and ordinal graphs on $\theta$ the full action of each letter is $H L_i$. In detail, for representatives of ordinals below the image of $\theta$, higher coordinates drop out by completeness, and membership in images of subsets and graphs is then tested without them. For the remaining supports, curry the last coordinate at $\mu$. The resulting representatives are functions on finite earlier supports with values in the local target. For ordinals all such ordinal-valued functions are available, and membership tests use the same earlier quantifiers. This computes exactly $H$ applied to the local image, including the image of $\theta$ itself.

The earlier system has its defining parameter in $V_\mu$ and is fixed by $L_i$. Its entire ultrapower calculation on any argument in the local target agrees there with the external calculation. All functions on finite earlier supports into the transitive closure of that argument are available by $\mu$-sequence closure, and the same supports and comparison relations give the same collapse. Thus $H$ commutes with each $L_i$ on sets. In particular $H$ fixes the whole local point orbit pointwise, and the ordinal graph $h=H\upharpoonright\theta$ satisfies $L_i(h)=h$ by the same internal computation.

Put $l_i=L_i\upharpoonright\theta$. The full ordinal graph on $\theta$ is $h\circ l_i$. The graph copied by $u$ on that interval is therefore
$$
 H^{|u|}\big(h\circ L_u(l_i)\big).
$$
At any local orbit point $z$, the outer $H^{|u|}$ preserves a move or a fixed point because it fixes $z$. The same is true of postcomposition with $h$, which fixes $z$ and is increasing. Hence the full answer is exactly the local answer. The local table computed with $(2^\mu)^+$ agrees with the one on $\theta$ by restriction. In fact every local copied-graph observation on this orbit transfers. The one-point tree and (5) follow.

## 6. Scope and next question

The older grids use comparable measures or fixed finite blocks from a single chain. Their obstruction is the ordinal-addition identity $xyyx=yxyx$, discussed for instance by [Choffrut](https://arxiv.org/pdf/2404.13661#page=1). The new ingredient here is the varying inner measure in (1). The strict inequality (4) is already present before normalization. The forcing and seed arguments are established tools. The [Ultrapower Axiom implies comparability of normal measures](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf), so the normal-pair conclusion cannot coexist with that axiom. I checked the project copy-tree, lift-table and two-history work and searched for composition identities, free actions of normal ultrapowers, Mitchell chains and sums. I found no exact earlier version of this orbit calculation. Priority is open.

**Finite check.** Given two distinct words of length at most $n$, can a graph history of length at most $n$ and one of the two original graphs distinguish them? Yes for this construction. Take their longest common prefix $p$ and test $pB$ using the appropriate column of §3. For $ABBA,BABA$ use just $B$ and the second column. I checked the finite keys through length 9 and the longest-common-prefix test on all 522,753 unordered pairs among these 1,023 words. This checks the finite rule only. The promised rows have an elementary simulation by reading the next symbol. The lexicographic order and this separation test both admit proofs in PA. Neither supplies a consistency or soundness bound.

**Decision.** The four-letter obstruction is removed. Redirect the independence search away from word separation alone. The next algebraic question is what restrictions hold on the other entries of $C_i(u,v)$ once the point order and the three rows above are fixed. For instance, with the point beginning in $B$ and the graph history beginning in $A$, which later $A$'s in the point can make that graph move it? This draft fixes the prefix tests and does not classify the entire two-input table.

