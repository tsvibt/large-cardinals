> **Provenance.** Imported 2026-12-31. Source: branch cardinals/dd-orbits-and-extraction, commit 3489f689484b, path jobs/2026-12-27-cardinals-dd-orbits-and-extraction/DD-witnesses.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Reflecting shorter DD orbits under 2-hugeness

27 December 2026

**Result and barrier.** The selection in [DD-simultaneous.md](DD-simultaneous.md) can preserve and reflect the availability of shorter orbits, even those supplied by masks outside the right monoid currently being transported. One can also realize these witnesses on the chosen order. Doing both forces **every tail of the first gap of a $k$-pass starter to have order type at least $\omega^{k-1}$**. By comparison, the corresponding open gap is empty for first moves generated solely by answers to the starter and its descendants. The difference matters for any attempt to use more witnesses to make future answers available.

This is a conditional strengthening of the preceding draft construction. The only extra relation needed asks for one specified finite length of orbit with a first jump in a specified interval. The finite question stays unchanged. DD asks for a finite family of increasing lists, padded with a common marker $s$, with $h(0)>0$, $h^k(0)<s$ and a member $D$ answering each pair $A,B$ by
$$
                        \delta D=A(\delta B),\qquad DA=AB .
$$
Here $\delta$ is first move with default $s$, and products apply the right factor first. On two visible points all four lists $(),(0),(1),(0,1)$ work for $k=1$.

## 1. A reflection test involving only shorter widths

Use only the countable sort in the simultaneous construction. All ultrapowers used there have countably closed targets, and a countable record and its observations map pointwise under each embedding. There is no change of sort. Recall that a record includes the first move and the entire finite crossing orbit, together with countably many value and inverse observations. Proper actions cross from their first move to the marker in finitely many steps. An admitted record can be extended to answer a further countable request without raising its rank bound.

Inductively write $W_t$ for the **modified** completed pool at width $t$. For $a\le p<b\le t$ and a positive integer $l$, define
$$
 Q_l(t;a,p,b)\quad\Longleftrightarrow\quad
 \exists F\in W_t\quad
 \delta F=a,\quad p<F(a)<b,\quad F^l(a)<t .
$$
The conditions on the right refer only to basic data of one proper record. In particular no total action on the entire ambient order has to have been selected for it.

At width $s$, add the following test to admission of each proper record $A$. Whenever $A(a),A(p),A(b),A(t)$ are recorded with $A(t)<s$, require, for every positive $l$,
$$
 Q_l(t;a,p,b)\quad\Longleftrightarrow\quad
 Q_l(A(t);A(a),A(p),A(b)).                                      \tag{1}
$$
As $t\le A(t)<s$, both pools have already been computed. The other tests, on projection and transport of feasible tuples, are unchanged. All references to earlier pools and ranks now use the modified definition. Identity automatically satisfies (1).

Here are the checks on the use of 2-hugeness.

* In the absoluteness proof, the two transitive universes agree on both pools in (1) by induction on width. Thus they agree on the extra test on each record. The stage and deletion inductions are unchanged. This uses only equality of the small records, requests and tuples and agreement on their tests, as in §3 of the simultaneous note.
* For a seed given by an actual ultrapower $j$, elementarity takes the statement about $W_t$ to the internal statement about $W_{j(t)}$. Absoluteness converts that statement to the external one. This works in both directions and iterates through the external ordinal actions of finitely many ultrapowers. In the clipped seed, all the displayed images are actual images whenever $A(t)<s$. Thus every small actual seed record passes (1). The ordinary seed argument still handles the other tests, since it transports feasible tuples for the modified pools by exactly this elementarity and absoluteness argument.
* Deleting extra observations cannot introduce a violation of (1). The projection of an admitted record still comes from the projection test. No new relation between an old group and a newly selected group of records has been imposed.

This proves the new admission assertion using the same finite huge chain as before. Other fixed tests on basic finite orbit data from smaller pools could be included in the same way.

## 2. Bringing the witnesses up to the working width

A point requiring care is that an orbit in $W_t$ has to be usable as a label at the larger width. The following lifting fact also lets us add the cuts during the construction.

**Lemma.** If $t<s$, a proper admitted record at width $t$ lifts to an admitted record at width $s$ by retaining exactly its visible list and padding the entire remaining tail by $s$. A feasible tuple lifts together, using the full identity for an identity coordinate. Replace a first difference $t$ by $s$ and retain all smaller differences. At width $s$ the cut $P_t$, fixing below $t$ and saturating from $t$ on, is admitted.

**Proof.** Fix $s$ and induct on the admission ranks at smaller widths, with induction on $s$ on the outside. A proper record of length $r<t$ keeps that length and the same first move. Replace its last orbit marker by $s$. The inverse cut at every argument from $t$ to $s$ is $r$. Explicitly record the inverse cut at $t$ as well, to prevent any extension from using extra outputs in $[t,s)$. All queries below $t$ are answered from the old records with marker replacement. The old extendible sets therefore lift to extendible sets. Projection at width below $t$ uses the original projection test, at $t$ the original record, and at intermediate widths the outer induction.

For a proper record at old rank $\beta$, the challenge width is still $r$. For a feasible challenge tuple there, use the old feasible answer tuple with individual ranks below $\beta$. Lift each coordinate by the inner induction, treating identity as above. To check feasibility, lift the whole witnessing extendible set. Each nonempty product with a proper factor is the padding of its old product, and a product of identities stays identity. This follows by extensivity, since once a running input reaches the old marker the new word cannot return below it. Old equalities of words remain equalities, including when they represent identity, since a product with a proper factor has first move below $t$. Old visible differences and their witnesses remain the same.

For partial records, any explicit violation of the lifted comparisons at an input below $t$ could be checked by requesting the finitely many old constituent evaluations at that input. Above or at $t$, proper products saturate and identity products fix the input. They cannot introduce a discrepancy before a prescribed visible difference, and equality of a proper and identity word was excluded already by the old first moves. This proves the tuple claim. The lifted answers preserve all the required tests since all left values before $r$ are below $t$ and the rest saturate. For the added inverse observation at $t$, there is no new answer obligation since the left action already saturates at input $t$.

The lifted answer records may have different admission ranks at $s$. There is a common strict ordinal bound on their ranks since the lifted records in question form a set. Use such a stage for the lifted admitting set. This completes the inner induction. As in the original pool construction, the stage here is a bound in the transfinite recursion, which can be continued after stabilization.

Finally $P_t$ has challenge width $t$. Lift any feasible challenge there by this same lemma, with identity going to identity. These are precisely the answers required for the left cut. Its shorter projections are cuts or identities by outer induction. It satisfies (1) because it fixes every argument whose image is visible. This proves admission of the cut. $\square$

## 3. Realization and products

Use the countable run of the simultaneous construction, with the following additions at each finite step.

1. For each named visible point at or above the starter's first move, introduce its cut once, using §2.
2. For every quadruple of previously named points $a\le p<b\le t<s$ above or at the starter's first move and every $l$ up to the current stage, if $Q_l(t;a,p,b)$ holds, introduce one lifted witness from §2. Name its orbit.

Schedule these finitely many new labels alongside the previous finite batches. They may be taken as independent groups. The old finite comparison procedure applies to every finite collection, including these new groups. Every old label is tested at every previously named point. The resulting order of named points at or above the starter's first move, with marker, is invariant and contains all the new orbit witnesses. Its visible points are all first moves by the cut step. Every pair still has answers on arbitrary finite tests, and finite right monoids still have the simultaneous transports.

For precision about (1), the symbols $Q_l$ on this order denote the **ambient** truths at the named ordinals. The restricted order has not had its width recursion recomputed. Each label preserves and reflects these truths since the four input evaluations are eventually recorded together. So does any product, by applying (1) successively to the running quadruple. All intermediate top points are visible by extensivity if the final one is. The cuts were admitted directly, so no extra representation of products by clipped actions is needed. For ranks use the least possible maximum generator rank of each proper product and zero for identity, transporting through the left factors from the inside out as in the simultaneous proof.

Conversely, if one of the selected proper labels has its first $l$ passes visible below a named $t$, its orbit certifies the corresponding $Q_l$ at width $t$ when the first jump is in the specified interval. Indeed these orbit data occurred in a record and survived projection. We need this direction only for labels, not for arbitrary products. In particular a label realizing one of the new tests may be used for the same argument at a shorter width.

## 4. The cost of realizing the reflected orbits

Write $C$ for the chosen visible positions and let a single label $F$ have
$$
 a=\delta F=u_0\longmapsto b=u_1\longmapsto u_2\longmapsto\cdots
 \longmapsto u_k<s .
$$
For every $p\in C$ with $a\le p<b$ there is a label $G$ starting at $a$ such that
$$
              p<G(a)<b,\qquad G^{k-1}(a)<u_{k-1}                 \tag{2}
$$
when $k\ge2$.

Take one answer $E$ to $F,F$ on the orbit. Thus $\delta E=b$, $E(u_i)=u_{i+1}$ for $1\le i<k$, and $E$ fixes $a,p$. The projection of $F$ to width $u_k$ witnesses $Q_{k-1}(u_k;a,p,u_2)$ because $p<b<u_2$. Reflect by (1) through $E$, with source top $u_{k-1}$ and source upper bound $b$. This gives $Q_{k-1}(u_{k-1};a,p,b)$, including the case $k=2$ when $b=u_{k-1}$. The realization step gives (2).

In particular for all $k\ge1$,
$$
          \operatorname{otp}(C\cap[p,b))\ge\omega^{k-1}
             \qquad(a\le p<b,\ p\in C).                        \tag{3}
$$
For $k=1$ this interval contains $p$. Otherwise start at $b_0=p$ and choose successive $b_{i+1}=G_i(a)$ by (2) with lower bound $b_i$. For each $G_i$ the induction hypothesis bounds the order type of $C\cap[b_i,b_{i+1})$ below by $\omega^{k-2}$. Adding these disjoint intervals gives (3). The argument counts actual first jumps, even if the new cuts and the auxiliary names are omitted from the count. In that formulation use the starting point and the first jumps as the successive lower bounds.

By contrast, if we start with just $F$ and identity and generate labels only as answers, testing each birth at $a$, every label $L$ fixes $a$ or satisfies $L(a)\ge b$. When $D$ answers $A,B$, a first move at $a$ requires $A(a)=a$ and $\delta B=a$. Then $D(a)=A(B(a))\ge b$ by induction. The law $\delta D=A(\delta B)$ also shows inductively that no first move lies in $(a,b)$. Products preserve these facts. Thus the extra orbit witnesses are genuinely external to this generated family.

**Decision.** Keep (1) as a tool for ruling out a proposed configuration by reflecting it to a smaller width. Avoid closing the retained family under its witnesses when trying to bound the generated order. This barrier concerns one enrichment of the 2-huge proof. It neither rules out sparser choices of answers nor yields $H(2)\Rightarrow\mathrm{DD}$.
