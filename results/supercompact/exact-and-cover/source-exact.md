> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/source-exact.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6). Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-cs-erdos-upper-summary.md](../../../reviews/2026-12-31-claude-cs-erdos-upper-summary.md).

# Common-source Exact from an ω-Erdős partition property

30 December 2026 · Paper proof for review

**Claim.** The same partition hypothesis as in [Common-source Cover](source-cover.md) suffices for **Exact**, and hence for Cover. In particular one measurable suffices, and the displayed upper hypothesis itself follows in a smaller transitive rank from a measurable. The consistency lower bound in [the original note](common-source.md) still applies.

Use the finite definitions of [Every subset is a copy](common-source.md). This argument makes a different board from the ground board in the Cover proof. We permit graphs from small generic extensions indexed below their height. In particular the actual inverse graphs of the virtual embeddings can occur. We transfer the scores of finitely many old words by moving finite forcing conditions. We never require a lift of an elementary embedding through a collapse that enumerates its own critical point.

## 1. Ground shifts

Assume an inaccessible $\Lambda$ with the regressive $\omega$-Erdős property in the first paragraph of [source-cover.md](source-cover.md). By §1 of that note obtain a countable transitive model $W$ of ZFC and an external infinite sequence of ordinal indiscernibles. In $W$ these are infinite strong limit cardinals. The first $n$, next $2n$, and next $n$ points give $C<H<Q$ for the given positive integer $n$. The increasing shifts of this sequence give external elementary maps of $W$ onto elementary substructures of $W$. They send $C$ onto each $U\in[H]^n$, and $\{h_n,\ldots,h_{2n-1}\}$ onto $Q$, fixing every ordinal below the first source mark in each case. The fixed-prefix argument of that note uses indiscernibility with all earlier ordinal parameters. Fix also the finite arity, number of lower rows and test for scoring.

For each required pair $A\to B$ of marked tuples abbreviate
$$
 a=\min A,\quad b=\max A,\quad k=\min B,\quad d=\max B.
$$
Thus $b<k$. All ground cardinalities below are evaluated in $W$.

## 2. A board controlled by height

For an ordinal $p$ let $P_p$ be the finite-support product over pairs $(\tau,l)$, $\omega\le\tau\le p$ and $l<\omega$, of the collapse whose conditions are finite partial functions $\omega\to\tau$ ordered by extension. All ordinals in the stated interval are used. We use a generic $G$ for $P_{\max Q}$ over $W$. For any finite set $E$ of coordinates let $G_E$ be the projection.

At height $p$ take the plain point $p$ and all strictly increasing partial maps at or below the identity on $[0,p]$ that occur in some $W[G_E]$ with $E$ a finite subset of the coordinates of $P_p$. Use a unique label at each height and graph initially. Include all words and use the original ordinal recursion for their scores. This board is unchanged on a prefix if the product and its generic are restricted to that prefix. Arbitrarily permuting the copies $l<\omega$ separately at each ordinal $\tau$ by ground permutations preserves the board and scores, since it preserves the family of finite-coordinate intermediate extensions at every height.

Here is precise ground coding. A name for a potential graph at $p$ is given by $E$ as above together with a set of triples $(x,y,s)$ where $x,y\le p$ and $s$ is a condition in the product on $E$. Include $(x,y)$ in the interpreted graph if some displayed condition for it belongs to $G_E$. These codes suffice by the forcing theorem for subsets of $(p+1)^2$. They need only give legal graphs at the generics where we use them. Include height and a tag in the name of each letter, giving plain points canonical names. The family of all codes through an infinite cardinal $b$ has size at most $2^{|b|}$. Forcing over $P_b$ may therefore use a set name for the board defined from these ground codes by including the legal interpretations. The name for its score relation is specified by the unique recursion.

In $W$ form a set $D_b$ of forcing decisions through $b$. Use a fixed finite coding for the following predicates, each with a condition in $P_b$.

* The condition forces the named letter to be legal.
* It forces a specified evaluation of a named map at an indicated point to have the displayed ordinal value, or to be undefined.
* It forces the indicated row of legal names to have the specified ordinal score on this board.

The forcing relation here is computed in $W$. The set $D_b$, the conditions and the individual codes all have hereditary size at most $2^{|b|}$. They are defined uniformly from $b$ and the fixed finite input, so each external shift above carries $D_b$ to $D_d$. In particular, one need not rely on an internal hereditary-size structure computing a forcing relation correctly.

## 3. Virtual maps and actual inverse letters

Write $\theta_b=(2^{|b|})^+$ and $\tau_b=|H_{\theta_b}|$, as computed in $W$. For each required source-target pair the strong limit $k>b$ satisfies $\tau_b<k$, since $|H_{\theta_b}|\le 2^{2^{|b|}}$. Reserve a separate coordinate $(\tau_b,l)$ of the product for each required pair. Its ordinal index is below the first target mark.

The external shift restricts to an elementary map of the two ground structures
$$
 (H_{\theta_b},\in,b,D_b)\longrightarrow(H_{\theta_d},\in,d,D_d)
$$
sending the source marks to the target marks and fixing ordinals below $a$. In the extension of $W$ by that single reserved coordinate there is some elementary map $j$ between these same ground structures with the same prescribed action. Indeed the source is now countable. Enumerate it and form the tree of maps on finite initial pieces respecting the designated action and all first-order tests on their entries. Satisfaction for the ground structures is absolute. The external shift gives a branch in the ambient universe. If the single-coordinate extension saw no branch it would provide an ordinal ranking, an impossibility. This argument applies to every reserved coordinate separately. Choose the maps in their respective extensions. They are available simultaneously in $W[G]$.

For each such $j$ use $x=j\upharpoonright(b+1)$ as the point map. It is increasing, sends $a$ to $k>b$, sends the prescribed tuple onto its target, and fixes ordinals below $a$. The actual exact inverse $x^{-1}$ and all its required prefixes occur as letters on our board. Each graph is available from the reserved coordinate alone, whose index is below the height of each such letter. The graph is increasing and at or below the identity. For every incoming inverse prefix we choose a name using that single coordinate.

We will need a size observation about the incoming inverses. Set $c=\max C$ and $a_o=h_n$, the outgoing critical point. The incoming coordinates all have ordinal index $\tau_c<\min H\le a_o$. Each incoming inverse has at most $|c+1|$ pairs when counted in its single-coordinate extension. It has a ground code with at most $\tau_c$ triples. To see this, choose a name below a condition forcing it is the required inverse. For each possible source ordinal $z\le c$ include the triples $(y,z,s)$ for conditions deciding its image $y$ and the required cutoff. There are at most $\tau_c$ conditions. Outside the chosen condition the name can be arbitrary. This code is small as a set of triples, even when its endpoints are high.

## 4. Transfer finitely many decisions

Fix one of the virtual maps $j$ and any finite set of old letters and old words through $b$ in the generic board, with their true scores. Allow also finitely many specified input queries on the old letters. Choose one ground code for each old letter as interpreted at $G$, using the special names just described for incoming inverse prefixes when making the outgoing copy. Fixing names is possible even if the finite data were selected using the later factors of the generic product. Each code is a ground object, and any finite tuple of these ground objects is in $W$.

There is one condition $s\in G\upharpoonright P_b$ deciding legality, the scores of the indicated words and the answers to the indicated queries, including undefinedness. Indeed the data have the stipulated values in this prefix extension. Apply the truth lemma to each assertion and use directedness of the generic filter. These decisions belong to $D_b$.

The condition $j(s)$ is in $P_d$ and forces the corresponding answers on the transformed codes, since $j(D_b)=D_d$. In particular it forces the new scores to be the images under $x$ of the old scores. Every finite condition is moved literally on its ordinal indices and values because its graph is finite. On coordinates of index below $a$ it is unchanged. All other indices in its support are at least $k$.

There is a permutation of the copy indices at the latter finitely many ordinal levels carrying $j(s)$ into the actual generic through $d$. For each level the finitely many desired conditions can be met at distinct fresh copies, by density in the product. The old low part is already in the generic. This applies even when $s$ was chosen depending on $j$ and $G$, since the finite condition $j(s)$ itself belongs to $W$. Each required finite permutation lies in $W$. The resulting action on the transformed codes therefore gives legal letters with all the indicated scores and evaluations, by permutation invariance of the board. Assign fresh labels for each moved copy when necessary. Duplicate graphs do not affect the recursion since the tests see no letter identities. Plain points always use their canonical labels.

Two useful consequences are as follows.

* For any letter of height below $a$, its chosen code is fixed. All ordinals used in its triples and conditions are below $a$, and the set of triples has size less than $a$ in $W$ since $a$ is an infinite strong limit. Its interpreted graph is fixed.
* For an outgoing image of a designated incoming inverse, the set of triples in the code has size below $a_o$ by §3, and the coordinate of every condition in the code is fixed by the outgoing map and by the permutation. An enumeration of length below $a_o$ in the ground source structure shows that the image of the set of triples consists of their pointwise images. Thus even before thinning, the outgoing graph is exactly the pointwise image of the whole old graph. This argument uses small cardinality of the code and fixed forcing coordinates, without requiring low ordinal endpoints.

## 5. Finite selection with all graph obligations

Start with the mixed cube on all displayed points and specified return letters. Take coordinate reselections and plain replacements. For each retained word of nondefault score choose one attaining list and include its words with the same closure. Bundles of reselections are finite and already closed under reselection. Each next generation strictly lowers the height along every branch. Well-foundedness and finite branching give a finite family $D_0$. Use the designated inverse label whenever a retained graph at the given height is one of the prescribed inverses. If two prescribed inverses coincide at a height, distinct labels with the corresponding special names can instead be used throughout. Duplicating a graph on the infinite board leaves scores unchanged, by induction using that tests never inspect label identity.

Plan the word copies before interpreting the copied maps. For each incoming arrow adjoin the images of all words in $D_0$ through $c$. Use distinct fresh labels for each moved map letter for each arrow, and fix all letters below the relevant critical point. Plain points go to their prescribed images. The images still through $c$ are fixed. For the outgoing arrow do the same on all words now present through $h_{2n-1}$. Its moved images are strictly above $\max H$, and the images still old are fixed. This gives a finite family $D$ of formal words closed under the required copies and coordinate operations. Heights of **all** these words and their entries are known, as only the point maps are needed. Denote the set of entry heights by $L$.

For each nonplain label consider its interval of potential inputs, from zero through its height. Join a source label $m$ to its moved copy $m'$ by an edge named with the associated point map $x$. The edges give a finite forest with roots among the initial labels. Each fresh label has exactly one parent, and there are at most two copying stages. Ignore fixed loops, since the entire interval for a fixed label is pointwise fixed.

Demand an evaluation on every label at each point of $L$ in its interval, including tests that could be undefined. Propagate the demands both ways along each edge by
$$
 (m,z)\longleftrightarrow (m',x(z)).
$$
Backward propagation applies only to inputs in the range of $x$. This produces only finitely many demands. A demand can travel along a simple path in the finite forest in at most one way, since the point maps are injections, and traversing an edge and back does nothing.

Apply §4 first to each incoming arrow, for the finitely many source words and the demanded inputs of its source labels. Then apply §4 to the outgoing arrow using the already interpreted source words, including any incoming images and the corresponding ground names obtained by permutation. All assertions in the latter application are decisions through the outgoing source top, because each letter of a retained old word has a name supported below or at its own height. We obtain graph agreement on all the demands along each edge, including undefinedness, and genuine infinite-board equality of scores under copying. No chosen image label is prescribed in advance except for fixed labels and canonical plain points. In particular no coordinate permutation changes the already chosen inverse letters. Each added word of nondefault score has an attaining list in $D$, since its old attaining list transfers by the preserved scores and evaluations at letter heights. All nondefault scores in $D_0$ were attained at letter heights, and the images of those heights are also in $L$.

**Graph thinning.** Except for the designated inverses and their moved outgoing images, keep in each graph just the pairs at demanded inputs where the evaluation is defined. The exceptional graphs form entire components of the forest, since no incoming inverse is in the incoming source, the outgoing inverse is above the outgoing source, and moved labels are fresh. Keep the exceptional graphs whole temporarily. The graph laws now hold on all old inputs even before restricting the point set. On the ordinary components this follows from propagation in both directions and the agreement at demanded inputs. On exceptional components it follows from the pointwise image assertion in §4.

Start the finite point set with $L$, zero and all demanded inputs and their defined outputs, including for the exceptional labels. Adjoin the images of all points through $c$ under every incoming arrow, and then the outgoing images of all points through $h_{2n-1}$. A newly moved point is always above the source top, so no further step is needed. Keep all ordinary graph pairs just chosen, and restrict the exceptional graphs to pairs whose endpoints both remain. Designated inverse prefixes now give precisely the required inverses on the retained domains. Indeed any surviving pair of an inverse has its source index present, and every retained source point has its image present. For outgoing images of incoming inverses, both endpoints of every retained source pair have their images present.

There is one final deletion for a moved outgoing image of an incoming inverse. At a retained input $x(z)$ with $z$ retained, delete the pair if the source inverse restricted to the finite points is now undefined at $z$. No demanded value can change, since a demanded $x(z)$ forced a demand at $z$, and all its defined outputs were retained. No designated inverse is itself a fresh moved image. Thus every graph law holds also in the finite restriction. Deleting pairs preserves increase and the downward bound.

Add plain letters for the retained points, without requiring new words. All competing lists on $D$ have their true evaluation patterns, since all word heights and scores are in $L$ and every such query was protected. By induction on height no new smaller score occurs, and all needed attaining lists are present. Increasing renumbering now gives the finite witness to Exact.

## 6. Scope

The proof uses a virtual elementary map on ground codes together with separate finite decisions in an actual generic extension. A global lifted map on the generic universe would require much more. Here the copied labels only have to work for finitely many words and queries chosen after the attaining lists are known. This leaves the gap to finite degrees of subtlety open, as well as the converse implication from Cover to Exact.
