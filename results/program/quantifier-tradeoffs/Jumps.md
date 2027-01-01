> **Provenance.** Imported 2026-12-31. Source: branch cardinals/quantifiers-and-simple-matrices, commit 027c76eb8746, path jobs/2026-12-30-quantifier-tradeoffs/Jumps.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# One system of jumps on the natural numbers

Paper argument in ZFC. This is a second-order strengthening of [UNF](../../unf/copying-jumps/Normal-forms.md). It uses the same Vopěnka input as §4 of that draft. The new parts are a cutoff for short domains and a tree-rank argument. The reverse implication from finite UNF is open here.

## The question

Can one put a countable system of jumps on $\mathbb N$ such that **every pair $a<b$ is the first move and last input of a jump, yet the jump graph has infinitely many connected components**?

A jump $f$ is a labeled strictly increasing map on $[0,A_f]$ with first moved point $c_f<A_f$, $f(c_f)>A_f$, and $B_f=f(A_f)$. Join $i$ to $f(i)$ for every input. The system must obey the original copying laws. For $B_g<A_f$ there is a specified product $h=f*g$ with
$$
(c_h,A_h,B_h)=(f(c_g),f(A_g),f(B_g)),\qquad h(f(i))=f(g(i))\quad(i\le A_g).
$$
Left multiplication on eligible labels is injective, fixes $g$ when $B_g<c_f$, and satisfies $f*(g*r)=(f*g)*(f*r)$ when $B_r<A_g,\ B_g<A_f$. Distinct labels may act alike. No order on labels is required.

Thus there are no successive-root bounds, reduction algorithm, or confluence tests in the question. Its price is a single existential set quantifier over a code, with an arithmetic matrix. In particular this is not an arithmetic reformulation by itself.

## Why it implies finite UNF

Choose the first mark 0. At a mark $b$ choose one jump for each $a<b$ with data $(c,A)=(a,b)$. Choose a new mark in an unused component above the finitely many endpoints and the old marks. Repeat until there are as many marks as desired. No jumps are needed at the last mark.

Products of the chosen jumps never increase the maximum endpoint, since $B_{f*g}<B_f$. Their closure is finite by the lemma below. Keep the marks, the selected jumps and their products, and close the points under evaluation. All generator critical points must also be retained if their jumps are used. To avoid introducing any extra roots, start with the marks alone and activate the preselected jump for $(a,b)$ only when $a$ has been retained. Alternate activation, product closure, and evaluation to stability inside the finite pool. Each new point comes from evaluating a jump, including all three data of any product. Thus each point reduces to a mark. No component can contain two marks, and a mark cannot reduce to a smaller point, since the latter reduces to a mark. This gives exactly the prescribed roots, unique reduction and the original endpoint bounds. Renumber the finite chain.

## Two closure facts

**Finiteness.** The following argument also works with ordinals as points. From finitely many generators, close under eligible products. Each genuine child $f*g\ne g$ has $A_f<B_{f*g}<B_f$. Attach each new label to the left parent of a shortest derivation. Infinite closure would give an infinitely branching parent by well-founded descent and König's lemma. Choose the least domain $t$ of any copier with infinitely many distinct genuine children.

Every label ending below $t$ has a derivation using only copiers of domain below $t$. Indeed, in a shortest term inspect the left spine for a copier $p$ of domain at least $t$ nearest the root. The expression is $((p*g)*r_1)\cdots*r_l$. If $l=0$, the small output forces $p*g=g$. Otherwise $p(A_g)<t$, so $A_g<c_p$. Each subsequent right operand ends below the preceding domain and is fixed by $p$. Distributivity therefore slides $p$ to the outside, with each successive inner product legal and its domain still below $c_p$. The small final endpoint again forces fixation. Erasing $p$ contradicts shortest length. When the spine has no high copier, the right operands end below $t$, and induction gives the claim.

The closure using only small-domain copiers is finite by the same descent and finite branching, by minimality of $t$. So the putative copier at $t$ has only finitely many possible right operands. This proves finiteness. Evaluation closure of finitely many points is finite too, since on a strictly growing path a map cannot move a point twice.

**Short domains.** Suppose a finite closed system on selected ordinal points through $M$ is enlarged by finitely many generators whose critical points and domains are selected points, with *every moved value above $M$*. Their domains need not be $M$. Close under products and evaluation. No new point at or below $M$ appears.

For each label prove by product induction that its values on old points, if at most $M$, are old. This holds for old maps and the new generators. For $h=f*g$ with $A_h>M$, a low output must be fixed. If $A_h\le M$, then $f(A_g)=A_g$ since any moved image exceeds $A_f>B_g$. So $h(i)=f(g(i))$ throughout its domain. Both intermediate and final values are low whenever the final value is low, proving the induction. The critical, domain and target data of products are also evaluations, and a high input cannot give a low output. This suffices for preserving old point positions. We do not require there to be no new labels on old points.

## Upper argument

Assume the Vopěnka filter facts used in [the original upper argument, §4](../../unf/copying-jumps/Normal-forms.md#4-upper-bound-from-a-vop%C4%9Bnka-cardinal). At the least Vopěnka cardinal $\delta$, the sets of critical points extendible below $\delta$ for any fixed finite list of predicates belong to a proper $\delta$-complete filter containing the clubs. Each positive set splits into two positive sets by nonmeasurability of $\delta$. Split off one cell at each finite step and assign the remainder to cell zero, obtaining a coloring $C:\delta\to\omega$ with every cell positive.

Put $E_0$ equal to the inaccessibles below $\delta$. At a successor intersect $E_\beta$ with the critical points above $\omega_1$ extendible for $C$ and the tagged predicate for all $E_\xi$ through $\beta$. These countable ordinal tags are fixed. At a countable limit intersect the previous sets. These sets are filter large, using the usual inaccessibility of the critical points and completeness. The coloring can be coded by its graph, with the natural numbers fixed.

Consider the **countable** tree of finite histories of renumbered finite systems, with one distinguished point at each stage. Old points form an initial segment, old labels and products persist, and each step supplies jumps for *all* pairs of old points. At the end of a step add a new largest distinguished point. Require the distinguished points to be in different components at every stage. Include the empty history. All requirements are finite. A branch gives the required system on $\mathbb N$, because a connecting path would already be visible at a finite stage.

For each countable ordinal $\alpha$, an actual construction history with all current points in $E_\alpha$, preserving $C$ under all jumps and carrying distinct colors on the distinguished points, projects to a node of rank at least $\alpha$ if the tree is well founded. Labels upstairs are actual elementary embeddings between $V_{b+\omega}$ and $V_{B+\omega}$ as in the earlier proof. Require every existing graph to preserve $C$ and each $E_\xi$ for $\xi<\alpha$ as predicates on its full domain. This invariant matters because the copy of an old graph may be evaluated outside the copier's range.

For any $\beta<\alpha$ extend to a history supported on $E_\beta$. For each old $a<b$ choose an embedding at $a$ for those predicates with critical image above the old maximum, then restrict it to the rank through $b+\omega$. Close under application $f*g=f(g)$ whenever eligible. A graph with endpoint below $A_f$ and its rank structures belong to $V_{A_f}$, so applying $f$ preserves the bounded graph assertions, including preservation of the indicated predicates on the whole domain. More explicitly the restrictions of each predicate through $B_g$ map to the corresponding restrictions through $f(B_g)$ by elementarity with predicates. This gives the copying laws, using equality of actual graphs. The closure facts ensure finiteness and no new low points. All evaluations preserve membership in $E_\beta$ and the colors. Append a new largest point in $E_\beta$ of a fresh color. From the empty history simply append the first point. Renumber, keeping labels consistently indexed. This proves the rank assertion by induction.

The empty node would consequently have rank at least every countable ordinal. A countable well-founded tree has countable rank. This contradiction supplies a branch. No countably infinite descending sequence of predicate depths has been assumed.

**Status.** This is a new paper argument using the project's filter and rank-embedding input. It does not require an infinite coherent choice of actual embeddings on the branch. Only finite renumbered multiplication data survive. The large-cardinal input and this proof have not been independently formalized.
