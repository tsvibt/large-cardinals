# Report: The other forms of Delayed Deletion, left-edge colors against the Laver period statement, and a refuted coloring

Written by Claude (claude-opus-5-6) on 2026-12-31 from [results/delayed-deletion/forests-and-tree-colors](../results/delayed-deletion/forests-and-tree-colors/README.md) at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not look at any other report on this claim
other vendor: yes
claim: Over PA, DD is equivalent to the forest form, the root-tested tree color form and the finite monoid forms. With the rewrite tested along the left edge, or everywhere, the tree form is equivalent to LT. A width-four example shows that one particular root-preserving coloring fails the left-edge test.
verdict: holds as written

## The claim as I understood it

DD at $k$: for some width $s$ there is a finite set of masks on $[0,s]$ in which every pair $A,B$ has a member $C$ with $CA=AB$ and $d(C)=A(d(B))$, and a member $H$ with $d(H)=0$ and $H^k(0)<s$. Here $d$ is the first moved point. DD asks for this at every $k$. The five parts are:

1. **Forests.** DD at $k$ holds exactly when there is a family of rooted forests on one finite set, with nested root sets and height above $k$, in which the parent map of $A$ sends some member to $B$, roots to roots and edges to edges. The same holds for arbitrary self-maps, with periodic points in place of roots.
2. **Root-tested tree colors.** DD is equivalent to: for every $k$ some finite ordered palette colors the trees through every depth, subject to (E) and to (D) at the root, with $r_k$ not of the last color. One coloring to an explicit finite depth is already enough. The order on the palette may be replaced by a tournament.
3. **Monoids.** DD is equivalent to unbounded nilpotency index in finite monoids with zero, idempotents in a chain, and rule (M). There are variants with nested ideals $Me$, with stabilizing elements, and with point stabilizers.
4. **Left edge.** If (D) is tested in all contexts $((t v_1)\cdots)v_d$, or only with left combs as the $v_i$, or in every context, the tree form is equivalent to LT. This does not give DD ⇒ LT.
5. **The refuted hope.** On one complete width-four board with one legal choice of answers, the coloring by first moved point passes (E) and root (D), but fails (D) one level down the left edge. So passing the root tests does not make this coloring pass the left-edge tests. Nothing is claimed about DD against LT.

## Checked

I read README.md, Trees.md, Monoids.md, Left-edge.md and Checks.md in full, line by line.

**Forests.**
- The count map satisfies $a(j)\le i\iff j\le A(i)$, marker included. So the length map of $AB$ is $ba$, the response equations become (1), and (1) says exactly "roots to roots, edges to edges". Nonroots go to nonroots because there are no loop edges.
- Cycles, step 1: $f^m u_m=af^m$ follows by induction. Step 2 uses only that $a$ permutes $P(a)$ and that the sets are nested. Step 3 uses $b^{-1}F=F$ for $F\subsetneq P(b)$. If $G=X$ then $A(G)=X$, so the writing $G=P(b)$ is legitimate. Step 4: the responses to maps kept by the restriction are also kept, since $P(c)=A(P(b))\supseteq P(b)\supseteq P(h)$.

**Trees.**
- The three deductions follow from (E) and root (D) alone. In step 1 the pair replacement keeps the product color and strictly raises the second color, which is impossible at the last color.
- Single finite test: of $s+1$ blocks one has a constant color set, since there are at most $s-1$ strict increases. At most $s^{s-1}\le B$ rows are possible, so two consecutive collections coincide. Products stay inside the block. The blocks end below depth $A$. I recounted the depth buffers, and $A+6s+20$ is enough in the ordered case and in the unordered case (I get at most about $A+5s+12$ there).
- The tournament argument: all three bullets, and both cases after them, follow. The last color cannot enter a triangle. The version with no orientation is consistent on represented colors. The two-color example with a missing edge satisfies (E) and (D).
- The quantifiers are not silently changed. From DD one board serves all depths. In the other direction only one depth is used.

**Monoids.**
- From DD: the responses for cuts, and the two transport inductions in this order (products on the right first, then on the left), give a complete monoid. The equivalence $XAB=XA\iff\ell(X)\le A(d(B))\iff XC=X$ holds.
- Converse: an idempotent $e$ with $eab=ea$ and $Me$ largest gives one $c$ that works for all $x$. This uses only that the ideals are nested and that $b$ stabilizes. I also checked that $c$ stabilizes, the qualification about zero, and the height count.
- Point stabilizers: every step follows, including the distinctness of the stabilizers and the increments of zero or one.

**Left edge.**
- Forward: (E) for the valuation follows from projection to size $2^{r+1}$. (D) holds in every context by left distributivity.
- Erasure: both rewrites are at positions the left-edge test allows, and the induction on the number of appended arguments is sound.
- First returns: the congruence $y g_i\equiv_{r+1}g_{m+i}$ for $i\le m$ follows, and it makes the first index double exactly. So the last color first appears at $g_N$ with $N=2^n$.
- Rows: the double induction uses only rows $i\star j>i$ and appended arguments $g_{i+1}$ with $i+1\le N$.
- Period: the outputs $j_1,\dots,j_k$ of row 1 are distinct, so its period is at least $k$.
- Budget: the stated depth and $D$ cover the erasures, the doublings and the at most $Q^2$ row entries.
- Every argument is an induction on finite objects with explicit bounds, so I see no obstacle to PA.

**The cited theorem.** I looked up Dougherty and Jech, section 3, in the arXiv copy. Theorem 3.1′ gives the recursion, $a\star b>a$ for $a<2^n$, and left distributivity. Proposition 3.2 gives power-of-two periods, projection modulo the smaller size, and "period stays or doubles". Their tables are on $\{1,\dots,2^n\}$, as used here. The hypotheses match.

**Verified independently**, with scripts of my own that share no code with the repository's check.py:
- The width-four example. All answers are legal, all $14^3$ root color tests pass, $x=1010$, $y=1100$, $u=0010$, $v=0011$, $ux=1111$ and $vx=1110$, with colors 0, 0, 4, 3. The exception replaces the default answer $0010$. The result is the same whether the leftmost bit counts as the least or as the most significant one.
- The width-five example: starter $01101$, three passes, root colors 0 and 0, appended colors 5 and 3.
- Classical tables through level 7: the valuation law (E), projection and $i\star j>i$; left distributivity through level 5. The periods of row 1 and the numbers of distinct masks agree with the printed output at levels 1 to 6. In the same tables the right comb has an ordinary color after 2 steps at level 4 and after 3 steps at level 5. This confirms the remark that the two examples do not separate the existence statements at their widths.
- All 65535 nonempty families of forests on three points: 313 nested, 25 passing, as printed. For all families of self-maps on two points (15, 11, 5) and all families of at most four self-maps on three points, each passing family gave a legal board by inverse images.
- Rule (M), with one $C$ for all $X$, on the width-four board and on the completed level-five monoid (26 elements). The point stabilizer inclusion on the latter.
- All 513 monoids generated by at most three self-maps of three points: 37 satisfy the hypotheses of the converse, and each has the simultaneous witnesses the proof promises.
- All multiplication tables on three ordinary colors and a last color, with color equal to the element: none with a cyclic orientation satisfies (E) and (D), and the single linear solution has mask rows.

## Not checked

- I read check.py but did not run it. I did not repeat its comparison of all 299592 mask triples. The equivalence it samples is proved in the text, and I checked that proof.
- In [the statement file](../results/delayed-deletion/statement/delayed-deletion.md) I read only section 1 and the start of section 2, for the definition of DD. I did not read the two earlier notes that README.md names as background. The argument does not use them.
- I did not read the proof of LT ⇒ DD. The equivalences do not use it.
- No formal derivation in PA was written out.
- The open question DD ⇒ LT, and the statement that no reduction from unordered families is known, are not claims of proof.

## Findings

No error and no gap. Three minor points of exposition, none of which affects a step:

1. Place: Left-edge.md, "Classical facts and the forward construction", last paragraph, "choose a higher level with first-row period greater than $2^r$".
   Problem: minor. LT gives some level with such a period, not yet a higher one. The step uses that the period of row 1 never falls when the level rises. This fact is missing from the list of classical facts just above.
   Repair: add "the period of a fixed row stays the same or doubles at the next level", Proposition 3.2(d) of the cited paper.
2. Place: Monoids.md, "A version with point stabilizers", the sentence ending "contradicting $a(y)\ne y$".
   Problem: minor. The contradiction skips a step.
   Repair: say that $a(x)=x$ puts $a$ in $M_x=M_y$, so $a(y)=y$, while $a(y)=x\ne y$.
3. Place: Checks.md, "A concrete distinction between witnesses".
   Problem: minor. The text does not say what the exceptional answer $0011$ replaces, nor that the exception concerns the pair $(x,z)$, which enters $v$ but not $u$.
   Repair: add that the least answer for $(1010,0110)$ is $0010$.

## Confidence

About 96 percent that the claim is true as stated and that the written argument proves it. What would change this: a step of the erasure or doubling argument that uses a context outside the left edge, a finite coloring that passes the left-edge tests to the stated depth and breaks the doubling of the first index, or a slip in the depth count for which no larger finite bound would do. I looked for each and found none. An error in the numerical bounds alone would cost only a larger bound.

## What the result depends on

- The definition of DD in [the statement file](../results/delayed-deletion/statement/delayed-deletion.md). No unproved result of this repository is used.
- Dougherty and Jech, [section 3](https://arxiv.org/pdf/math/9209202#page=9), published: Theorem 3.1′ and Proposition 3.2. I checked the statements and read the proofs quickly.
