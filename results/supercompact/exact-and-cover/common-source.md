> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/common-source.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for the section "Reduction over PA", which is checked by a second reader (Claude, claude-opus-5-6). Changes at import: none. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-cs-erdos-upper-summary.md](../../../reviews/2026-12-31-claude-cs-erdos-upper-summary.md), for that reduction only.

# Every subset is a copy

29 December 2026 · Third approach · Research draft

**Question.** Can one ordered set of $n$ points be copied onto every $n$-subset of a set of $2n$ points, with the middle block admitting a further copy?

This variant eliminates the regularity clause by generating it from the same operation that introduces the returns. It is a strengthening over PA. The upper proof uses more than one supercompact, so the old upper bound has not been preserved.

## Finite statement

Use the letters, words, coordinate closure and least-nomination score of *Return maps*, §1. There is no regularity rule. For completeness the common scoring operation is as follows.

* Points form a finite chain starting at 0. At height $p$ there is the plain letter $p$ and there may be map letters, each carrying a strictly increasing partial self-map of $[0,p]$ satisfying $m(i)\le i$. Labels can repeat a graph.
* Use a family $D$ of words of length $r$, closed under taking any $r$ letters of a word with repetitions, in any order, and replacing map letters by their plain heights. Word height is maximum letter height.
* In order of increasing word height, score $u$ by the least first-letter height of $v_1$ among lists of $t$ lower words $v_1,\ldots,v_t\in D$ passing a given test. Default to the word height. The test sees the map flags in all these words including $u$, the order with ties of all their letter heights and the $t$ earlier scores, and the order of these points together with all results of applying any displayed map once to any such point. Undefined is flagged separately.

For two equicardinal point sets $A<B$, a **copy** of $A$ onto $B$ is a strictly increasing map $j$ on points through $b=\max A$, sending $A$ onto $B$ and fixing all points below $a=\min A$. It extends injectively to the letters through $b$, preserving kinds, sending heights $p$ to $j(p)$, and satisfying
$$
 (jm)(jp)=j(m(p)),\qquad s(ju)=j(s(u)).
$$
Require the first equality on the whole old prefix including agreement on undefinedness, and the second on all words in $D$ through height $b$ with $ju\in D$ understood. Include a return letter at each $q\in B$ carrying $R$ restricted through $q$. In the exact version $R=j^{-1}$. In the cover version $R$ is a strictly increasing partial map on $[0,\max B]$, defined on $\operatorname{ran}j$, with values below $j(a)$ and $R(z)\le z$, fixing everything below $a$.

For every $r,t,n\ge1$ and test, ask for such a finite board and point sets
$$
 C<H=\{h_1<\cdots<h_{2n}\}<Q,\qquad |C|=|Q|=n.
$$
Require copies
$$
 C\longrightarrow U\quad(U\in[H]^n),\qquad
 \{h_n,\ldots,h_{2n-1}\}\longrightarrow Q.
$$
Include all words on the displayed points and all the specified return letters. Each copy may be chosen separately.

The extra point $h_{2n}$ leaves room to change a coordinate without crossing the cutoff. With $n=2$, $C$ copies onto all six pairs from four points and the pair of middle points copies onward. For a small full example use $n=r=t=1$, the test that never passes, $C=\{0\}$, $H=\{1,2\}$, $Q=\{3\}$ and the chain through 3. The first copies send 0 to 1 and 2. The last fixes 0 and sends 1 to 3. Take all plain words and the three inverse letters, and also at 3 the image of the inverse letter at 1, with sole graph pair $(3,0)$. Every score is the height.

## Reduction over PA

The exact variant implies Exact, and the cover variant implies Cover, by keeping the same scored board. Choose $n\ge\max(k+1,r)$ and take $a=h_n,b=h_{2n-1}$. Keep $a$, any $k$ earlier marks and $k$ later marks ending at $b$. The outgoing copy has the correct domain and supplies all required return letters.

For regularity take words on the kept marks of one type relative to $a$. Connect any two by successive changes to a single distinct value, keeping equal positions together, passing through the full $H$ and preserving the type. For instance slide the distinct lower values left to the first available positions, and the distinct higher values right to the last available positions in $H$ at or below $b$. Reverse such a path from the second word.

Consider one such adjacent step, involving words $u,v$ with $s\le r$ distinct values each. At most $s+1$ points of $\{h_n,\ldots,h_{2n}\}$ occur in either word. Pick $n-s$ common unused fillers from this range. In the two padded $n$-sets, corresponding used coordinates occupy the same positions because the changing values were adjacent in $H$. Consequently $u$ and $v$ are copies of a single word over $C$. If its score is below $\min C$, both scores equal that same value below all marks. Otherwise each score is at least its padded minimum, hence at least the minimum of $a$ and the corresponding word's least letter. Along the path a common endpoint cannot switch alternatives. This proves regularity, with no assumption on the test.

## Paper upper bound

Suppose $\lambda$ carries a normal measure concentrating on the cardinals $\kappa$ that are $<\lambda$-supercompact. This follows, for example, from a supercompactness embedding with critical point $\lambda$ whose target regards $\lambda$ as supercompact. Project to the normal measure at $\lambda$. The target sees $\lambda$ as $<j(\lambda)$-supercompact. This is a consequence of the first nontrivial target-preservation step in [Lubarsky and Perlmutter, *On Extensions of Supercompactness*, §2](https://www.math.fau.edu/people/faculty/lubarsky/on-extensions-of-supercompactness.pdf). This is a sufficient hypothesis, with no asserted optimality.

On ordinals below $\lambda$, use all allowed maps with unique labels for each height and graph, and all words. The scores up to any given height depend only on the full board through that height. For each increasing $n$-tuple $U$ of measure points with first point $\kappa$, the small embedding formulation of supercompactness inside $V_\lambda$ gives a rank embedding with critical image $\kappa$ and $U$ in its range. Use source and target heights with enough room to compute the full board through the respective last point, by taking the target height well above the tuple. Equivalently, take a supercompactness ultrapower closed through the size of the intended target rank and reflect the restriction of that ultrapower map by elementarity. The whole source tuple $C_U$ is below $\kappa$ and starts at the critical point. The restriction to points and letters through its last point preserves all the scores by elementarity and agreement on the rank segments.

Color $U$ by $C_U$. This is a finite tuple of regressive coordinates. A normal measure gives a measure-one homogeneous set by completeness on the later coordinates and normality on the first, followed by diagonal intersection on prefixes. Pick $2n$ points $H$ there. The common source is $C$ and all the required incoming copies exist. Their inverse restrictions are legitimate letters in the full board.

Now take a supercompactness ultrapower at $a=h_n$ with image above all of $H$ and closure through the size of the full old board and all selected data, possible since $a$ is $<\lambda$-supercompact. The full board in its target agrees through $\max H$ by closure. The old incoming copies are unchanged as graphs on the old prefix. The ultrapower map through $b=h_{2n-1}$ supplies the outgoing copy to $Q$ in that board and its inverse restrictions belong to the target. The cover alternative follows by taking the exact inverses.

For clarity, here are the finite extraction details. First start with the full required cube and close under coordinate reselection, replacing by plain heights and choosing attaining lists for all nondefault scores. This gives a finite family by finite branching and ordinal descent. Then take images of this family through $\max C$ by every incoming map, retaining the originals. Images already have witnesses, by copying the attaining lists. All images still below or at $\max C$ are fixed, since every letter below the critical point is fixed. Finally take the outgoing images of all available words through $b$. New images at or below $b$ are fixed for the same reason. No new applications are needed.

Use fresh labels for the outgoing images of map letters whose height moves, even if their true graphs coincide with existing letters. Labels below the outgoing critical point are fixed. Repeating a label with the same height and graph on a full board does not change scores. The test sees only flags, heights, values and earlier scores, so forgetting tags preserves every reachable pattern by induction. In particular the new outgoing image labels are distinct from all designated return letters.

Write $d=\max C$, $J$ for the outgoing map, and $L$ for the finitely many heights in scored words. Retain $L$ and the following points.

1. Every defined evaluation of every retained map on a point of $L$. All scores lie in $L$, so this includes every value any test uses.
2. For each fresh outgoing image $Jm$ from an old map letter $m$, and each $Jz\in L$ with $z\le b$, retain $z$ and $m(z)$ if defined.
3. Close all points through $d$ under all retained map letters of height at most $d$. This is finite since all maps are nonincreasing in value and strictly moving steps decrease ordinals. Then add every incoming image of the resulting prefix. No new point through $d$ is introduced, since these maps either fix a point or move it above $d$.
4. Add the outgoing images of all points through $b$. No new point through $b$ is introduced by this step.

Add plain letters at all retained points, without requiring new words there. Restrict all graphs to pairs with both endpoints kept, subject to one further deletion. In each fresh outgoing image $Jm$, at each retained input $Jz$ from a retained $z\le b$, delete the pair if $m(z)$ is now undefined in the finite restriction of $m$. Step 2 ensures this can never change a tested value, including tests with earlier lists that were not chosen as witnesses. The fresh labels ensure no return graph is affected. A retained $m(z)$ already has its image present by step 4. This proves the outgoing graph law. The incoming graph laws hold by step 3 and are unaffected by the extra deletion above $\max H$. For all return letters, restriction to retained pairs gives precisely the inverse of the finite copy restricted to the indicated prefix. Every retained image has its preimage kept if the inverse pair survives, and the forward images of all retained source points were included.

Induct on height to see that every finite list still has its true pattern. Attaining lists survive by construction, so all scores agree. This proves the asserted upper bound.

**Decision.** The regularity clause here is derived from genuine copies. The severe limitation is that the common-source portion of this stronger assertion already gives the old finite-function lower bound with no return letters. Also the upper assumption is higher than the original one. The question worth attacking is whether the many copies can be supplied using just one supercompact.