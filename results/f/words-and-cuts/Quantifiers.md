> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-words-and-cuts, commit a210d2dc52dc, path jobs/2026-12-30-f-words-and-cuts/Quantifiers.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# What the extra quantifiers buy

All the equivalences here are for uniform arithmetic sentences over PA. See [Words](README.md) for the two-block statement and conventions. The original project reference is [F](../full-domain-triples/README.md#the-finite-question).

## 1. Intervals at each length

Keep both word laws. For a selection of rows let $M$ be its set of lengths. To each $c\in M$ assign the closed interval
$$
I_c=[c,\ \max(\{c\}\cup\{\text{letters in selected rows of length } c\})].
$$
Call a triple $a<b<c$ of lengths good if some selected word of length $c$ sends $a$ to $b$ to $c$. The overlap is the largest number of these intervals containing one point.

Three possible questions, in order of increasing tolerance, are as follows.

* $\Pi^0_2$. Can we get arbitrarily many lengths with disjoint intervals and all triples good?
* $\Sigma^0_3$. Is there a uniform bound on overlap allowing arbitrarily many lengths with all triples good?
* $\Pi^0_4$. For each $r\ge1$, is there an overlap bound $B$ allowing arbitrarily many lengths with at most a $1/r$ fraction of triples bad?

In the last question $B$ may depend arbitrarily on the accuracy. The arithmetic prefix is $\forall r\,\exists B\,\forall n\,\exists$ list and selection with $|M|\ge\max(n,3)$. Fractions can be cleared by integer multiplication. The first question is exactly [Words](README.md). These are presentations, with no minimality claim.

**Three blocks to two.** Color the intervals by $B$ colors, greedily in order of their left endpoints. At each new left endpoint at most $B-1$ earlier intervals are still present. Keep the largest color class, along with **all** selected words of the retained lengths. This preserves every triple on those lengths. There are at least $|M|/B$ retained lengths, and now every letter in a shorter row is below the length of a longer one. This removes both the bound and the intervals.

**Four blocks to two.** The largest color class alone might contain too many bad triples. Instead count intersecting pairs. With $m$ lengths there are at most $m(B-1)$ pairs, by charging each pair to the later left endpoint. For a uniform $k$-subset of lengths the expected total number of bad triples and intersecting pairs is at most
$$
 \binom{k}{3}/r+\binom{k}{2}\frac{2(B-1)}{m-1}.
$$
Choose $r>2\binom{k}{3}$ first. After getting $B$, take $m>\max(k,1+4\binom{k}{2}(B-1))$. The expectation is less than one. Some subset avoids both defects. As above retain all selected rows of its lengths. In both cases the reverse implication takes $B=1$.

This gives an alternative two-block extremal question. Let the loss be the sum of the fraction of bad triples, the fraction of intersecting pairs and $1/m$ for selections with $m\ge3$. Is its infimum zero? The same expectation proves equivalence. No independence of bad events is used.

## 2. A three-block version with no selection

Use both word laws. Pick four **row indices** independently and uniformly with replacement. The test fails for repeated lengths. Otherwise sort their lengths $a<b<c<d$. Succeed if **some row of length $c$** sends $a$ to $b$ to $c$ and has every letter below $d$.

For each $r\ge1$, for all sufficiently large $N$, can an $N$-row list have failure probability less than $1/r$? This is $\Pi^0_3$ since lists at a fixed size are bounded objects. This variant draws on the earlier [probabilistic square-roots formulation](../probabilistic-square-roots/README.md).

**To the selection.** Take $h\ge\max(k+3,4)$ independent draws and $r>\binom h4$. Some outcome succeeds on every four positions, so the lengths are distinct. In increasing order keep lengths 3 through $k+2$. For each kept length $c$ take a witness using the first two sampled lengths in sorted order and the next length after $c$. This supplies a row of that length obeying the bound. For every desired triple on the retained set also take its witness with the next length above its endpoint. All these witnesses give a selection.

**To all sufficiently large lists.** Start with $m>24r$ selected lengths in an $N_0$-row list. To produce $N$ rows, choose one selected row per length and give each of these $m$ rows one block of $\lfloor (N-N_0)/m\rfloor$ extra identical copies, inserted directly after it. Here a copy means the following construction on the filled table. Let $\pi$ forget copies and $\iota$ choose each original, both respecting the new order with the unique top last. For each ordinary left factor set
$$
x*y=\iota((\pi x)(\pi y)),
$$
and let the new top act by identity. The projections and old representatives are homomorphisms. Checking LD with ordinary left factor reduces to the old equation, since the two sides are canonical even when the inner left factor on the right is top. The diagonal cube still dies. Every old cut $c$ becomes $\iota(c)$, including the old top, so lengths, letters and witnesses transform accordingly. A draw from each of four distinct extra blocks succeeds. Failure is at most
$$
 4(N_0+m)/N+6/m.
$$
The first term bounds hitting the remainder and the second bounds collisions conditional on all draws hitting the equal-sized blocks. This suffices for all sufficiently large $N$. The argument also proves that requiring merely one good size per accuracy is equivalent.

## 3. Allowing arbitrarily long compositions

This different $\Pi^0_3$ route starts with partial maps on $[0,N)$, the composition law only, and no diagonal requirement. Ask for arbitrarily many marks such that

* **every finite composite** of the maps has initial-segment domain,
* for marked $a<b<c<d$ some $i\ge a$ has domain $[0,c)$, values below $d$, and $w_i(a)=b,\ w_i(b)=c$.

The universal quantifier over composites can be bounded by $(N+1)^2$. If some composite kills $x$ but spares $y>x$, track the ordered pair in the filled table as factors are applied. A shortest such path has no repeated state. The more useful reduction eliminates this reachability test altogether.

Fill blanks as in Words. Order labels by inclusion of $B(x)=\{V:Vx=e\}$, where $V$ ranges over the monoid of composites including the identity. This is a total preorder extending numerical order, preserved by every translation by precomposition. For $x$ in $S=\{x:U_x x=e\}$,
$$
 U_x y=e\quad\Longleftrightarrow\quad B(x)\subseteq B(y).
$$
If $Vx=e$ then $V L_x=V$, giving the forward direction. For the reverse take $V=U_x$. The set $S$ contains $e$ and is closed under every left translation by LD.

For a witness $i$ we have $U_i a=e$ and $i\ge a$, so $U_i i=e$. Thus $i$ and $a$ tie. Applying its row twice shows that $i,ii,i(ii)$ in $S$ represent $a,b,c$ in the ambient preorder. Each mark with two predecessors and a successor is an exact boundary because it is a row domain. Keep the marks after removing the first two and last three, so each remaining mark has both a boundary and a representative in $S$ by occurring first in a quadruple. Restriction to $S$ gives F, with full domain by the same boundary argument. Conversely the canonical numbering of an F-table makes all composites have initial domain, since they preserve comparisons. The earlier construction gives $i\ge a$. The root lemma of Words lets one return to the shorter local diagonal law with no index condition.

## 4. Removing the diagonal entirely by changing the test

An alternative with only the composition law on words asks for arbitrarily many marks such that for each $a<b<c<d$ there is $i\ge a$ with
$$
 |w_i|=c,\qquad \max w_i<d,\qquad w_i(a)=b,\qquad w_i(w_i(i))=c .
$$
The final equation replaces $w_i(b)=c$.

In the canonical quotient for F the witness $i$ has $i(ii)$ at level $c$ and its square is $e$, hence it is precisely the root numbered $c$. This gives the forward implication. Conversely $i(ii)=c$ implies $U_i i=e$ by the word length, and $cc=e$ by LD. Thus the witnesses and all marks occurring as third endpoints belong to $S$. The root lemma of Words applies individually to every member of $S$, so $S$ has the total F preorder extending numerical order on it. For retained marks discard the first two and last. Each is now a root, and the original domain witnesses separate the corresponding cuts even on $S$. In a retained quadruple $\delta a\le\delta i$, with strict inequality impossible since $i$ would fix $\delta a$ while $ia=b$. Therefore $i$ ties $a$, and $i(ii)=c$ supplies the third level. The bound on the range gives full domain. Discard one more mark for the final triples.

This last version shows what the diagonal was buying. In the main version $a,b,c$ are read along a single orbit without mentioning the row index. Here the last transition instead runs through the diagonal.
