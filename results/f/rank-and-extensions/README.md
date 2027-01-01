> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/README.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped, one internal label reworded. Not peer reviewed.

# Full-Domain Triples ‒ counting the maps, rank factorization and longer rows

28 December 2026 · Research notes · Paper arguments for review

The most useful new proof is [the single-test lemma and array characterization](spectrum.md). It makes a simple prediction for anyone trying to construct F from short maps. If several critical points give the same last two images, the **order of the target heights** can already force the previous strong upper hypothesis inside a rank.

Neither direction at huge is settled. These arguments have not been formalized in Lean. Implications from F through the earlier interpretation remain conditional on that proof, including the recovery of Choice and the arithmetic proof transformation.

## The finite question

Use a finite nonempty left-distributive algebra with $e*x=x$ and $x*e=e$. Require $x\le y$ iff $L_x^3(y)=e$ to be a total preorder, with $L_x(y)=x*y$. Let $\delta$ be the quotient level and put $x(\delta(y))=\delta(x*y)$. For $F(n)$ choose $n$ increasing levels below $\delta(e)$. For every marked $a<b<c$ some $x$ must have $\delta(x)=a$, $x(a)=b$, $x(b)=c$. For each later mark $d$ a witness must send every level below $c$ below $d$. F asks for all finite $n$.

## 1. Upper bound via rank maps

Use inaccessible $p<b<c$. A map for $(p,b,c)$ is elementary $u:V_r\to V_s$ between full ZFC ranks, with $b<r<c<s$, critical point $p$ and $u(p)=b,\ u(b)=c$. Let $K(b,c)$ consist of those $p$ for which, given any $t<b$, some map has $u(t)<r$. This is the earlier $D^-(p,b,c)$ condition.

The [previous sufficient hypothesis][V] $A(n;b,c)$ takes $n$ increasing inaccessible marks ending in $b,c$. It requires maps on every triple, with cofinal source heights, agreement at any one prescribed input at a time, and target heights below the next mark whenever there is one. The paper proof in [spectrum.md](spectrum.md) gives
$$
              A(n;b,c)\quad\Longleftrightarrow\quad |K(b,c)|\ge n-2.
$$
Thus arbitrarily large **finite** counts suffice for F. The last two marks may vary with the count. This is an equivalence for the rank hypothesis. It gives no converse from a finite algebra. At a least possible endpoint of $D^-$ the counts are at most one.

Here is an alternative sufficient condition with **one map per critical point**. For each finite $m$ find a map $u$ for $(q,b,c)$ and $m$ distinct $p<q$, each with a map $v_p$ for $(p,b,c)$ satisfying
$$
                   v_p(q)<r_{v_p},\qquad s_{v_p}\le s_u.
$$
Then $V_{r_u}$ already satisfies $A(m+2;q,b)$. Section 4 gives the converse comparison with an index shift. So one cannot expect to reach huge simply by exploiting this order of target heights. A candidate for [the weaker one-map arrays][I] at a least endpoint must have strictly decreasing target heights down its final column as the critical points increase.

[Noncrossing graphs](noncrossing.md) use only one $D^-$ triple. For any finite noncrossing graph on the marks we get all bare triples in one table, with the full interval requirement whenever the first two marks of a triple form an edge. Different graphs can use different tables. The construction covers every interval test through five marks. On six marks the tests $(0,2,4,5)$ and $(1,3,4,5)$ have crossing first pairs. Their simultaneous treatment is the first missing case of this construction. No impossibility for tables is claimed.

[check_graphs.py](check_graphs.py) tests the graph recursion alone. Running it with Python 3 gives 2, 8, 48, 352, 2880 and 25216 graphs on 2 through 7 ordered vertices, respectively. The independent check enumerates all graphs at those sizes. It does not check the set-theoretic transfers.

## 2. Directly from a huge embedding

[Blocks](blocks.md) continues the [one-extension criterion][H]. Under failure of F, every complete input block of inaccessible length $a$ in a tree of width below $a\cdot a$ must be translated pointwise to a whole output block. A nontrivial action on the offsets would generate arbitrary consecutive four-point windows. In particular the number of labels at widths $a\le s<a\cdot3$ is $a$. This gives the literal huge rows through length $a\cdot3$, including the limit by coherent restrictions. The sufficient length must exceed a specified $z$ above an inaccessible above $a$. The count leaves that gap open. The fixed-prefix calculation matters because $(Y*S_A)(Y(i))=Y(A+i)$ controls the value at $Y(i)$.

## 3. Lower bound and the missing measure

[Factorization](factor.md) works inside the ZFC theory recovered by the earlier [higher-truth paper][T]. The full-rank maps yield 2-superstrong embeddings with first image $a$, second image $\sigma$ of cofinality $a$, agreement through $V_\sigma$ and closure under sequences of length less than $a$. The theory yields a proper class of critical points with unbounded first images. For each such $a$ supplied by the theory and each set $x$, stationarily many $r<a$ admit unbounded second images with $i(r)=a$ and the same preimage of $x$. This describes consequences of the earlier theory without asserting a strict improvement.

The predicate maps factor over $V_\sigma$. One can extend the old decisions to a fine, $r$-complete ultrafilter on **all** subsets of $\{x\subseteq a:\operatorname{otp}(x)=r\}$. Section 5 identifies exactly when the projection is normal. The needed boundedness of the selector indices is known on the old predicates. It remains unproved for the new ones. Requiring the intermediate ultrafilter to be externally $a^+$-complete is impossible.

Independently, [two crossings](crossings.md) and [their finite iteration](iteration.md) give arbitrarily many intermediate columns below a fixation threshold. They have genuine first-position witnesses and weaker fixation at later positions. The latter can move the header of a stored record. The earlier proof of storage therefore cannot yet be reused at those columns.

## Research priorities

1. Try to construct the two crossing tests on six marked positions **uniformly inside the graph induction**, allowing the incoming edge from the earlier history to finish one vertex later. In a least-endpoint construction use the decreasing target order as a necessary test. Checking an isolated six-mark table would leave the uniform step open.
2. On the lower side, ask whether one can make the choice in [factor.md §5](factor.md) meet all the selector partitions simultaneously. A proof for the old predicate family repeats what the transfer already provides.
3. For the huge approach, test a proposed replacement mask against the block inequalities in [blocks.md §5](blocks.md) before building its child rule. Extending the finite-block count alone still leaves the required length far away.

[V]: ../variable-prefixes/README.md
[I]: ../variable-prefixes/single-maps.md
[H]: ../huge-one-extension/README.md
[T]: ../columns-and-reflection/F-truth-above-the-image.md
