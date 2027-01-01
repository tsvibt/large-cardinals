> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-one-column.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped, this note added. The route suggested in its last section, a proof of C in the embedding scheme, is corrected in [C-endpoint-upper.md](C-endpoint-upper.md). Not peer reviewed.

# One column and repeated copying

27 December 2026 · A finite question suggested by [the two-copy proof][L] and the uniform reflection argument

**Status.** This is a candidate intermediate principle $C$. The proposed comparisons over PA are
$$
 F\ \Longrightarrow\ C\ \Longrightarrow\ R(G)
      \ \longleftrightarrow\ R(E_{\rm sch})
      \ \longleftrightarrow\ R(T_{<\omega}).
$$
Here $R$ is uniform arithmetic $\Sigma^0_1$ reflection. The first implication is a direct application of the earlier fresh-edge lemma. The second is a reduction to the hypotheses used in the earlier finite interpretation and inherits its draft status. The equivalences refer to the argument in the companion note F-uniform-reflection.md. **No reverse implication to $C$ or to F has been established.**

## What the union says

Write $e(n)$ for the following set assertion. There are inaccessibles $p<q<d$, an ordinal $q<t<d$, and a cofinal elementary embedding
$$
 i:V_q\to V_t,\qquad \operatorname{crit}(i)=p,\qquad i(p)=q,\qquad
 V_p\prec V_q\prec V_t,\qquad V_t\prec_{\Sigma_n}V_d .
$$
Cofinality means $\sup i\,''q=t$. The last comparison allows every parameter tuple from $V_t$. The theory $E_{\rm sch}$ is ZFC plus the separate axioms $e(1),e(2),\ldots$. The original $T_{<\omega}$ takes all levels of the [definable-diagram ESR theories][T] together with the same named cardinals and measure. The simpler scheme has the same proposed arithmetic reflection strength. Its witnesses may vary with the axiom.

One finite formulation of $R(E_{\rm sch})$ asks whether every finite proof in this theory that a program halts has a corresponding finite halting computation. This is an arithmetic benchmark. Its definition still includes the proof system. For a new finite problem, consider what the proof used before it introduced any logic.

## A question about rows

Use the same ambient class of tables as F. A nonempty finite table has a distinguished $e$ satisfying
$$
 e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
Require $x\le y$ iff $L_x^3(y)=e$ to be a total preorder. The quotient is a chain of levels with top $\infty=\delta(e)$. A row $x$ acts by $P(\delta(y))=\delta(x*y)$ and starts at level $\delta(x)$. Write $P^2$ for composition on levels.

**Question $C$.** For every $n\ge1$, is there such a table with one increasing list $S=(s_0,\ldots,s_n)$ below the top on which the following move can be made $n$ times? Keep the same list throughout. Begin with $b=s_n$.

1. Choose a row $P$ starting at $s_0$ with $b<P(s_0)$ and $P^2(b)<\infty$.
2. For each $1\le j\le n$ there must be a row $Q$ starting at $s_0$ such that
$$
        Q(s_i)=P(s_i)\quad(i<j),\qquad
        Q(P(s_{j-1}))\le P(s_j).
$$
   The choice of $Q$ may depend on the step and on $j$.
3. Replace $b$ by $P^2(b)$.

The first rule lets the row copy everything built so far twice. The second says that after seeing any proper nonempty prefix of the images, one can keep it and make a second move from its last point without overshooting the next image. The competing row matters. The original $P$ would overshoot because $s_j<P(s_0)\le P(s_{j-1})$.

This is a finite $\Pi^0_2$ question. A certificate consists of the table, the single list and a rectangular array of row labels. There is no requirement to give a row for every triple of marked levels.

### A small failed move

Use residues in the classical table of size 64, with identity 0. Keep the subtable of rows $x$ with $L_x^3(x)=0$. Its levels are the 2-adic valuations, with 6 the top. In this table row 3 acts on the ordinary levels by
$$
          (0,1,2,3,4,5)\longmapsto(2,3,4,5,6,6).
$$
Take $S=(0,1)$. Then $b=1<2$ and $P^2(b)=5<6$. A replacement would need $Q(0)=2$ and $Q(2)\le3$. Strict increase before saturation already forces $Q(2)\ge4$. This row meets the first requirement and fails the second.

In a small search of the classical subtables just described, I found no one-move witness for $4\le m\le21$ in sizes $2^m$. This concerns that particular family only. To reproduce it, for each start $a$ and first image $c$ minimize $Q(c)$ among retained rows with start $a$ and $Q(a)=c$, using the top for an empty minimum. For each retained $P$ with these data and each $a<t<c$, test $P^2(t)<\infty$ and whether the minimum is at most $P(t)$. I computed each classical row in descending row order from the successor rule, storing just one period, and cross-checked retained row counts by full tables through size 512.

## Why the old proof appears to factor through $C$

**Upper implication.** Use $n+1$ initial marks for $S$ and reserve $n(2n+4)$ further marks. The [fresh-edge construction][L] with height $n$ and old bound $b$ uses the next $2n+4$ marks. It gives a single row $P$ with $b<P(s_0)$, and the position witnesses $P_{j-1}$ are also single rows with critical level $s_0$ meeting rule 2. The extra estimate in that construction is $P^2(x)<N_1$ for every $x<P(s_0)$, where $N_1$ is the last mark used at that step. Apply it to $b$ and repeat. The initial list stays fixed. The use of the estimate at the accumulated bound is essential.

**Lower implication.** In the terminology of [L §1][L], rule 2 together with separation of the two lists gives the edge $S\to PS$. For a shorter required height truncate all lists to that height. The original bounds still dominate the shorter lists. Suppose earlier columns form a chain $S\to U^0\to\cdots$ and all their coordinates are at most $b$. By monotonicity every coordinate survives both applications of $P$. Two uses suffice.

* To grow a chain, apply $P$ to it and prepend $S\to PS$. All new coordinates are at most $P^2(b)$.
* To obtain the pair needed for comparison, put $O=PS$, $D=P^2S$, and $T^i=P^2U^i$. Acting twice gives $D\to T^0$. Acting once on the old first edge gives $O\to PU^0$. Compose with $S\to O$ and act once more to get $O\to T^0$. Both anchors now lead into the same chain.

Repeat the second construction to the fixed nesting depth of [the graph and envelope argument][B], transporting each earlier history as a whole. The new first image exceeds every earlier coordinate. The construction uses the whole finite table for actions and transport, so keeping single row labels for the principal maps preserves the graph-record calculation. The preparatory chain, the fixed number of pairs and the final move off the base use at most the chosen number of moves once $n$ is sufficiently large. Auxiliary action indices may be recomputed after transport. They are not additional distinguished levels that must be marked or mapped below the top. The rest of the proof uses arbitrary available edges and histories and the ambient table laws. This is where the imported interpretation needs review.

## What is interesting and what remains open

The nearest precedents are [Hu §§5 and 12][Hu] for the column edges and synchronized trials, and [the project's fresh-edge and two-copy arguments][L] for the exact numerical inequalities. The move above isolates enough of that construction to ask a standalone question. It allows different rows at successive stages. I make no priority claim.

The main reverse question is whether the simpler embedding scheme proves $C$, or whether some other argument gives $R(E_{\rm sch})\to C$ over PA. An upper proof of $C$ in that scheme would suffice, since the claim for each numerical input is existential with a finite check. A different question is whether the repeated moves can regenerate F's marked triples. If so, $C$ would be a characterization of F and the original gap would remain. The small computation does not decide either question.

**Decision — continue as a comparison problem.** F is shorter to state in some respects. The advantage of $C$ is the opportunity to prove a smaller upper bound by building copies over just one list. The finite witness has no model diagrams, proof codes or correctness predicates. The project’s existing upper and LT comparisons for F apply in the forward direction only.

[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[T]: ../exact-structural-reflection/F-exact-structural-reflection.md
[B]: ../exact-structural-reflection/F-bounded-embedding.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1

